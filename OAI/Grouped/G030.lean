module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G018
public import OAI.Compact.P004
public import OAI.Grouped.G014
public import OAI.Compact.P044
public import OAI.Grouped.G021
public import OAI.Grouped.G016
public import OAI.Grouped.G009
public import OAI.Grouped.G006
public import OAI.Grouped.G011
public import OAI.Compact.P051
public import OAI.Grouped.G023
public import OAI.Grouped.G012
public import OAI.Fused.B0293x0
public import OAI.Fused.B0234
public import OAI.Fused.B0292x1
public import OAI.Compact.P064
public import OAI.Compact.P032
public import OAI.Compact.P031
public import OAI.Grouped.G004
public import OAI.Compact.P015
public import OAI.Grouped.G005
public import OAI.Fused.B0076x4
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Grouped.G001

@[expose] public section

-- CLEAN MODULE OAI.Compact.P062
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeHostScatterReadback
section


/-! # Reading back the bits scattered into each owned cell's exterior bank

The physical sparse order may interleave both ends of a cable with arbitrary unowned
or absorbed cables. Disjoint destination intervals ensure that each copied bit survives
all subsequent endpoints. All addresses outside the visited intervals retain their inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA.CompactWrite

/-- Distinct owned endpoints in the directory occupy disjoint half-open intervals. -/
def Layout.SeparateDestinations (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ i < l.count, ∀ s, l.Owned m i s → ∀ k < l.count, ∀ t, l.Owned m k t →
    (i,s) ≠ (k,t) → Disjoint (l.dest m i s) (l.width m i) (l.dest m k t) (l.width m k)

/-- The actual owned endpoints to be placed among the cell bank's supplied words. -/
abbrev Layout.OwnedEnd (l : Layout) (m : ℕ → ℕ) :=
  {p : Fin l.count × Bool // l.Owned m p.1 p.2}

/-- The compact cell-bank layout gives disjoint destinations. Other supplied words may
share the same cell and occupy slots between the embedded crossing ends. -/
theorem Layout.separateDestinations_of_slabs {l : Layout} {m : ℕ → ℕ} {A : Type*}
    [Fintype A] {cells : ℕ} (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)
    (origin stride : ℕ) (room : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ stride)
    (ends : l.OwnedEnd m ↪ A)
    (widths : ∀ p, width (ends p) = l.width m p.val.1)
    (placed : ∀ p, l.dest m p.val.1 p.val.2 = origin + (cell (ends p)).val*stride +
      Packing.Directory.DataSlabs.base cell row width (ends p)) :
    l.SeparateDestinations m := by
  intro i hi s hs k hk t ht ne
  let p : l.OwnedEnd m := ⟨(⟨i,hi⟩,s),hs⟩
  let q : l.OwnedEnd m := ⟨(⟨k,hk⟩,t),ht⟩
  by_contra h
  change ¬(_ ≤ _ ∨ _ ≤ _) at h
  let a := max (l.dest m i s) (l.dest m k t)
  have pos := hs.1
  have pos' := ht.1
  have wp : a-l.dest m i s < width (ends p) := by
    rw [widths]; change a-l.dest m i s < l.width m i; dsimp [a]; omega
  have wq : a-l.dest m k t < width (ends q) := by
    rw [widths]; change a-l.dest m k t < l.width m k; dsimp [a]; omega
  let x : (v : A) × Fin (width v) := ⟨ends p,⟨a-l.dest m i s,wp⟩⟩
  let y : (v : A) × Fin (width v) := ⟨ends q,⟨a-l.dest m k t,wq⟩⟩
  have addr : Packing.Directory.DataSlabs.address cell row width origin stride x =
      Packing.Directory.DataSlabs.address cell row width origin stride y := by
    dsimp only [Packing.Directory.DataSlabs.address,x,y]
    rw [← placed p,← placed q]
    change l.dest m i s+(a-l.dest m i s) = l.dest m k t+(a-l.dest m k t)
    dsimp [a]; omega
  have equal := Packing.Directory.DataSlabs.address_injective cell row width origin stride room addr
  exact ne (congrArg (fun v : l.OwnedEnd m => (v.val.1.val,v.val.2))
    (ends.injective (congrArg Sigma.fst equal)))

variable {l : Layout} {before mem : ℕ → ℕ}

private theorem copyEnd_off {i a : ℕ} {side : Bool}
    (away : l.Owned before i side → a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) :
    l.copyEnd before mem i side a = mem a := by
  apply ite_eq_right
  rintro ⟨owned,low,high⟩
  rcases away owned with h | h <;> omega

/-- Addresses outside all owned intervals of the first rows keep their input value.
This also covers the empty scan and a directory containing only absorbed cables. -/
theorem Layout.prefix_outside (l : Layout) (before : ℕ → ℕ) (n a : ℕ)
    (away : ∀ i < n, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s + l.width before i ≤ a) :
    l.prefix before n a = before a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.prefix,copyEnd_off (away n (Nat.lt_succ_self _) true),
      copyEnd_off (away n (Nat.lt_succ_self _) false)]
    exact ih fun i hi => away i (Nat.lt_succ_of_lt hi)

private theorem copyEnd_bit {i j : ℕ} {side : Bool} (owned : l.Owned before i side)
    (hj : j < l.width before i) :
    l.copyEnd before mem i side (l.dest before i side+j) = before (l.source before i side j) := by
  simp only [Layout.copyEnd,owned,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,
    and_self,ite_true,Nat.add_sub_cancel_left]

private theorem copyEnd_other (apart : l.SeparateDestinations before) {i k j : ℕ} {s t : Bool}
    (hi : i < l.count) (hk : k < l.count) (owned : l.Owned before i s)
    (hj : j < l.width before i) (different : (i,s) ≠ (k,t)) :
    l.copyEnd before mem k t (l.dest before i s+j) = mem (l.dest before i s+j) := by
  apply copyEnd_off
  intro other
  rcases apart i hi s owned k hk t other different with h | h <;> omega

/-- After any prefix containing its row, each owned endpoint bit reads back exactly
the original singleton or antipodal packet bit chosen by its physical source address. -/
theorem Layout.prefix_owned_bit {l : Layout} {before : ℕ → ℕ}
    (apart : l.SeparateDestinations before) {i n : ℕ} (hin : i < n) (hn : n ≤ l.count)
    {s : Bool} (owned : l.Owned before i s) {j : ℕ} (hj : j < l.width before i) :
    l.prefix before n (l.dest before i s+j) = before (l.source before i s j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hi : i < l.count := hin.trans_le hn
    have hk : n < l.count := by omega
    rw [Layout.prefix]
    by_cases same : i = n
    · subst i
      cases s with
      | false =>
        rw [copyEnd_other apart hk hk owned hj (by simp : (n,false) ≠ (n,true))]
        exact copyEnd_bit owned hj
      | true => exact copyEnd_bit owned hj
    · rw [copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,true)),
        copyEnd_other apart hi hk owned hj (by simp [same] : (i,s) ≠ (n,false))]
      exact ih (by omega) (by omega)

/-- At the end of the directory, all owned source bits have arrived and every other
address retains the original word. -/
theorem Layout.prefix_readback (l : Layout) (before : ℕ → ℕ) (apart : l.SeparateDestinations before) :
    (∀ i < l.count, ∀ s, l.Owned before i s → ∀ j < l.width before i,
      l.prefix before l.count (l.dest before i s+j) = before (l.source before i s j)) ∧
    ∀ a, (∀ i < l.count, ∀ s, l.Owned before i s →
      a < l.dest before i s ∨ l.dest before i s+l.width before i ≤ a) →
      l.prefix before l.count a = before a :=
  ⟨fun _ hi _ owned _ hj => prefix_owned_bit apart hi le_rfl owned hj, prefix_outside l before l.count⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0266x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterCache
section
/-! # Resolving physical label, ordinal, metadata and endpoint pointers on an owned live row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Native cache fill after the owner check. Registers 15 through 22 are the exact
per-cable ABI for the inner bit copy. -/
def cache (side : Bool) : Code := .block [
  .constant 21 (if side then 1 else 0),
  .binary .add 36 6 31,.load 36 36,.binary .add 37 6 32,.load 37 37,
  .binary .mul 16 36 7,.binary .add 16 16 37,.binary .add 37 8 13,.load 17 37,
  .binary .mul 37 3 16,.binary .add 37 11 37,.load 18 37,.binary .add 37 37 1,.load 19 37,
  .binary .add 37 37 1,.load 20 37,.binary .add 34 34 1,.load 22 34,
  .binary .mul 37 2 13,.binary .add 37 10 37,.binary .add 37 37 21,.load 37 37,.binary .add 22 22 37]

set_option maxHeartbeats 2000000 in
/-- Execute all address calculations and reads of the native scatter ABI on the actual input rows. -/
theorem run_cache {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (h : Owner l before i side (.ofWords s m))
    (frozen : l.Frozen before (readings m)) (owned : l.Owned before i side) :
    BoundedRun pub macros (cache side) s m (cache side).slots (fun z => l.Ready z ∧ z.reg 13 = i ∧
      (l.cached before i side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := h.ready 0 (by decide)
  have r1 : z.reg 1 = 1 := h.ready 1 (by decide)
  have r2 : z.reg 2 = 2 := h.ready 2 (by decide)
  have r3 : z.reg 3 = 3 := h.ready 3 (by decide)
  have r6 : z.reg 6 = l.labels := h.ready 6 (by decide)
  have r7 : z.reg 7 = l.alphabet := h.ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := h.ready 8 (by decide)
  have r10 : z.reg 10 = l.relative := h.ready 10 (by decide)
  have r11 : z.reg 11 = l.pairs := h.ready 11 (by decide)
  have r12 : z.reg 12 = l.singles := h.ready 12 (by decide)
  have r13 : z.reg 13 = i := h.index
  have r15 : z.reg 15 = l.width before i := h.fields.1
  have r24 : z.reg 24 = l.packets := h.ready 24 (by decide)
  have r25 : z.reg 25 = l.blocks := h.ready 25 (by decide)
  have r26 : z.reg 26 = l.bc := h.ready 26 (by decide)
  have r27 : z.reg 27 = l.bankWidth := h.ready 27 (by decide)
  have r28 : z.reg 28 = l.selectorWidth := h.ready 28 (by decide)
  have r31 : z.reg 31 = l.cell before i false := h.fields.2.1
  have r32 : z.reg 32 = l.cell before i true := h.fields.2.2
  have r34 : z.reg 34 = l.cells+2*l.cell before i side := h.pointer
  have rd (a : ℕ) (ha : a ∈ l.rowReads before i side) : z.mem a = before a := frozen.read hi side a ha
  have ha := fit.rowFit i hi side owned
  let a := l.pairs + 3*l.key before i
  let s0 := l.labels+l.cell before i false
  let s1 := l.labels+l.cell before i true
  let e0 := l.cells+2*l.cell before i side+1
  let e1 := l.relative+2*i+side.toNat
  have rs0 := rd s0 (by simp [Layout.rowReads,s0])
  have rs1 := rd s1 (by simp [Layout.rowReads,s1])
  have rord := rd (l.ordinals+i) (by simp [Layout.rowReads])
  have ra := rd a (by simp [Layout.rowReads,a])
  have rb := rd (a+1) (by simp [Layout.rowReads,a])
  have rc := rd (a+1+1) (by simp [Layout.rowReads,a,Nat.add_assoc])
  have re0 := rd e0 (by simp [Layout.rowReads,e0])
  have re1 := rd e1 (by simp [Layout.rowReads,e1])
  have ka : before s0*l.alphabet+before s1 = l.key before i := rfl
  have a0 := ha s0 (by simp [Layout.rowReads,s0])
  have a1 := ha s1 (by simp [Layout.rowReads,s1])
  have ao := ha (l.ordinals+i) (by simp [Layout.rowReads])
  have ab := ha (a+2) (by simp [Layout.rowReads,a])
  have ae0 := ha e0 (by simp [Layout.rowReads,e0])
  have ae1 := ha e1 (by simp [Layout.rowReads,e1])
  have adest : before e0 + before e1 < 2^w := by
    have hh := fit.destFit i hi side owned
    change before e0 + before e1 + _ ≤ 2^w at hh
    have hpos := owned.1
    omega
  have sf : (if side then (1 : Word 8) else 0).val = side.toNat := by cases side <;> rfl
  have spos : side.toNat < 2^w := (Bool.toNat_le side).trans_lt (by have := (s 3).isLt; change (s 3).val = 3 at r3; omega)
  dsimp only [s0,s1,a,e0,e1] at rs0 rs1 re0 re1 ka ra rb rc adest
  have safe : (cache side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cache,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r6,r7,r8,r10,r11,r13,r31,r32,r34,sf,spos,
      rs0,rs1,ka,re0,re1,adest]
    dsimp only [s0,s1,a,e0,e1] at *
    omega
  have run := keep_directory ((cache side).runFixed pub macros s m safe) (by cases side <;> decide) h.ready h.index
  apply run.mono le_rfl
  rintro _ ⟨hr,hi',rfl⟩
  refine ⟨hr,hi',?_,?_⟩
  · change BitFields.Ready (l.cached before i side) ((cache side).fixedEval (readings pub) z)
    simp (config := {decide := true}) [cache,Code.block,Code.fixedEval,Code.evalNat,addressOp,BitFields.Ready,
      BitFields.read,Layout.cached,Layout.dest,r0,r1,r2,r3,r6,r7,r8,r10,r11,r12,r13,r15,r24,r25,r26,r27,r28,
      r31,r32,r34,sf,rs0,rs1,ka,rord,ra,rb,rc,re0,re1]
  · simp [cache,Code.block,Code.fixedEval,NatState.ofWords]

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterEnd
section
/-! # Skipping empty, internal and nonowned cable intervals before the bit traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The two directory comparisons and the owner test precede the physical bit loop. -/
def visit (side : Bool) : Code := .seq readRow (.ifEq 15 0 .nop (.ifEq 31 32 .nop
  (.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop))))

/-- Constant upper bound for reading one endpoint, with no contribution from its bit span. -/
def visitOverhead (side : Bool) := readRow.slots+(readOwner side).slots+(cache side).slots+6

private theorem branch {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ticks : ℕ} {P : NatState → Prop} (x y : Reg)
    (h : BoundedRun pub macros (if s x = s y then a else b) s m ticks P) :
    BoundedRun pub macros (.ifEq x y a b) s m (1+ticks) P := by
  obtain ⟨es,t,mt,r,hc,hp⟩ := h
  exact ⟨_,t,mt,Runs.ifEq r, (show 1+traceCost es ≤ 1+ticks from Nat.add_le_add_left hc 1),hp⟩

private def Restored (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (z : NatState) : Prop :=
  l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before mem i side

private theorem inactive {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i) (hm : readings m = mem)
    (hn : ¬l.Owned before i side) {ticks : ℕ} (room : 1 ≤ ticks) :
    BoundedRun pub macros .nop s m ticks (Restored l before mem i side) := by
  apply ((Code.nop).runFixed pub macros s m trivial).mono room
  rintro _ rfl
  refine ⟨ready,idx,?_⟩
  change readings m = _
  funext a
  simp [Layout.copyEnd,hn,hm]

private theorem owned_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before mem : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (owner : Owner l before i side (.ofWords s m))
    (hm : readings m = mem) (frozen : l.Frozen before mem) (yes : l.Owned before i side) :
    BoundedRun pub macros (.seq (cache side) scatterBits) s m
      ((cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))) (Restored l before mem i side) := by
  have fr : l.Frozen before (readings m) := hm.symm ▸ frozen
  have c := run_cache pub macros l before fit hi side s m owner fr yes
  apply c.seq
  intro u mu hu
  let f := l.cached before i side
  have sep (j : ℕ) (hj : j < f.width) := fit.source_outside hi yes j hj
  have inner := run_scatterBits pub macros f (fit.cached hi yes) sep u mu hu.2.2.1
  apply inner.mono (by simp [Layout.bits,yes,f,Layout.cached])
  rintro z ⟨kept,_,hz⟩
  refine ⟨fun j hj => (kept j (by omega) (by intro e; subst j; norm_num at hj)).trans (hu.1 j hj),
    (kept 13 (by decide) (by decide)).trans hu.2.1,?_⟩
  have he : readings mu = mem := (show readings mu = readings m from hu.2.2.2).trans hm
  exact hz.trans ((congrArg (fun m' => f.image m' f.width) he).trans (frozen.image_eq hi yes))

/-- One physical endpoint requires bounded metadata time and one constant-cost bit copy per
owned bit. Internal cables, padding rows and foreign cells incur only metadata time. -/
theorem run_visit {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count) (side : Bool)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros (visit side) s m (visitOverhead side+l.bits before i side*(scatterStep.slots+1))
      (fun z => l.Ready z ∧ z.reg 13 = i ∧ z.mem = l.copyEnd before (readings m) i side) := by
  let P := Restored l before (readings m) i side
  let ticks := (cache side).slots+(2+l.bits before i side*(scatterStep.slots+1))
  let go := Code.seq (readOwner side) (.ifEq 35 29 (.seq (cache side) scatterBits) .nop)
  let live := Code.ifEq 31 32 .nop go
  let tail := Code.ifEq 15 0 .nop live
  have run := (run_readRow pub macros l before fit hi s m ready idx frozen).seq
    (b := tail) (t := 1+(1+((readOwner side).slots+(1+ticks)))) (Q := P) (fun u mu hh => by
      have h0 : (u 0).val = 0 := hh.1.ready 0 (by decide)
      have hmem : readings mu = readings m := hh.2
      have fr : l.Frozen before (readings mu) := hmem.symm ▸ frozen
      have width : (u 15).val = l.width before i := hh.1.fields.1
      have src : (u 31).val = l.cell before i false := hh.1.fields.2.1
      have dst : (u 32).val = l.cell before i true := hh.1.fields.2.2
      apply branch 15 0
      by_cases empty : l.width before i = 0
      · rw [ite_eq_left (Fin.ext (width.trans (empty.trans h0.symm)))]
        exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
          (fun ho => ho.1 empty) (by omega)
      · rw [ite_eq_right (fun e => empty (width.symm.trans ((congrArg Fin.val e).trans h0)))]
        apply branch 31 32
        by_cases coloc : l.cell before i false = l.cell before i true
        · rw [ite_eq_left (Fin.ext (src.trans (coloc.trans dst.symm)))]
          exact inactive pub macros l before (readings m) i side u mu hh.1.ready hh.1.index hmem
            (fun ho => ho.2.1 coloc) (by omega)
        · rw [ite_eq_right (fun e => coloc (src.symm.trans ((congrArg Fin.val e).trans dst)))]
          apply (run_readOwner pub macros l before fit hi side u mu hh.1 fr empty coloc).seq
          intro v mv hv
          have hmem' : readings mv = readings m := (show readings mv = readings mu from hv.2).trans hmem
          have howner : (v 35).val = l.owner before i side := hv.1.owner
          have hteam : (v 29).val = l.team := hv.1.ready 29 (by decide)
          apply branch 35 29
          by_cases owner : l.owner before i side = l.team
          · rw [ite_eq_left (Fin.ext (howner.trans (owner.trans hteam.symm)))]
            exact owned_run pub macros l before (readings m) fit hi side v mv hv.1 hmem' frozen ⟨empty,coloc,owner⟩
          · rw [ite_eq_right (fun e => owner (howner.symm.trans ((congrArg Fin.val e).trans hteam)))]
            exact inactive pub macros l before (readings m) i side v mv hv.1.ready hv.1.index hmem'
              (fun h => owner h.2.2) (by dsimp [ticks]; omega))
  apply run.mono _ fun _ => id
  dsimp [ticks,visitOverhead]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterVisit
section
/-! # Visiting both physical endpoints of one crossing cable in public row order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Both physical endpoint visits, followed by advancing the public cable cursor. -/
def rowStep : Code := .seq (visit false) (.seq (visit true) (.binary .add 13 13 1))

/-- Fixed metadata budget of a two-sided row visit. -/
def rowOverhead := visitOverhead false + visitOverhead true + 1

/-- Upper clock for a single cable, charging a bit copy only at its owned live endpoints. -/
def rowTicks (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  rowOverhead + (l.bits m i false + l.bits m i true)*(scatterStep.slots+1)

/-- Execute both ends of one real cable. All setup registers and future input words survive;
only the cable's actual external intervals on this team receive their decoded source bits. -/
theorem run_rowStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (frozen : l.Frozen before (readings m)) :
    BoundedRun pub macros rowStep s m (rowTicks l before i) (fun z => l.Ready z ∧ z.reg 13 = i+1 ∧
      z.mem = l.copyEnd before (l.copyEnd before (readings m) i false) i true) := by
  let result := l.copyEnd before (l.copyEnd before (readings m) i false) i true
  have end1 := run_visit pub macros l before fit hi false s m ready idx frozen
  have both := end1.seq (b := .seq (visit true) (.binary .add 13 13 1))
    (t := visitOverhead true+l.bits before i true*(scatterStep.slots+1)+1)
    (Q := fun z => l.Ready z ∧ z.reg 13 = i+1 ∧ z.mem = result) (fun u mu h1 => by
      have hm : readings mu = l.copyEnd before (readings m) i false := h1.2.2
      have fr := frozen.copyEnd fit hi false
      apply (run_visit pub macros l before fit hi true u mu h1.1 h1.2.1 (hm.symm ▸ fr)).seq
      intro v mv h2
      have r1 : (v 1).val = 1 := h2.1 1 (by decide)
      have r13 : (v 13).val = i := h2.2.1
      have inc : i+1 < 2^w := by have := fit.countFit; omega
      have c := (Code.binary .add 13 13 1).runFixed pub macros v mv (by
        simpa only [Code.fixedSafe,Code.safeReadOnly,NatState.ofWords,readings,r1,r13,addressOpFits] using inc)
      apply c.mono le_rfl
      rintro _ rfl
      refine ⟨?_,?_,?_⟩
      · intro j hj
        have hj' : j ≠ 13 := by intro he; subst j; norm_num at hj
        simpa only [Code.fixedEval,Code.evalNat,Function.update_of_ne hj'] using h2.1 j hj
      · simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,readings,r13,r1]
      · exact h2.2.2.trans (congrArg (fun mem => l.copyEnd before mem i true) hm))
  apply both.mono _ fun _ => id
  dsimp [rowTicks,rowOverhead]
  rw [Nat.add_mul]
  omega

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0279x10
section


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightFrame
section
/-! # Public frame and raw-wire charge for the native group-weight computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Inputs read from the main frame, the declaration header and the table of powers. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  groups : mem (l.frame+59) = l.groups
  axes : mem (l.frame+60) = l.axes
  header : mem (l.frame+63) = l.header
  weights : mem (l.frame+75) = l.weights
  cells : mem (l.frame+11) = l.cells
  labels : mem (l.frame+48) = l.labels
  demands : mem (l.frame+51) = l.demands
  powers : mem (l.frame+62) = l.powers
  alphabet : mem (l.frame+56) = l.alphabet
  blockWidth : mem (l.frame+61) = l.blockWidth
  axis : mem (l.header+5) = l.axis
  rows : mem (l.header+1) = l.rows
  selectors : mem (l.header+6) = l.selectors
  blocks : mem (l.header+7) = l.blocks
  place : mem (l.powers+l.axis) = l.place

/-- Bounds on the addresses and on the actual unsigned intermediate products. -/
structure Layout.SetupRoom (l : Layout) (w : ℕ) : Prop where
  frame : l.frame+75 < 2^w
  header : l.header+7 < 2^w
  place : l.powers+l.axis < 2^w
  positive : 0 < l.groups
  scale : 1000000 < 2^w
  square : l.groups*l.groups < 2^w
  twice : 2*l.alphabet < 2^w
  packet : l.blocks*l.blockWidth < 2^w
  oneEnd : l.blocks*l.blockWidth*(l.alphabet/l.groups) < 2^w
  bothEnds : l.raw < 2^w

/-- For a nonempty product of alphabets, the final weight bound controls every
multiplication used in the raw-wire calculation, including at zero block width. -/
theorem Layout.setupRoom_of_fits {l : Layout} {w : ℕ} {mem : ℕ → ℕ} (fit : l.Fits w mem)
    (alphabet : l.alphabet = l.groups^l.axes) (axes : 0 < l.axes)
    (frame : l.frame+75 < 2^w) (header : l.header+7 < 2^w) (place : l.powers+l.axis < 2^w)
    (scale : 1000000 < 2^w) (twice : 2*l.alphabet < 2^w) : l.SetupRoom w := by
  have le : l.groups ≤ l.alphabet := alphabet ▸ Nat.le_self_pow axes.ne' _
  have qpos := Nat.div_pos le fit.positive
  have rest : 0 < 2*l.alphabet-l.alphabet/l.groups := by
    have := Nat.div_le_self l.alphabet l.groups
    have := fit.positive
    omega
  have raw : l.raw < 2^w :=
    (Nat.le_add_left l.raw _).trans_lt (fit.weightsFit 0 fit.positive)
  have oneEnd := (Nat.le_mul_of_pos_right (l.blocks*l.blockWidth*(l.alphabet/l.groups)) rest).trans_lt raw
  exact ⟨frame,header,place,fit.positive,scale,fit.square,twice,
    (Nat.le_mul_of_pos_right _ qpos).trans_lt oneEnd,oneEnd,raw⟩

def loadFields : Code := .block [
  readFrame 3 62 63 59, readFrame 4 62 63 60, readFrame 27 62 63 63, readFrame 8 62 63 75,
  readFrame 9 62 63 11, readFrame 10 62 63 48, readFrame 11 62 63 51, readFrame 21 62 63 62,
  readFrame 20 62 63 56, readFrame 17 62 63 61]

def loadHeader : Code := .block [
  SharedRows.indirect 5 5, SharedRows.indirect 6 1, SharedRows.indirect 7 6, SharedRows.indirect 16 7,
  .binary .add 62 21 5, .load 12 62]

def calculate : Code := .block [
  .constant 0 0, .constant 1 1, .constant 15 100, .binary .mul 2 15 15, .binary .mul 2 2 15,
  .binary .mul 14 3 3, .binary .div 18 20 3, .binary .add 19 20 20, .binary .sub 19 19 18,
  .binary .mul 13 16 17, .binary .mul 13 13 18, .binary .mul 13 13 19]

/-- Obtain the actual RAM inputs and form the million-scaled coefficient and the
raw charge `blocks * blockWidth * (alphabet/groups) * (2*alphabet - alphabet/groups)`. -/
def setup : Code := .block [loadFields,loadHeader,calculate]

/-- Exact length of the deterministic straight-line setup. -/
theorem setup_slots : setup.slots = 66 := by decide

private def fieldParam (l : Layout) : ℕ → ℕ
  | 3 => l.groups | 4 => l.axes | 27 => l.header | 8 => l.weights | 9 => l.cells
  | 10 => l.labels | 11 => l.demands | 21 => l.powers | 20 => l.alphabet
  | 17 => l.blockWidth | _ => 0

private def Loaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,27,8,9,10,11,21,20,17] : List Reg), z.reg j = fieldParam l j.val

private def headerParam (l : Layout) : ℕ → ℕ
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 16 => l.blocks | 12 => l.place
  | j => fieldParam l j

private def HeaderLoaded (l : Layout) (z : NatState) :=
  ∀ j ∈ ([3,4,5,6,7,8,9,10,11,12,16,17,20] : List Reg), z.reg j = headerParam l j.val

private theorem run_fields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros loadFields s m loadFields.slots (fun z => Loaded l z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have safe (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 75) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := room.frame; omega)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,by simp [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,NatState.ofWords]⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst j <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        NatState.ofWords,hp,h.groups,h.axes,h.header,h.weights,h.cells,h.labels,h.demands,h.powers,
        h.alphabet,h.blockWidth,fieldParam]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,safe]

private theorem run_header {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hl : Loaded l (.ofWords s m)) :
    BoundedRun pub macros loadHeader s m loadHeader.slots (fun z => HeaderLoaded l z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have hdr : z.reg 27 = l.header := hl _ (by decide)
  have pw : z.reg 21 = l.powers := hl _ (by decide)
  have ax : z.mem (l.header+5) = l.axis := h.axis
  have rb : z.mem (l.header+1) = l.rows := h.rows
  have sc : z.mem (l.header+6) = l.selectors := h.selectors
  have bl : z.mem (l.header+7) = l.blocks := h.blocks
  have pl : z.mem (l.powers+l.axis) = l.place := h.place
  have safe : loadHeader.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,hdr,pw,ax,room.place]
    have := room.header
    have hn : w ≠ 0 := by rintro rfl; norm_num at this
    omega
  apply (loadHeader.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (loadHeader.fixedEval _ z).reg j = _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst j <;>
    simp (config := {decide := true}) [loadHeader,SharedRows.indirect,Code.block,Code.fixedEval,
      Code.evalNat,addressOp,hdr,pw,ax,rb,sc,bl,pl,headerParam] <;> exact hl _ (by decide)

private theorem run_calculate {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (room : l.SetupRoom w)
    (hl : HeaderLoaded l (.ofWords s m)) :
    BoundedRun pub macros calculate s m calculate.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  have d : z.reg 3 = l.groups := hl _ (by decide)
  have b : z.reg 16 = l.blocks := hl _ (by decide)
  have bw : z.reg 17 = l.blockWidth := hl _ (by decide)
  have alph : z.reg 20 = l.alphabet := hl _ (by decide)
  have hd : l.alphabet/l.groups ≤ 2*l.alphabet := by
    rw [two_mul]
    exact (Nat.div_le_self ..).trans (Nat.le_add_right ..)
  have safe : calculate.fixedSafe w (readings pub) z := by
    have raw := room.bothEnds
    simp only [Layout.raw] at raw
    have hn : w ≠ 0 := by rintro rfl; have := room.scale; norm_num at this
    have hs := room.scale
    simp (config := {decide := true}) [calculate,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,d,b,bw,alph,hd,room.positive,room.square,
      room.packet,room.oneEnd,raw,← two_mul,room.twice,hn]
    omega
  apply (calculate.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,by simp [calculate,Code.block,Code.fixedEval,NatState.ofWords]⟩
  intro j hj
  change (calculate.fixedEval _ z).reg j = _
  rcases j with ⟨j,hj'⟩
  change j < 15 at hj
  interval_cases j <;> simp (config := {decide := true}) [calculate,Code.block,Code.fixedEval,
    Code.evalNat,addressOp,d,b,bw,alph,Layout.param,Layout.raw,two_mul] <;> exact hl _ (by decide)

/-- The native setup loads the grouping coordinate and histogram inputs and computes
the raw-wire charge. All shared memory survives the sixty-six instructions. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (h : l.Fields (readings m)) (room : l.SetupRoom w)
    (hf : (pub 0).val = l.frame) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  apply (run_fields pub macros l s m h room hf).seq
  rintro s' m' ⟨hl,hm⟩
  change readings m' = readings m at hm
  apply (run_header pub macros l s' m' (hm ▸ h) room hl).seq
  rintro s'' m'' ⟨hh,hm'⟩
  change readings m'' = readings m' at hm'
  exact (run_calculate pub macros l s'' m'' room hh).mono le_rfl fun z hz =>
    ⟨hz.1,hz.2.trans (hm'.trans hm)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightProgram
section
/-! # Native sparse assembly of the actual team-weight vector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- All three histogram passes start from the ordinary allocated input frame. -/
def program : Code := .block [setup,Phase.init.scan,Phase.shared.scan,Phase.data.scan]

/-- Each group, ordered declaration pair and packed cell is visited once. -/
def ticks (l : Layout) := setup.slots + (Phase.init.ticks l + (Phase.shared.ticks l + Phase.data.ticks l))

/-- Complete output in the physical frame-75 interval. -/
structure Result (l : Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Each public group has its exact rational charge in millionths of a word. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every other physical word survives the histogram program. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- From actual declared lengths, cell labels and receiving data words, the finite
program computes each weight exactly, preserving every other memory address. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m)) :
    BoundedRun pub macros program s m (ticks l) (fun z => Result l (readings m) z.mem) := by
  apply (run_setup pub macros l s m fields room hf).seq
  rintro u mu ⟨hr,hm⟩
  change readings mu = readings m at hm
  have initial : Image .init l (readings m) (readings mu) 0 := by
    rw [hm]
    exact ⟨fun _ _ => by simp [Phase.value], fun _ _ => rfl⟩
  apply (Phase.init.run_scan pub macros l _ u mu fit hr initial).seq
  rintro v mv ⟨hr',ht⟩
  have shared : Image .shared l (readings m) (readings mv) 0 := by
    refine ⟨fun k hk => ?_, ht.outside⟩
    have hv := ht.weights k hk
    simpa [Phase.value,Phase.count,hk,NatState.ofWords,Layout.sharedTotal,TeamNative.scaledWeight] using hv
  apply (Phase.shared.run_scan pub macros l _ v mv fit hr' shared).seq
  rintro u' mu' ⟨hr'',hs⟩
  have data : Image .data l (readings m) (readings mu') 0 := by
    refine ⟨fun k hk => ?_, hs.outside⟩
    simpa [Phase.value,Phase.count,NatState.ofWords,Layout.dataTotal] using hs.weights k hk
  apply (Phase.data.run_scan pub macros l _ u' mu' fit hr'' data).mono le_rfl
  exact fun _ h => ⟨h.2.weights,h.2.outside⟩

/-- Deterministic public bytecode suffices for all three passes. -/
theorem program_deterministic : program.deterministic = true := by decide

/-- A constant setup, a linear scan of cells and a quadratic scan of the symbol
alphabet give the tick bound. -/
theorem ticks_le (l : Layout) :
    ticks l ≤ setup.slots + 32*(l.groups*l.groups+l.cells+l.groups)+6 := by
  change setup.slots + (l.groups*(Phase.init.body.slots+1)+2 +
    (l.groups*l.groups*(Phase.shared.body.slots+1)+2 + (l.cells*(Phase.data.body.slots+1)+2))) ≤ _
  have h0 : Phase.init.body.slots+1 ≤ 32 := by decide
  have h1 : Phase.shared.body.slots+1 ≤ 32 := by decide
  have h2 : Phase.data.body.slots+1 ≤ 32 := by decide
  have b0 := Nat.mul_le_mul_left l.groups h0
  have b1 := Nat.mul_le_mul_left (l.groups*l.groups) h1
  have b2 := Nat.mul_le_mul_left l.cells h2
  rw [show 32*(l.groups*l.groups+l.cells+l.groups) = (l.groups*l.groups)*32+l.cells*32+l.groups*32 by ring]
  omega

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0280x3
section


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsPhysical
section
/-! # The shared seven-word records of a passing physical cube declaration

A strict symbol pair reserves its entire selector prefix and the bits crossing
the chosen cut. The two endpoint views belong to the teams found by the joint
weight scan. Each group charges the incident lists, its arriving data, and one
millionth of its raw padded wire load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical RoutingISA.CubeLengths VPVNP.MotifBase

variable {n d blocks K h : ℕ}

/-- The physical selector prefix followed by the checked crossing bits of a distinct pair. -/
def reserved (blocks K h : ℕ) (D : LengthDeclaration n d) (p : Symbols d) : ℕ :=
  rowSelectorBits n d blocks K h D.1 (Sym2.mk p.val.1 p.val.2) + D.2 (Sym2.mk p.val.1 p.val.2) D.1

/-- Every shared list is charged once to each of its two incident groups. -/
def incident (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) : ℕ :=
  ∑ p : Symbols d, if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0

/-- Total width of data descriptors arriving at one symbol group. -/
def dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) (s : Fin d) : ℕ :=
  ∑ a, if recv a i = s then width a else 0

/-- The actual Section 8.2 joint group weights in native fixed-point units. -/
def groupWords {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : ℕ) : ℕ :=
  if hj : j < d then TeamNative.scaledWeight (incident blocks K h D ⟨j,hj⟩)
    (dataAt recv width D.1 ⟨j,hj⟩) (groupRaw (blocks*(h*b)) D.1 ⟨j,hj⟩) else 0

/-- Dividing the stored weight by the common scale gives the paper's rational charge. -/
theorem groupWords_weight {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (blocks K h b : ℕ) (D : LengthDeclaration n d) (j : Fin d) :
    TeamNative.unscale (groupWords recv width blocks K h b D j.val) =
      incident blocks K h D j + dataAt recv width D.1 j + (groupRaw (blocks*(h*b)) D.1 j : ℚ)/1000000 := by
  simpa only [groupWords,dite_eq_left j.isLt] using TeamNative.unscale_scaledWeight
    (incident blocks K h D j) (dataAt recv width D.1 j) (groupRaw (blocks*(h*b)) D.1 j)

/-- Both endpoints, including two groups assigned to the same team, incur the width charge. -/
theorem sum_incident (blocks K h : ℕ) (D : LengthDeclaration n d) :
    (∑ s, incident blocks K h D s) = 2 * ∑ p, reserved blocks K h D p := by
  simp only [incident,Finset.sum_comm (γ := Fin d),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have he : p.val.1 ≠ p.val.2 := p.property.ne
  have split (s : Fin d) :
      (if s = p.val.1 ∨ s = p.val.2 then reserved blocks K h D p else 0) =
      (if s = p.val.1 then reserved blocks K h D p else 0) +
      (if s = p.val.2 then reserved blocks K h D p else 0) := by
    by_cases a : s = p.val.1
    · subst s; simp [he]
    · simp [a]
  simp [split,Finset.sum_add_distrib,two_mul]

/-- Every data descriptor is charged to the unique group of its destination label. -/
theorem sum_dataAt {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (i : Fin (n+1)) : (∑ s, dataAt recv width i s) = ∑ a, width a := by
  simp only [dataAt,Finset.sum_comm (γ := Fin d)]
  simp

/-- The shared writer's actual declaration inputs, including the closed selector prefix. -/
structure DeclarationFields (l : Layout) (mem : ℕ → ℕ) (blocks K h : ℕ) (D : LengthDeclaration n d) : Prop where
  /-- The shared group count equals the symbol alphabet size. -/
  groups : l.groups = d
  /-- All physical directions occur in each declared row. -/
  axes : l.axes = n+1
  /-- The grouping uses the declared coordinate word. -/
  axis : l.axis = D.1.val
  /-- The square array holds the declared unordered-pair widths. -/
  stored : StoredRows mem l.lengths D.2
  /-- Fixed-length selector prefix of each strict row. -/
  selectors : l.selectors =
    2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h

/-- A physical row reserves exactly the packet selectors followed by the real cut bits. -/
theorem DeclarationFields.width {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (f : DeclarationFields l mem blocks K h D) (p : Symbols d) :
    l.selectors + l.crossWidth mem p.val.1 p.val.2 = reserved blocks K h D p := by
  have hs := f.stored p.val.1 p.val.2 D.1
  rw [entryOrder_val,ite_eq_left p.property.le] at hs
  rw [← Nat.add_assoc] at hs
  rw [Layout.crossWidth,f.axes,f.axis,f.groups,hs,f.selectors,reserved,Owned.strict_rowSelectorBits]

/-- All seven output words of an actual strict pair: tag, both greedy owners, the
physical length, source word, and both ordered destination buffers. -/
theorem Layout.Image.physicalRow {l : Layout} {orig before mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    (fields : DeclarationFields l before blocks K h D)
    (team : TeamNative.Layout) (ws : ℕ → ℕ) (tables : TeamNative.Tables team ws orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        reserved blocks K h D p,0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  have hdst : p.val.2.val < l.groups := fields.groups ▸ p.val.2.isLt
  rw [image.rows _ hdst _ p.property (l.index_lt p.property hdst),Layout.row,
    fields.width p,teamOwners,tables.owners _ (teamGroups ▸ p.val.1.isLt),
    tables.owners _ (teamGroups ▸ p.val.2.isLt)]

/-- On a passing broadcast the shared width uses the actual subtotal of the
selected packets and singletons at the least minimizing coordinate. -/
theorem reserved_passing (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (pass : passesLengths b s select D) (p : Symbols d) :
    reserved blocks K h D p = rowSelectorBits n d blocks K h (chosen b s select) (Sym2.mk p.val.1 p.val.2) +
      subtotals itemRow (crossCount b s select) (chosen b s select) (Sym2.mk p.val.1 p.val.2) (chosen b s select) := by
  rw [(passesLengths_iff ..).mp pass]
  rfl

/-- Read the public crossing words using the grouping coordinate of the selected path. -/
def decoded (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) : LengthDeclaration n d :=
  (chosen b s select,fun r i => readCode _ (raw.2 r i))

/-- The broadcast check forces the coordinate and every declared physical row. -/
theorem decoded_passes (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    readCode _ raw.1 = (decoded b s select raw).1.val ∧ passesLengths b s select (decoded b s select raw) := by
  obtain ⟨i,hi,passes⟩ := hp
  have eq : i = chosen b s select := congrArg Prod.fst ((passesLengths_iff ..).mp passes)
  subst i
  exact ⟨hi,passes⟩

/-- Reading the output of the shared pass on a passing broadcast gives the owners
chosen from the physical joint weights and the selector-plus-crossing payload of
the selected path. Both endpoint addresses use the ordered symbol-pair banks. -/
theorem Layout.Image.passingBroadcast {l : Layout} {orig before mem : ℕ → ℕ}
    (image : l.Image before (l.dataCount+l.groups.choose 2) mem)
    {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw)
    (fields : DeclarationFields l before blocks K h (decoded b s select raw))
    (team : TeamNative.Layout) (tables : TeamNative.Tables team
      (groupWords recv width blocks K h b (decoded b s select raw)) orig team.groups before)
    (teamGroups : team.groups = d) (teamOwners : l.owners = team.owners) (p : Symbols d) (j : Fin 7) :
    let ws := groupWords recv width blocks K h b (decoded b s select raw)
    let i := chosen b s select
    let r := Sym2.mk p.val.1 p.val.2
    mem (l.address (l.rowIndex p.val.1 p.val.2)+j.val) =
      ![0,(TeamNative.owner team.r ws p.val.1).val,(TeamNative.owner team.r ws p.val.2).val,
        rowSelectorBits n d blocks K h i r + subtotals itemRow (crossCount b s select) i r i,
        0,l.view p.val.1 p.val.2,l.view p.val.2 p.val.1] j := by
  rw [image.physicalRow fields team _ tables teamGroups teamOwners p j]
  rw [reserved_passing b s select _ (decoded_passes b s select raw hp).2]


end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeSharedRowsCharge
section
/-! # Total group charge for the emitted strict-pair records of Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open Physical VPVNP.MotifBase
variable {n d blocks K h : ℕ}

/-- The strict rows exhaust the selected cut width and all packet selectors.
The omitted diagonal rows have no selector or crossing bit on this cut. -/
theorem sum_reserved (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ p : Symbols d, reserved blocks K h D p) = cutWidth b s select (chosen b s select) +
      Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  rw [← reserved_sum b s select D hp]
  let f (p : Symbols d) := Sym2.sortEquiv.symm ⟨p.val,p.property.le⟩
  have inj : Function.Injective f := by
    intro p q eq
    exact Subtype.ext (congrArg (fun x : {q : Fin d × Fin d // q.1 ≤ q.2} => x.val) (Sym2.sortEquiv.symm.injective eq))
  apply Fintype.sum_of_injective f inj
  · intro r hr
    let v := Sym2.sortEquiv r
    have eq : Sym2.mk v.val.1 v.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have diag : r.IsDiag := by
      rw [← eq,Sym2.mk_isDiag_iff]
      apply v.property.antisymm
      by_contra! lt
      exact hr ⟨⟨v.val,lt⟩,eq⟩
    have d0 : D.2 r D.1 = 0 := by
      rw [(passesLengths_iff ..).mp hp]
      exact diagonal_row_width b s select _ r diag
    rw [d0,diagonal_row_selectors _ _ _ _ _ _ _ diag,Nat.zero_add]
  · intro p
    exact Nat.add_comm ..

/-- All groups together charge the original padded width at most twice. -/
theorem sum_groupRaw_le (S : ℕ) (i : Fin (n+1)) :
    (∑ s : Fin d, groupRaw S i s) ≤ 2*(S*(d^(n+1))^2) := by
  cases d with
  | zero => simp
  | succ k =>
    apply Nat.le_of_mul_le_mul_right (c := k+1)
    · rw [Finset.sum_mul]
      have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => groupRaw_le S i (j : Fin (k+1)))
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm (k+1)] using bound
    · omega

/-- In native units, the total joint weight is bounded by twice the selected
communication, the actual total incoming data, and twice the original raw width.
This is the combinatorial bound on page 30 before applying the numerical scales. -/
theorem total_groupWords_le {A : Type*} [Fintype A] (recv : A → Label (n+1) d) (width : A → ℕ)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ j : Fin d, groupWords recv width blocks K h b D j) ≤
      1000000*(2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h) +
        ∑ a, width a) + 2*(blocks*(h*b)*(d^(n+1))^2) := by
  simp only [groupWords,dite_eq_left (Fin.isLt _),TeamNative.scaledWeight,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  change 1000000*((∑ j : Fin d, incident blocks K h D j) + ∑ j : Fin d, dataAt recv width D.1 j) +
    (∑ j : Fin d, groupRaw (blocks*(h*b)) D.1 j) ≤ _
  rw [sum_incident,sum_reserved b s select D hp,sum_dataAt]
  exact Nat.add_le_add_left (sum_groupRaw_le _ _) _

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupPhysicalRows
section
/-! # Group-weight words for the strict shared-record schedule

The square declaration matrix is scanned in both orders. The physical emitter
visits each increasing pair once. For a fixed group, its neighboring symbols
correspond bijectively to the emitted records incident to that group.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

variable {n d blocks K h : ℕ}

private def neighborRow (s : Fin d) (t : {t : Fin d // s ≠ t}) : Symbols d :=
  if h : s < t.val then ⟨(s,t.val),h⟩ else ⟨(t.val,s),lt_of_le_of_ne (le_of_not_gt h) t.property.symm⟩

private theorem neighborRow_pair (s : Fin d) (t : {t : Fin d // s ≠ t}) :
    Sym2.mk (neighborRow s t).val.1 (neighborRow s t).val.2 = Sym2.mk s t.val := by
  unfold neighborRow
  split <;> first | rfl | exact Sym2.eq_swap

/-- The square-matrix histogram reads exactly the lengths of the strict shared
records charged by the emitter, including co-located team endpoints. -/
theorem incidentWidth_eq_strict (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :
    incidentWidth blocks K h D s = SharedRows.incident blocks K h D s := by
  let width (r : Sym2 (Fin d)) := D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r
  let cost (p : Symbols d) := if s = p.val.1 ∨ s = p.val.2 then SharedRows.reserved blocks K h D p else 0
  have injective : Function.Injective (neighborRow s) := by
    intro x y hxy
    apply Subtype.ext
    apply (Sym2.mkEmbedding s).injective
    exact (neighborRow_pair s x).symm.trans ((congrArg (fun p : Symbols d => Sym2.mk p.val.1 p.val.2) hxy).trans
      (neighborRow_pair s y))
  have uncovered (p : Symbols d) (miss : p ∉ Set.range (neighborRow s)) : cost p = 0 := by
    apply ite_eq_right
    rintro (hp|hp)
    · subst s
      exact miss ⟨⟨p.val.2,p.property.ne⟩,Subtype.ext (by simp [neighborRow,p.property])⟩
    · subst s
      exact miss ⟨⟨p.val.1,p.property.ne'⟩,Subtype.ext (by simp [neighborRow,p.property.not_gt])⟩
  have hit (t : {t : Fin d // s ≠ t}) : width (Sym2.mk s t.val) = cost (neighborRow s t) := by
    have belongs : s = (neighborRow s t).val.1 ∨ s = (neighborRow s t).val.2 := by
      unfold neighborRow
      split <;> simp
    simp only [cost,ite_eq_left belongs,SharedRows.reserved,neighborRow_pair,width,add_comm]
  calc
    incidentWidth blocks K h D s = ∑ t : {t : Fin d // s ≠ t}, width (Sym2.mk s t.val) := by
      rw [← sum_subtype (univ.filter fun t : Fin d => s ≠ t) (fun _ => by simp)
        (fun t => width (Sym2.mk s t)),sum_filter]
      simp only [incidentWidth,ne_eq,ite_not,width]
    _ = ∑ p, cost p := Fintype.sum_of_injective (neighborRow s) injective _ cost uncovered hit
    _ = _ := rfl

/-- The exact group words read for routing are the integer joint costs used by
the least-load pass. Both physical enumerations use the same original deliveries. -/
theorem PhysicalImage.weight_eq_groupWords {l : Layout} {mem : ℕ → ℕ} {b : ℕ}
    {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l mem blocks b K h D label recv w) (s : Fin l.groups) :
    l.weight mem s.val = SharedRows.groupWords (label ∘ recv) w blocks K h b D s.val := by
  rw [image.weight_eq,incidentWidth_eq_strict,SharedRows.groupWords,dite_eq_left s.isLt]
  rfl

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0299x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightSchedule
section
/-! # Composing the sparse weight pass with native least-load assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed group schedule first computes frame 75, then assigns the groups from it. -/
def schedule : Code := program.seq TeamNative.assignGroupsNative

/-- The final physical arrays of the combined schedule. -/
structure ScheduleResult (l : Layout) (teams : TeamNative.Layout) (orig mem : ℕ → ℕ) : Prop where
  /-- Computed joint weights remain available after team assignment. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = l.weight orig s
  /-- Every team holds the exact result of the greedy traversal of these actual weights. -/
  totals : ∀ j : Fin (teams.r+1), mem (teams.totals+j.val) = TeamNative.loads teams.r (l.weight orig) l.groups j
  /-- Every group has the first minimizing team in public order. -/
  owners : ∀ s < l.groups, mem (teams.owners+s) = (TeamNative.owner teams.r (l.weight orig) s).val
  /-- All addresses outside the three output arrays retain their original word. -/
  other : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → (∀ j : Fin (teams.r+1), a ≠ teams.totals+j.val) →
    (∀ s < l.groups, a ≠ teams.owners+s) → mem a = orig a

/-- The finite schedule reads the actual symbol rows and deliveries, builds each
joint group weight and writes the first-minimum owners and resulting team totals. -/
theorem run_schedule {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (hf : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (room : l.SetupRoom w) (fit : l.Fits w (readings m))
    (al : teams.Allocated w) (frameFit : l.frame+77 < 2^w)
    (frame : teams.Frame l.frame (readings m)) (hg : teams.groups = l.groups)
    (hw : teams.weights = l.weights)
    (sep : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i)
    (hsum : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^w) :
    BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  apply (run_program pub macros l s m hf fields room fit).seq
  intro u mu hu
  change Result l (readings m) (readings mu) at hu
  have tf : teams.Frame (readings pub 0) (readings mu) := by
    rw [hf]
    exact ⟨(hu.outside _ (sep 1 (by decide))).trans frame.teamCount,
      (hu.outside _ (sep 74 (by decide))).trans frame.groupCount,
      (hu.outside _ (sep 75 (by decide))).trans frame.weightBase,
      (hu.outside _ (sep 76 (by decide))).trans frame.totalBase,
      (hu.outside _ (sep 77 (by decide))).trans frame.ownerBase⟩
  have run := TeamNative.run_assignGroupsNative pub macros u mu teams (l.weight (readings m))
    al (hf ▸ frameFit) tf (by rw [hg,hw]; exact hu.weights) (hg ▸ hsum)
  apply run.mono le_rfl
  intro z hz
  obtain ⟨_,ht⟩ := hz
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have hi' : i < teams.groups := hg ▸ hi
    exact (ht.other _ (hw ▸ al.weightsTotals i hi') (hw ▸ al.weightsOwners i hi')).trans (hu.weights i hi)
  · rw [← hg]
    exact ht.totals
  · rw [← hg]
    exact ht.owners
  · intro a ha ht' ho
    exact (ht.other a ht' (hg ▸ ho)).trans (hu.outside a ha)

/-- The histogram and least-load scans are entirely deterministic. -/
theorem schedule_deterministic : schedule.deterministic = true := by decide

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightPhysicalSchedule
section
/-! # Physical communication loads of the native team schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- Rational joint cost of a symbol, using its actual incident shared lists,
incoming deliveries and original padded wire slots. -/
def jointCost (blocks b K h : ℕ) (D : LengthDeclaration n l.groups)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ) (s : Fin l.groups) : ℚ :=
  (incidentWidth blocks K h D s : ℚ) + (incomingWidth label recv w D.1 s : ℚ) +
    (groupRaw (blocks*(h*b)) D.1 s : ℚ)/1000000

/-- The group-weight word is an exact representation of its physical cost. -/
theorem ScheduleResult.weight_physical (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (s : Fin l.groups) :
    TeamNative.unscale (mem (l.weights+s.val)) = jointCost blocks b K h D label recv w s := by
  rw [result.weights s.val s.isLt, image.weight_eq, TeamNative.unscale_scaledWeight]
  rfl

theorem range_sum (f : ℕ → ℚ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- The rational weight held by an actual physical team is bounded by the mean
plus the maximal physical symbol weight. -/
theorem ScheduleResult.team_physical_le (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (M : ℚ) (hM : 0 ≤ M)
    (hgroup : ∀ s, jointCost blocks b K h D label recv w s ≤ M) (j : Fin (teams.r+1)) :
    TeamNative.unscale (mem (teams.totals+j.val)) ≤
      (∑ s, jointCost blocks b K h D label recv w s)/(teams.r+1) + M := by
  let f (k : ℕ) := TeamNative.unscale (l.weight orig k)
  have fe (s : Fin l.groups) : f s.val = jointCost blocks b K h D label recv w s := by
    simp only [f,image.weight_eq,TeamNative.unscale_scaledWeight,jointCost]
  have sum : ((List.range l.groups).map f).sum = ∑ s, jointCost blocks b K h D label recv w s := by
    rw [range_sum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun s _ => fe s
  rw [result.totals,congrFun (TeamNative.loads_unscale teams.r (l.weight orig) l.groups) j,← sum]
  apply assigned_weight_le _ M hM
  intro t ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  exact ⟨by unfold TeamNative.unscale; positivity,
    (fe ⟨k,List.mem_range.mp hk⟩).trans_le (hgroup _)⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalGreedyTally
section
/-! # Native greedy ownership in the tagged path expansion

The owner of each symbol is computed from the actual selected cut, its crossing
lists, incoming deliveries and raw padded slots. Thus two selector tuples can
give different team allocations in the same polynomial path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

variable {n d blocks b h K s B D r : ℕ} {Cell A : Type*} [Fintype A]

/-- The integral weight word charged to the group entering the first-minimum schedule.
Addresses outside the group list have zero weight. -/
def declarationWeight (blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ) (k : ℕ) : ℕ :=
  if hk : k < d then TeamNative.scaledWeight (incidentWidth blocks K h decl ⟨k,hk⟩)
    (incomingWidth label recv dataWidth decl.1 ⟨k,hk⟩) (groupRaw (blocks*(h*b)) decl.1 ⟨k,hk⟩)
  else 0

/-- Group ownership in the physical schedule generated from the unique passing declaration. -/
def greedyOwner (r b s : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (dataWidth : A → ℕ)
    (select : Packet n d blocks → Selector n K h) (g : Fin d) : Fin (r+1) :=
  let i := chosen b s select
  let decl : LengthDeclaration n d := (i,subtotals itemRow (crossCount b s select) i)
  TeamNative.owner r (declarationWeight blocks b K h decl label recv dataWidth) g.val

theorem loads_congr (r k : ℕ) (f g : ℕ → ℕ) (he : ∀ j < k, f j = g j) :
    TeamNative.loads r f k = TeamNative.loads r g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [TeamNative.loads,ih (fun j hj => he j (by omega)),he k (by omega)]

/-- The owner RAM word written by the native group-weight program equals the physical
least-loaded team for this very selector tuple. -/
theorem greedyOwner_stored {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    {decl : LengthDeclaration n l.groups} (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select decl) (label : Fin l.cells → Label (n+1) l.groups)
    (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv dataWidth)
    (g : Fin l.groups) :
    mem (teams.owners+g.val) = (greedyOwner teams.r b s label recv dataWidth select g).val := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp pass
  rw [result.owners g g.isLt]
  unfold greedyOwner TeamNative.owner
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk : j < l.groups := hj.trans g.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

section Network
variable {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {Param Gadget E : Type*} [Fintype Param] [Fintype Gadget] [Field E]

set_option synthInstance.maxSize 768 in
/-- The mean-balanced physical placement and the path's own native greedy team assignment
give the original network value as the sum of the realized team tallies. -/
theorem value_eq_greedy_tallied_paths {m : ℕ} (N : Network D P bits) (cell : N.Site → C)
    (recv : A → C) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (nodup : cs.Nodup) (cover : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords (Fin (r+1)) Param Gadget B N tags) :
    let slot := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb budget
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally (a : Path N cell n d (blocksFor W (h*b) (d^(n+1))) b h K s) :=
      pathTally slot tags x (fun _ => pos) words label (greedyOwner r b s label recv dataWidth a.2.2.2.1) a
    N.value (fun v e p => interpret values (tags v e p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  rw [value_eq_physical_paths N cell slot tags x (fun _ => pos) values (fun _ => valid),Finset.sum_filter]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) ?_
  intro a _
  by_cases hz : record a = 0
  · simp only [hz,ne_self_iff_false,ite_false]
    exact congrArg (interpret values) hz
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x (fun _ => pos) words label
      (greedyOwner r b s label recv dataWidth a.2.2.2.1) values a hz

end Network
end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeRoom
section
/-! # The one-epoch team bound on the native output array

Equation (8.1) bounds the total shared widths. A fixed packet has a bounded
ratio of shared to raw width, and the balanced cell labels bound all incoming
data for each symbol. Together these give the constants on page 30 for every
word written by the verified team assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase Finset

variable {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The total physical load in rational word units, using the exact lengths
in a passing declaration. -/
theorem sum_jointCost_le (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤
      2*(cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) +
      (∑ a, w a : ℕ) + 2*(padded n l.groups blocks (h*b) : ℚ)/1000000 := by
  have raw : ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ) ≤
      2*(padded n l.groups blocks (h*b) : ℚ) := by
    unfold padded
    exact_mod_cast SharedRows.sum_groupRaw_le (d := l.groups) (blocks*(h*b)) D.1
  have eq : (∑ u, jointCost blocks b K h D label recv w u) =
      ((∑ u, incidentWidth blocks K h D u : ℕ) : ℚ) + (∑ u, incomingWidth label recv w D.1 u : ℕ) +
        ((∑ u : Fin l.groups, groupRaw (blocks*(h*b)) D.1 u : ℕ) : ℚ)/1000000 := by
    simp [jointCost,sum_add_distrib,sum_div]
  rw [eq,sum_incidentWidth b s select D pass,sum_incomingWidth]
  push_cast
  have h := div_le_div_of_nonneg_right raw (by norm_num : (0 : ℚ) ≤ 1000000)
  push_cast at h
  linarith only [h]

/-- The verified physical cut of this declaration bounds the total group load. -/
theorem sum_jointCost_le_cut (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 := by
  let W : ℝ := volume
  let P : ℝ := padded n l.groups blocks (h*b)
  have posW : 0 ≤ W := by dsimp [W]; positivity
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  have hdata : ((∑ a, w a : ℕ) : ℝ) ≤ W/4096 := by
    have := Nat.cast_le (α := ℝ).mpr dataRoom
    dsimp only [W]
    push_cast at this ⊢
    linarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at dir
  have rate : 2/Real.sqrt (n+1)+(n+1)/l.groups+η ≤ (2 : ℝ)/10^6 := by linarith
  have dtotal : ((cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n l.groups blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℕ) : ℝ) ≤
      (5*W)*((2 : ℝ)/10^6) := by
    push_cast
    exact dir.trans ((mul_le_mul_of_nonneg_left rate (show 0 ≤ P by dsimp [P]; positivity)).trans
      (mul_le_mul_of_nonneg_right hP (by norm_num)))
  apply Rat.cast_le (K := ℝ) |>.mp
  have he := Rat.cast_le (K := ℝ) |>.mpr (sum_jointCost_le (label := label) (recv := recv) (w := w) s select pass)
  push_cast at he dtotal ⊢
  dsimp only [P,W] at hdata hP posW dtotal
  push_cast at hdata
  linarith only [he,hdata,hP,posW,dtotal]

/-- The aggregate bound only depends on the verified row declaration and physical
widths, so it can be established before allocating or running the team passes. -/
theorem sum_jointCost_le_volume (s : ℕ) (select : Packet n l.groups blocks → Selector n K h)
    (pass : passesLengths b s select D) (volume : ℕ) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*volume)
    (dataRoom : 4096*(∑ a, w a) ≤ volume) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ (volume : ℚ)/1024 :=
  sum_jointCost_le_cut s select pass volume η fixed (chosen_coordinate_budget b s select hd hη width selector)
    groupRoom paddingRoom dataRoom

/-- One symbol's incident, delivered and padded widths fit a single team
charge before any native schedule has been executed. -/
theorem jointCost_le_symbol_budget (s : ℕ)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X R M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(R+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (localRoom : 1024*(10*(M+1)+4)*(R+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(R+1)))
    (u : Fin l.groups) : jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024 := by
  let W : ℝ := (X*(R+1) : ℕ)
  let P : ℝ := padded n l.groups blocks (h*b)
  have hP : P ≤ 5*W := by dsimp only [P,W]; exact_mod_cast paddingRoom
  apply Rat.cast_le (K := ℝ) |>.mp
  have hd' : 0 < (l.groups : ℝ) := by exact_mod_cast hd
  have hr : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 2*P/l.groups := by
    apply (le_div_iff₀ hd').mpr
    dsimp only [P,padded]
    exact_mod_cast groupRaw_le (blocks*(h*b)) D.1 u
  have hi : (incidentWidth blocks K h D u : ℝ) ≤ M*(groupRaw (blocks*(h*b)) D.1 u : ℝ) := by
    exact_mod_cast incidentWidth_le_raw b s select D pass u M hM packet
  have hinc := incomingWidth_le label recv w D.1 u W balanced
  have raw : (groupRaw (blocks*(h*b)) D.1 u : ℝ) ≤ 10*W/l.groups := hr.trans
    (div_le_div_of_nonneg_right (by linarith) hd'.le)
  have rough := mul_le_mul_of_nonneg_left raw (show (0 : ℝ) ≤ M by positivity)
  have charge : (jointCost blocks b K h D label recv w u : ℝ) ≤ (10*(M+1)+4)*W/l.groups := by
    rw [jointCost]
    push_cast
    have hrpos : 0 ≤ (groupRaw (blocks*(h*b)) D.1 u : ℝ) := by positivity
    calc
      _ ≤ M*(10*W/l.groups) + 4*W/l.groups + 10*W/l.groups := by
        linarith only [hi,hinc,rough,raw,hrpos]
      _ = _ := by ring
  have cap : (10*(M+1)+4)*W/l.groups ≤ (X : ℝ)/1024 := by
    apply (div_le_iff₀ hd').mpr
    have room : 1024*(10*((M : ℝ)+1)+4)*(R+1) ≤ l.groups := by exact_mod_cast localRoom
    have := mul_le_mul_of_nonneg_left room (show (0 : ℝ) ≤ X by positivity)
    dsimp only [W]; push_cast
    nlinarith only [this]
  push_cast
  exact charge.trans cap

/-- The native schedule at the verified cut fits the total and per-team exterior budgets. -/
theorem ScheduleResult.team_le_exterior_of_cut (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (dir : (cutWidth b s select (chosen b s select) : ℝ) +
      ∑ _p : Packet n l.groups blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n l.groups blocks (h*b) * (2/Real.sqrt (n+1)+(n+1)/l.groups+η))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 := by
  have total := sum_jointCost_le_cut (label := label) (recv := recv) s select pass
    (X*(teams.r+1)) η fixed dir groupRoom paddingRoom dataRoom
  refine ⟨total,fun j => ?_⟩
  have maxGroup := jointCost_le_symbol_budget s select pass X teams.r M hM hd packet balanced localRoom paddingRoom
  have team := result.team_physical_le image ((X : ℚ)/1024) (by positivity) maxGroup j
  have hR : 0 < (teams.r : ℚ)+1 := by positivity
  have mean : (∑ u, jointCost blocks b K h D label recv w u)/(teams.r+1) ≤ (X : ℚ)/1024 := by
    apply (div_le_iff₀ hR).mpr
    push_cast at total
    linarith only [total]
  linarith only [team,mean,show (0 : ℚ) ≤ X by positivity]

/-- From the actual packet identity estimates and the balancing and padding
budgets, all native group words together use at most `X₀R/1024` units. Each
native team word uses at most `X₀/256` units. -/
theorem ScheduleResult.team_le_exterior (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (s : ℕ) (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select D)
    (X M : ℕ) (hM : 1 ≤ M) (hd : 0 < l.groups) (η : ℝ) (hη : 0 ≤ η)
    (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (packet : h*s + MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h ≤ M*(2^n*(h*b)))
    (width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (balanced : ∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
      4*((X*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ))
    (groupRoom : (n+1 : ℝ)/l.groups ≤ 1/10^6)
    (localRoom : 1024*(10*(M+1)+4)*(teams.r+1) ≤ l.groups)
    (paddingRoom : padded n l.groups blocks (h*b) ≤ 5*(X*(teams.r+1)))
    (dataRoom : 4096*(∑ a, w a) ≤ X*(teams.r+1)) :
    (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256 :=
  result.team_le_exterior_of_cut image s select pass X M hM hd η fixed packet
    (chosen_coordinate_budget b s select hd hη width selector) balanced groupRoom localRoom paddingRoom dataRoom

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightCheckedSchedule
section
/-! # Checked native group schedules and their exact aggregate load -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem loads_sum (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) :
    (∑ j, TeamNative.loads r ws k j) = ∑ i ∈ Finset.range k, ws i := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    let j := TeamNative.owner r ws k
    let x := TeamNative.loads r ws k
    change (∑ i, Function.update x j (x j + ws k) i) = _
    rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Finset.sum_range_succ, ← ih]
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
    change x j + ws k + ∑ u ∈ Finset.univ.erase j, x u = (∑ u, x u)+ws k
    omega

/-- The sum of the actual team-total words counts every group charge exactly once. -/
theorem ScheduleResult.aggregate {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) :
    (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ i ∈ Finset.range l.groups, l.weight orig i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [result.totals, loads_sum]

/-- Aggregate physical cost represented by the written team totals. -/
theorem ScheduleResult.aggregate_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) :
    TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) =
      ∑ s, jointCost blocks b K h D label recv w s := by
  rw [result.aggregate,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simpa [TeamNative.unscale, result.weights s.val s.isLt] using result.weight_physical image s

/-- The paper's physical aggregate and team bounds make the exact native
capacity predicates true on the output memory of an authentic schedule. -/
theorem ScheduleResult.passes_of_physical {l : Layout} {teams : TeamNative.Layout}
    {orig mem : ℕ → ℕ} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ} (result : ScheduleResult l teams orig mem)
    (image : PhysicalImage l orig blocks b K h D label recv w) (X : ℕ)
    (caps : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(teams.r+1) : ℕ) : ℚ)/1024 ∧
      ∀ j : Fin (teams.r+1), TeamNative.unscale (mem (teams.totals+j.val)) ≤ (X : ℚ)/256) :
    (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem := by
  rw [TeamBudget.Layout.passes_iff_rational]
  refine ⟨fun i hi => caps.2 ⟨i,hi⟩,?_⟩
  change TeamNative.unscale (∑ i ∈ Finset.range (teams.r+1), mem (teams.totals+i)) ≤ _
  rw [result.aggregate_physical image]
  simpa only [Nat.cast_mul] using caps.1

/-- Actual histogram and group assignment followed by the two independent capacity checks. -/
def checkedSchedule : Code := schedule.seq TeamBudget.check

/-- The native checks on the physical arrays agree with the mathematical group weights. -/
theorem ScheduleResult.passes_iff {l : Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    (result : ScheduleResult l teams orig mem) (X₀ : ℕ) :
    let budget : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
    budget.Passes mem ↔
      (∀ j, TeamNative.loads teams.r (l.weight orig) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight orig i) ≤ budget.totalLimit := by
  dsimp only [TeamBudget.Layout.Passes, TeamBudget.Layout.prefix]
  rw [result.aggregate]
  apply and_congr_left
  intro _
  exact ⟨fun h j => result.totals j ▸ h j.val j.isLt, fun h i hi => result.totals ⟨i,hi⟩ ▸ h ⟨i,hi⟩⟩

/-- From the verified schedule execution, the physical capacity test returns
exactly when the computed allocation obeys the per-team and aggregate bounds. -/
theorem checked_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (teams : TeamNative.Layout) (s : Bank w) (m : Memory w) (X₀ : ℕ)
    (hs : BoundedRun pub macros schedule s m (ticks l+TeamNative.assignmentTicks teams)
      (fun z => ScheduleResult l teams (readings m) z.mem))
    (budget : TeamBudget.Layout) (hb : budget = ⟨teams.r+1,X₀,teams.totals⟩)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    (separate : ∀ f ∈ ([1,31,76] : List ℕ),
      (∀ i < l.groups, readings pub 0+f ≠ l.weights+i) ∧
      (∀ j : Fin (teams.r+1), readings pub 0+f ≠ teams.totals+j.val) ∧
      (∀ i < l.groups, readings pub 0+f ≠ teams.owners+i)) :
    TestRun pub macros checkedSchedule s m
      (ticks l+TeamNative.assignmentTicks teams+(TeamBudget.setup.slots+budget.teams*(TeamBudget.row.slots+1)+1))
      ((∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ budget.teamLimit) ∧
        (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ budget.totalLimit)
      (fun z => ScheduleResult l teams (readings m) z.mem) := by
  subst budget
  let cap : TeamBudget.Layout := ⟨teams.r+1,X₀,teams.totals⟩
  let ok := (∀ j, TeamNative.loads teams.r (l.weight (readings m)) l.groups j ≤ cap.teamLimit) ∧
    (∑ i ∈ Finset.range l.groups, l.weight (readings m) i) ≤ cap.totalLimit
  have stage (u : Bank w) (mu : Memory w) (hr : ScheduleResult l teams (readings m) (readings mu)) :
      TestRun pub macros TeamBudget.check u mu
        (TeamBudget.setup.slots+cap.teams*(TeamBudget.row.slots+1)+1) ok
        (fun z => ScheduleResult l teams (readings m) z.mem) := by
    have keep (f : ℕ) (hf : f ∈ ([1,31,76] : List ℕ)) :
        readings mu (readings pub 0+f) = readings m (readings pub 0+f) :=
      hr.other _ (separate f hf).1 (separate f hf).2.1 (separate f hf).2.2
    have fs : cap.Fields (readings pub 0) (readings mu) :=
      ⟨(keep 1 (by decide)).trans fields.teams,
       (keep 31 (by decide)).trans fields.X₀,(keep 76 (by decide)).trans fields.totals⟩
    apply (TeamBudget.check_test pub macros cap u mu fs fit).mono le_rfl (hr.passes_iff X₀)
    intro z hz
    rw [hz]
    exact hr
  exact ((hs.asTest schedule_deterministic).seq stage).mono le_rfl (Iff.of_eq (true_and ok)) (fun _ h => h)

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBankPhysical
section
/-! # The two-word receiving-cell directory realizes the physical team assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM BorderVNP.Cube
open BorderVNP.Cube.GroupWeights

variable {l : Layout} {g : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {old after : ℕ → ℕ} {n blocks b K h : ℕ} {D : Physical.LengthDeclaration n g.groups}
variable {label : Fin g.cells → Cube.Label (n+1) g.groups}
variable {A : Type*} [Fintype A] {recv : A → Fin g.cells} {width : A → ℕ}

/-- The bank installer consumes the actual label and owner arrays. The
three output banks of the preceding team schedule lie after the label array. -/
structure ScheduleLayout (l : Layout) (g : GroupWeights.Layout) (teams : TeamNative.Layout) : Prop where
  /-- Both passes enumerate exactly the same cells. -/
  cells : l.cells=g.cells
  /-- Both use the same coordinate alphabet. -/
  groups : l.groups=g.groups
  /-- The label word addresses agree. -/
  labels : l.labels=g.labels
  /-- The chosen positional factor agrees. -/
  place : l.place=g.place
  /-- The group-owner address is the schedule's actual output. -/
  owners : l.owners=teams.owners
  /-- All computed group weights follow the immutable labels. -/
  weightSep : g.labels+g.cells ≤ g.weights
  /-- The team totals follow the immutable labels. -/
  totalSep : g.labels+g.cells ≤ teams.totals
  /-- The emitted owners follow the immutable labels. -/
  ownerSep : g.labels+g.cells ≤ teams.owners

/-- The owner lookup in the new directory is the greedy owner of the actual
chosen digit of this cell's geometric label. -/
theorem ScheduleLayout.cell_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    l.owner after c.val = (TeamNative.owner teams.r (g.weight old) (label c D.1).val).val := by
  have preserve : after (g.labels+c.val) = old (g.labels+c.val) := by
    apply res.other
    · intro t _; have := layout.weightSep; have := c.isLt; omega
    · intro t; have := layout.totalSep; have := c.isLt; omega
    · intro t _; have := layout.ownerSep; have := c.isLt; omega
  have digit : l.group after c.val = (label c D.1).val := by
    rw [Layout.group,layout.labels,layout.groups,layout.place,preserve]
    exact image.symbol_eq c
  rw [Layout.owner,layout.owners,digit]
  exact res.owners _ (label c D.1).isLt

/-- In rational units this is the first least-loaded team after all symbols
preceding the cell's chosen symbol have been assigned. -/
theorem ScheduleLayout.rational_owner (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old after) (image : PhysicalImage g old blocks b K h D label recv width)
    (c : Fin g.cells) :
    let t := label c D.1
    let prior := (List.finRange t.val).map (fun j ↦ jointCost blocks b K h D label recv width
      ⟨j.val, j.isLt.trans t.isLt⟩)
    l.owner after c.val = (firstMinimum (assignGroups prior (fun _ : Fin (teams.r+1) ↦ 0))).val := by
  intro t prior
  have he : ((List.range t.val).map (fun j ↦ TeamNative.unscale (g.weight old j))) = prior := by
    apply List.ext_getElem (by simp [prior])
    intro j hj hj'
    have hjt : j<t.val := by simpa using hj
    have h : TeamNative.unscale (g.weight old j) = jointCost blocks b K h D label recv width
        ⟨j,hjt.trans t.isLt⟩ := by
      rw [← res.weights j (hjt.trans t.isLt)]
      exact res.weight_physical image ⟨j,hjt.trans t.isLt⟩
    simpa only [prior,List.getElem_map,List.getElem_range,List.getElem_finRange,Fin.val_cast] using h
  rw [layout.cell_owner res image c, TeamNative.owner,← he,← TeamNative.loads_unscale,
    TeamNative.firstMinimum_unscale]

/-- The actual register-machine loop publishes the correct first-minimum
owner and the true absolute input-bank address for every cell. -/
theorem install_physical {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s : Bank W) (m : Memory W) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits W) (layout : ScheduleLayout l g teams)
    (res : ScheduleResult g teams old (readings m)) (image : PhysicalImage g old blocks b K h D label recv width) :
    BoundedRun pub mac install s m (setup.slots+l.cells*15+1) (fun z ↦
      z.mem=l.written (readings m) l.cells ∧ ∀ c : Fin g.cells,
        z.mem (l.dest+2*c.val)=(TeamNative.owner teams.r (g.weight old) (label c D.1).val).val ∧
        z.mem (l.dest+2*c.val+1)=l.bank c.val) := by
  apply (install_run pub mac l s m frame fields fit).mono le_rfl
  intro z hz
  refine ⟨hz,?_⟩
  intro c
  rw [hz]
  have r := l.written_at (readings m) (i:=l.cells) (c:=c.val) (by rw [layout.cells]; exact c.isLt)
  exact ⟨r.1.trans (layout.cell_owner res image c),r.2⟩

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeTeamRowClock
section


/-! # Clock of the owned group-row traversal

A team tests all ordered symbol pairs. Each owned first symbol selects its
role in the unordered row; a team owning both distinct symbols has two roles.
Packets and singleton bits charge their original padded widths to that first
symbol. Its weight in the public assignment therefore bounds the local work.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Number of physical packets in an unordered symbol row. -/
def packetCount (blocks : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks 0) = Sym2.mk u v}

/-- Number of singleton bits in an unordered row, counting all actual orientations. -/
def singleCount (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  Fintype.card {z : SingleSlot n d blocks width // itemRow i (.inr z) = Sym2.mk u v}

/-- Raw packet wires and singleton bits processed in this role. -/
def rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  packetCount blocks i u v*(2^n*width) + singleCount blocks width i u v

private theorem fiber_charge {T : Type*} [Fintype T] (row : T → Sym2 (Fin d))
    (u : Fin d) (width : ℕ) :
    (∑ v : Fin d, Fintype.card {z : T // row z = Sym2.mk u v}*width) =
      ∑ z : T, if u ∈ row z then width else 0 := by
  classical
  have per (v : Fin d) :
      Fintype.card {z : T // row z = Sym2.mk u v}*width =
        ∑ z : T, if row z = Sym2.mk u v then width else 0 := by
    rw [← sum_filter, Fintype.card_subtype]
    simp
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hit : u ∈ row z
  · obtain ⟨t,ht⟩ := Sym2.mem_iff_exists.mp hit
    have he (v : Fin d) : row z = Sym2.mk u v ↔ t = v := ht ▸ (Sym2.mkEmbedding u).injective.eq_iff
    simp [he,hit]
  · have miss (v : Fin d) : row z ≠ Sym2.mk u v := fun h => hit (Sym2.mem_iff_exists.mpr ⟨v,h⟩)
    simp [miss,hit]

/-- Summing over partners counts each physical item once for this endpoint
symbol, even when both endpoints of a singleton have the same symbol. -/
theorem sum_rowRaw (blocks width : ℕ) (i : Fin (n+1)) (u : Fin d) :
    (∑ v, rowRaw blocks width i u v) = groupRaw (blocks*width) i u := by
  simp only [rowRaw,packetCount,singleCount,sum_add_distrib]
  rw [fiber_charge (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks 0))]
  have hs := fiber_charge (fun z : SingleSlot n d blocks width => itemRow i (.inr z)) u 1
  simp only [mul_one] at hs
  rw [hs]
  rw [← item_raw_eq_groupRaw (blocks := blocks) (width := width) i u]
  apply congrArg₂ Nat.add
  all_goals
    apply sum_congr rfl
    intro z _
    simp only [itemRow]
  split_ifs <;> rfl

/-- Total raw volume assigned to the given team. -/
def ownedRaw (owner : Fin d → ℕ) (team S : ℕ) (i : Fin (n+1)) :=
  ∑ u : Fin d, if owner u = team then groupRaw S i u else 0

/-- Actual ordered outer-loop clock with a fixed per-position owner test.
The accepted callback receives the owned endpoint first. -/
def teamClock (owner : Fin d → ℕ) (team overhead : ℕ) (cost : Fin d → Fin d → ℕ) :=
  ∑ u : Fin d, ∑ v : Fin d, (overhead + if owner u = team then cost u v else 0)

/-- Sum a fixed candidate allowance over the actual square traversal. Only the
owned first symbols contribute a term for their raw wires. -/
theorem teamClock_le_rows (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead rowProbe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ rowProbe + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤ d*d*(overhead+rowProbe) + bit*ownedRaw owner team (blocks*width) i := by
  have localBound (u : Fin d) :
      (∑ v, (overhead + if owner u = team then cost u v else 0)) ≤
        d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0) := by
    by_cases owned : owner u = team
    · simp only [owned,ite_true]
      calc
        _ ≤ ∑ v : Fin d, ((overhead+rowProbe) + bit*rowRaw blocks width i u v) :=
          sum_le_sum fun v _ => by have := row u v; omega
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_rowRaw]; simp
    · simp [owned,Nat.mul_add]
  calc
    _ ≤ ∑ u : Fin d, (d*(overhead+rowProbe) + bit*(if owner u = team then groupRaw (blocks*width) i u else 0)) :=
      sum_le_sum fun u _ => localBound u
    _ = _ := by
      rw [sum_add_distrib]
      simp only [ownedRaw,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Finset.mul_sum]
      ring

/-- Aggregate bound for the filtered traversal, with per-row candidate preparation
and variable work charged only to the raw volume of the symbols the team owns. -/
theorem teamClock_le (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^(n+1))^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^4 + bit*ownedRaw owner team (blocks*width) i := by
  let Z := d^(n+1)
  have hd : d ≤ Z := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have hsq : d*d ≤ Z^2 := by simpa only [pow_two] using Nat.mul_le_mul hd hd
  have h4 : d*d ≤ Z^4 := hsq.trans (by
    rw [show Z^4 = (Z^2)^2 by ring]
    exact Nat.le_self_pow (by decide) _)
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have b1 := Nat.mul_le_mul_right overhead h4
  have b2 := Nat.mul_le_mul_right probe (Nat.mul_le_mul_right (Z^2) hsq)
  rw [show Z^2*Z^2 = Z^4 by ring] at b2
  change d*d*(overhead+probe*Z^2) ≤ (overhead+probe)*Z^4
  rw [Nat.mul_add,show d*d*(probe*Z^2) = d*d*Z^2*probe by ring,
    Nat.add_mul,Nat.mul_comm overhead,Nat.mul_comm probe]
  exact Nat.add_le_add b1 b2

/-- Each ordered symbol position fixes one coordinate of each endpoint label.
Its two tails have only `d^(2n)` candidates, so the total candidate volume is exactly `Z²`. -/
theorem teamClock_le_sq (blocks width : ℕ) (i : Fin (n+1)) (owner : Fin d → ℕ)
    (team overhead probe bit : ℕ) (cost : Fin d → Fin d → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(d^n)^2 + bit*rowRaw blocks width i u v) :
    teamClock owner team overhead cost ≤
      (overhead+probe)*(d^(n+1))^2 + bit*ownedRaw owner team (blocks*width) i := by
  apply (teamClock_le_rows blocks width i owner team overhead _ bit cost row).trans
  apply Nat.add_le_add_right
  have hd : d ≤ d^(n+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have eq : d*d*(probe*(d^n)^2) = probe*(d^(n+1))^2 := by rw [pow_succ]; ring
  rw [Nat.mul_add,eq,Nat.add_mul]
  apply Nat.add_le_add_right
  rw [Nat.mul_comm overhead,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hd)

theorem loads_owned (r : ℕ) (ws : ℕ → ℕ) (k : ℕ) (j : Fin (r+1)) :
    TeamNative.loads r ws k j =
      ∑ i ∈ range k, if TeamNative.owner r ws i = j then ws i else 0 := by
  induction k with
  | zero => simp [TeamNative.loads]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases hit : TeamNative.owner r ws k = j
    · subst j
      simp only [TeamNative.owner,TeamNative.loads,Function.update_self,ite_true] at ih ⊢
      rw [ih]
    · have miss : j ≠ firstMinimum (TeamNative.loads r ws k) := Ne.symm hit
      simp [TeamNative.loads,miss,ih,hit]

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
variable {recv : A → Fin l.cells} {w : A → ℕ}

/-- The scaled team word is exactly the sum over its stored owner fiber. -/
theorem stored_team_eq (result : GroupWeights.ScheduleResult l teams orig mem) (team : Fin (teams.r+1)) :
    mem (teams.totals+team.val) =
      ∑ u : Fin l.groups, if mem (teams.owners+u.val) = team.val then mem (l.weights+u.val) else 0 := by
  rw [result.totals, loads_owned, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro u _
  simp only [result.owners u.val u.isLt, result.weights u.val u.isLt, Fin.val_inj]

/-- The scanned raw volume on the actual native owner fiber is bounded by
the stored scaled team weight, which includes one unit for each raw wire. -/
theorem ownedRaw_le_stored (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) :
    ownedRaw (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val (blocks*(h*b)) D.1 ≤ mem (teams.totals+team.val) := by
  rw [stored_team_eq result team]
  apply sum_le_sum
  intro u _
  by_cases hit : mem (teams.owners+u.val) = team.val
  · simp only [hit,ite_true,result.weights u.val u.isLt,image.weight_eq,TeamNative.scaledWeight]
    omega
  · simp only [hit,ite_false,le_refl]

/-- Applying the genuine per-team exterior bound yields a clock controlled
by the fourth power of the label count and by `X₀`. -/
theorem teamClock_le_exterior (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead probe bit : ℕ) (cost : Fin l.groups → Fin l.groups → ℕ)
    (row : ∀ u v, cost u v ≤ probe*(l.groups^(n+1))^2 + bit*rowRaw blocks (h*b) D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u => mem (teams.owners+u.val)) team.val overhead cost ≤
      (overhead+probe)*(l.groups^(n+1))^4 + bit*(1000000*X/256) := by
  have hw := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact (teamClock_le blocks (h*b) D.1 _ team.val overhead probe bit cost row).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ((ownedRaw_le_stored result image team).trans hw)) _)

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeHostScatterProgram
section


/-! # Running the physical host-cable scatter across the whole compressed directory

The outer scan charges a constant per cable and per owned incident bit. The
complete memory image includes both endpoint visits and all skipped cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Visit the two endpoints of each descriptor in its public order. -/
def traversal : Code := .seq (.copy 13 0) (.whileLt 13 5 rowStep)

/-- Load the shared public frame and scatter all owned host inputs. -/
def program : Code := setup.seq traversal

/-- Upper bound charging the bit loop only on the team's owned crossing endpoints. -/
def traversalTicks (l : Layout) (before : ℕ → ℕ) : ℕ :=
  2+l.count*(rowOverhead+1)+l.incident before*(scatterStep.slots+1)

/-- Numerical clock of the native code: 68 setup and terminating ticks,
82 per cable, and 22 per copied incident bit. -/
theorem program_ticks (l : Layout) (before : ℕ → ℕ) :
    setup.slots + traversalTicks l before = 68 + 82*l.count + 22*l.incident before := by
  rw [traversalTicks,setup_slots,show rowOverhead = 81 by decide,show scatterStep.slots = 21 by decide]
  omega

/-- The outer loop visits the actual compressed table, and the visited prefix
retains the input words needed to execute every later row. -/
theorem run_traversal {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (initial : readings m = before) :
    BoundedRun pub macros traversal s m (traversalTicks l before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  let I (i : ℕ) (u : Bank w) (mu : Memory w) := l.Ready (.ofWords u mu) ∧ (u 13).val = i ∧
    readings mu = l.prefix before i ∧ l.Frozen before (readings mu)
  have fields (i : ℕ) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      (u 13).val = i ∧ (u 5).val = l.count := ⟨h.2.1,h.1 5 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w) (h : I i u mu) :
      ∃ es t mt, Runs pub macros rowStep u mu es t mt ∧ I (i+1) t mt ∧ traceCost es ≤ rowTicks l before i := by
    obtain ⟨es,t,mt,run,cost,ready',idx,mem⟩ := run_rowStep pub macros l before fit hi u mu h.1 h.2.1 h.2.2.2
    have both := ((h.2.2.2.copyEnd fit hi false).copyEnd fit hi true)
    change readings mt = _ at mem
    refine ⟨es,t,mt,run,⟨ready',idx,?_,mem ▸ both⟩,cost⟩
    simpa only [Layout.prefix,← h.2.2.1] using mem
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  obtain ⟨es,u,mu,load,loadCost,img⟩ := init
  have initI : I 0 u mu := by
    change l.Ready (.ofWords u mu) ∧ (NatState.ofWords u mu).reg 13 = 0 ∧
      (NatState.ofWords u mu).mem = l.prefix before 0 ∧ l.Frozen before (NatState.ofWords u mu).mem
    rw [img]
    refine ⟨fun r hr => ?_,ready 0 (by decide),initial,?_⟩
    · have ne : r ≠ 13 := by rintro rfl; norm_num at hr
      change Function.update _ 13 _ r = _
      rw [Function.update_of_ne ne]
      exact ready r hr
    · change l.Frozen before (readings m)
      rw [initial]
      exact fun _ _ => rfl
  obtain ⟨fs,t,mt,loop,done,cost⟩ := Transmission.loop_runs 13 5 rowStep l.count (rowTicks l before)
    I fields step 0 (Nat.zero_le _) u mu initI
  have sum : (∑ j ∈ Finset.Ico 0 l.count, (rowTicks l before j + 1)) =
      l.count*(rowOverhead+1) + l.incident before*(scatterStep.slots+1) := by
    rw [Nat.Ico_zero_eq_range]
    simp_rw [rowTicks,show ∀ x, rowOverhead+x+1 = (rowOverhead+1)+x by omega]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,
      Layout.incident,Nat.cast_id,Nat.mul_add]
  rw [sum] at cost
  refine ⟨es++fs,t,mt,.seq load loop,?_,done.1,done.2.1,done.2.2.1⟩
  change traceCost es ≤ 1 at loadCost
  rw [Transmission.cost_append]
  dsimp only [traversalTicks]
  omega

/-- The fixed native program starts on the real physical frame and produces
the complete host-cable image, with time linear in descriptor and owned bit counts. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w) :
    BoundedRun pub macros program s m (setup.slots+traversalTicks l (readings m)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix (readings m) l.count) := by
  apply (run_setup pub macros l s m hf frame frameFit headerFit).seq
  intro u mu hu
  exact run_traversal pub macros l (readings m) fit u mu hu.1 hu.2

/-- Every completed native run on the physical frame has the stated clock and
output image. This uses uniqueness of the trace of the deterministic program. -/
theorem program_all_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : readings pub 0 = l.frame) (frame : l.Frame (readings m))
    (frameFit : l.frame+94 < 2^w) (headerFit : readings m (l.frame+63)+8 < 2^w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w} (run : Runs pub macros program s m es t mt) :
    traceCost es ≤ setup.slots+traversalTicks l (readings m) ∧ l.Ready (.ofWords t mt) ∧
      (t 13).val = l.count ∧ readings mt = l.prefix (readings m) l.count := by
  obtain ⟨fs,u,mu,ok,cost,done⟩ := run_program pub macros l s m fit hf frame frameFit headerFit
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) ok
  exact ⟨cost,done⟩

/-- Starting from just the public frame, the actual word arrays determine the
layout, final image, and numerical clock of the scatter. -/
theorem run_fromFrame {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+22*l.incident before) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l fit frameFit headerFit
  rw [← program_ticks]
  exact run_program pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit

/-- Each successful native traversal reads back every owned cable bit at its
actual bank destination and leaves the exterior complement untouched. -/
theorem program_readback {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros program s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w → l.SeparateDestinations before →
    traceCost es ≤ 68+82*l.count+22*l.incident before ∧
      (∀ i < l.count, ∀ side, l.Owned before i side → ∀ j < l.width before i,
        readings mt (l.dest before i side+j) = before (l.source before i side j)) ∧
      ∀ a, (∀ i < l.count, ∀ side, l.Owned before i side →
        a < l.dest before i side ∨ l.dest before i side+l.width before i ≤ a) → readings mt a = before a := by
  intro before base l fit frameFit headerFit apart
  obtain ⟨cost,_,_,mem⟩ := program_all_runs pub macros l s m fit rfl (Layout.fromFrame_frame ..) frameFit headerFit run
  rw [mem]
  exact ⟨(program_ticks l before) ▸ cost,l.prefix_readback before apart⟩


end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0299x1
section


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalNumberedPlacement
section
/-! # Numbered native rows at the public placement selected by an assigned path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical BigOperators

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type} {bits : P → ℕ} {N : Network D P bits}
    [Fintype Team] [Fintype Param]
    (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (v : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)

/-- A row indexed by the current owner, on the native columns for the
actual finite scalar and parameter arrays of this placement. -/
noncomputable def nativeRow :=
  physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
    packet.label (team ∘ packet.team v.val.2.2.2.1) v.val

/-- Finite table indexing changes only the names of the original slots and
the scalar coordinates. -/
theorem numbered_pathTally :
    pathTally packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos) (t.words.number team param scalar)
      packet.label (team ∘ packet.team v.val.2.2.2.1) v.val =
    ((packet.tally t x pos v).renumber team param).numberScalars scalar :=
  pathTally_number packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar

/-- Sum all actual native owner rows into the batch-indexed formal tally. -/
theorem nativeRow_sum (j : Fin (H+U)) :
    (∑ i, packet.nativeRow t x pos v team param scalar i j) =
    ∑ i, DiagonalTallyRAM.tallyRow (((packet.tally t x pos v).renumber team param).numberScalars scalar) i j :=
  sum_numbered_physicalRow packet.slot t.tags x (fun _ => pos) t.words packet.label (packet.team v.val.2.2.2.1)
    v.val team param scalar j

end Diagonal.CellEntries.PacketPlacement

namespace Diagonal.CellEntries.Assigned

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical ParseTable
open scoped Classical BigOperators

variable {D n d b h K s B T k size U : ℕ}
    {Team Gadget History Hidden Pin : Type} [Fintype Team]
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget B (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Fin T) (scalar : Gadget ≃ Fin U)
    (i : Pin) (v : Path N packet tags pin pos i)

/-- Current-owner subtotals on the realized public history and hidden assignment. -/
noncomputable def nativeRow :=
  (packet v.1).nativeRow (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

/-- The path tally using the complete original slot numbering and numbered scalar directory. -/
noncomputable def nativePathTally :=
  let t := tags v.1 v.2.1
  let pl := packet v.1
  let params := numberedLabelEquiv ord k size
  pathTally pl.slot (numberTables params scalar t.tags) (pin i v.1) (fun _ => scalar ∘ pos)
    (t.words.number teams params scalar) pl.label (teams ∘ pl.team v.2.2.val.2.2.2.1) v.2.2.val

theorem nativeTally_eq :
    nativePathTally N packet tags pin pos ord teams scalar i v =
    (numbered N packet tags pin pos ord teams i v).numberScalars scalar :=
  (packet v.1).numbered_pathTally (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar

theorem nativeRow_sum (j : Fin (Branch.pairedTableParameters (k+1) size+U)) :
    (∑ a, nativeRow N packet tags pin pos ord teams scalar i v a j) =
    ∑ a, DiagonalTallyRAM.tallyRow ((numbered N packet tags pin pos ord teams i v).numberScalars scalar) a j :=
  (packet v.1).nativeRow_sum (tags v.1 v.2.1) (pin i v.1) pos v.2.2 teams (numberedLabelEquiv ord k size) scalar j

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterIncidence
section
/-! # The native host bit clock is controlled by the physical team's raw group load

Every real copied endpoint belongs to its team's coordinate group. The two
endpoints of a cable can belong to the same group, which accounts for the
factor two when passing from endpoint incidences to the manuscript's raw load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical Finset

def twoEnds {n d : ℕ} (i : Fin (n+1)) (u : Fin d) (p : Label (n+1) d × Label (n+1) d) : ℕ :=
  (if p.1 i = u then 1 else 0) + (if p.2 i = u then 1 else 0)

private theorem sum_by_bin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (bin : α → β) (w : α → ℕ) (cost : β → ℕ) :
    (∑ a, w a*cost (bin a)) = ∑ p, (∑ a, if bin a = p then w a else 0)*cost p := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

theorem ends_le_raw {n d r : ℕ} (i : Fin (n+1)) (u : Fin d)
    (bin : Fin r → Label (n+1) d × Label (n+1) d) (w : Fin r → ℕ) (S : ℕ)
    (cap : ∀ p, Physical.load bin w p ≤ S) :
    (∑ e, w e*twoEnds i u (bin e)) ≤ 2*groupRaw S i u := by
  rw [sum_by_bin,Fintype.sum_prod_type]
  simp only [groupRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  have h : (∑ e, if bin e = (s,t) then w e else 0) ≤ S := cap (s,t)
  by_cases hs : s i = u <;> by_cases ht : t i = u <;>
    simp [twoEnds,hs,ht] <;> omega

/-- Width of a row that actually crosses cells; padding and already absorbed rows
can be retained in the public numbering without consuming any group capacity. -/
def Layout.liveWidth (l : Layout) (before : ℕ → ℕ) (j : Fin l.count) :=
  if l.cell before j false = l.cell before j true then 0 else l.width before j

/-- Compute the native endpoint count from the physical group owners and padded capacity.
The owner agreement is required only on live crossing cables with positive width. -/
theorem Layout.incident_le_raw {n d S : ℕ} (l : Layout) (before : ℕ → ℕ) (i : Fin (n+1))
    (pair : Fin l.count → Label (n+1) d × Label (n+1) d) (owner : Fin d → ℕ)
    (cap : ∀ p, Physical.load pair (l.liveWidth before) p ≤ S)
    (owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
      l.owner before j false = owner ((pair j).1 i) ∧ l.owner before j true = owner ((pair j).2 i)) :
    l.incident before ≤ 2 * ∑ u : Fin d, if owner u = l.team then groupRaw S i u else 0 := by
  have bit (j : Fin l.count) (s : Bool) :
      l.bits before j s = if owner ((if s then (pair j).2 else (pair j).1) i) = l.team then
          l.liveWidth before j else 0 := by
    by_cases zero : l.width before j = 0
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero]
    by_cases same : l.cell before j false = l.cell before j true
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,same]
    · obtain ⟨hs,ht⟩ := owners j zero same
      cases s <;> simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero,same,hs,ht]
  have per (j : Fin l.count) :
      l.bits before j false+l.bits before j true =
        ∑ u : Fin d, if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := by
    simp_rw [twoEnds,mul_add,ite_add_zero]
    rw [Finset.sum_add_distrib,bit j false,bit j true]
    have once (x : Fin d) : (∑ u : Fin d, if owner u = l.team then
        if x = u then l.liveWidth before j else 0 else 0) = if owner x = l.team then l.liveWidth before j else 0 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro u _ h
        simp [Ne.symm h]
      · simp
    simp [mul_ite,once]
  rw [Layout.incident,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin l.count, ∑ u : Fin d,
        if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := Finset.sum_congr rfl fun j _ => per j
    _ = ∑ u : Fin d, if owner u = l.team then (∑ j, l.liveWidth before j*twoEnds i u (pair j)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp_all
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs
      · exact ends_le_raw i u pair _ S cap
      · simp

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeHostScatterTeamClock
section


/-! # Charging the native host scatter to the physical team budget of Section 8.2

A cable can charge both ends to one team. The public owner table assigns those
ends to coordinate symbols, and the native group schedule charges one millionth
of each padded raw wire to the corresponding symbol. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The physical directed bins and stored owner words associated with the host cable rows. -/
structure Layout.ScheduledCables (l : Layout) (before : ℕ → ℕ) {n d : ℕ}
    (capacity : ℕ) (axis : Fin (n+1)) (owner : Fin d → ℕ) where
  /-- Directed endpoint labels of the cables in their actual row order. -/
  pair : Fin l.count → Label (n+1) d × Label (n+1) d
  /-- The total live cable width of a bin fits its padded block interval. -/
  binFit : ∀ p, Physical.load pair (l.liveWidth before) p ≤ capacity
  /-- For every positive-width crossing cable the physical cell owners agree with the schedule. -/
  owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
    l.owner before j false = owner ((pair j).1 axis) ∧ l.owner before j true = owner ((pair j).2 axis)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Actual owned endpoint incidence is at most twice the exterior limit in integer
millionths, using the stored load of the team executing this frame. -/
theorem Layout.incident_le_teamLimit (l : Layout) (before : ℕ → ℕ)
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (teamEq : l.team = team.val)
    (rows : l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)))
    (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    l.incident before ≤ 2*(1000000*X/256) := by
  have raw := l.incident_le_raw before D.1 rows.pair
    (fun u : Fin g.groups => assigned (teams.owners+u.val)) rows.binFit rows.owners
  rw [teamEq] at raw
  have stored := TeamRowClock.ownedRaw_le_stored schedule image team
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 cap
  exact raw.trans (Nat.mul_le_mul_left 2 (stored.trans limit))

/-- A successful native budget guard supplies the exact rational cap on its stored
team-total word. This also covers equality at the rounded integer threshold. -/
theorem teamCap_of_budget_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (budget : TeamBudget.Layout) (s : Bank w) (m : Memory w)
    (fields : budget.Fields (readings pub 0) (readings m)) (fit : budget.Fits (readings pub 0) w)
    {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (run : Runs pub macros TeamBudget.check s m es t mt) (team : Fin budget.teams) :
    TeamNative.unscale (readings m (budget.totals+team.val)) ≤ (budget.X₀ : ℚ)/256 := by
  have passed := ((TeamBudget.check_test pub macros budget s m fields fit).sound run).1
  exact (budget.le_teamLimit _).1 (passed.1 team.val team.isLt)

/-- The complete decoded-frame scatter executes within the physical exterior clock,
including the setup and the two endpoint tests for every public cable row. -/
theorem run_fromFrame_teamClock {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ)
    (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    l.team = team.val → l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => assigned (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program s m (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l teamEq rows fit frameFit headerFit
  have bound := l.incident_le_teamLimit before schedule image team teamEq rows X cap
  apply (run_fromFrame pub macros s m fit frameFit headerFit).mono _ (fun _ hz => hz)
  change 68+82*l.count+22*l.incident before ≤ 68+82*l.count+44*(1000000*X/256)
  omega

/-- A team that returns from the actual budget guard can start the scatter in the
guard's resulting register bank and memory, with no separate assumption on its load. -/
theorem run_after_budget_check {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (schedule : GroupWeights.ScheduleResult g teams orig (readings m))
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X : ℕ) {es : List (TeamRAM.Event w)} {t : Bank w} {mt : Memory w}
    (guard : Runs pub macros TeamBudget.check s m es t mt) :
    let before := readings m
    let base := readings pub 0
    let l := Layout.fromFrame base before
    let budget := TeamBudget.Layout.mk (teams.r+1) X teams.totals
    budget.Fields base before → budget.Fits base w → l.team = team.val →
    l.ScheduledCables before (blocks*(h*b)) D.1 (fun u : Fin g.groups => before (teams.owners+u.val)) →
    l.Fits w before → base+94 < 2^w → before (base+63)+8 < 2^w →
    BoundedRun pub macros program t mt (68+82*l.count+44*(1000000*X/256)) (fun z =>
      l.Ready z ∧ z.reg 13 = l.count ∧ z.mem = l.prefix before l.count) := by
  intro before base l budget fields budgetFit teamEq rows fit frameFit headerFit
  have cap := teamCap_of_budget_run pub macros budget s m fields budgetFit guard team
  have preserved : readings mt = readings m :=
    ((TeamBudget.check_test pub macros budget s m fields budgetFit).sound guard).2
  have eq : mt = m := funext fun a => Fin.ext (congrFun preserved a)
  subst mt
  exact run_fromFrame_teamClock pub macros t m schedule image team X cap teamEq rows fit frameFit headerFit

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0308x0a
section


-- SOURCE OAI.Computability.BorderVNP.CellRecordEmitPhysicalCost
section
/-! # Public-record construction on the physical private clock

The complete directory can grow quadratically in the cell's load. A single
profile record is polylogarithmic for the fixed paid crossing dictionary.
Only that smaller word reaches the profile serializer. Consequently the
exponent in the load is twenty, independent of the profile leaf's clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- An arbitrary binary width scale can be used for the bounded metadata fields;
the exponent in the physical cell size is the fixed value twenty. -/
theorem getRecordGuards_meter_physical (B j : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (M E L : ℕ),
    1 ≤ L → (Typed.directory D).length ≤ B*(M+E+1)^2*L^j → RowInputs D (B*L^j) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  obtain ⟨C,hC⟩ := getRecordGuards_cost
  let d := smallGuard.bound.natDegree
  let a := smallGuard.bound.eval 1*(B+1)^d
  let c := 2*B+a+4
  let e := j*(d+1)
  refine ⟨2*C*c^10+2*B+1,e*10,?_⟩
  intro D M E L hL hd hr
  let N := M+E+1
  let Z := N^2*L^e
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hp : 1 ≤ Z := Nat.mul_pos (Nat.one_le_pow _ _ hN) (Nat.one_le_pow _ _ hL)
  have hj : j ≤ e := Nat.le_mul_of_pos_right _ (by omega)
  have hjd : j*d ≤ e := by dsimp [e]; rw [Nat.mul_succ]; omega
  have hpow (k : ℕ) (hk : k ≤ e) : L^k ≤ Z := (Nat.pow_le_pow_right (by omega) hk).trans
    (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN))
  have hplus : B*L^j+1 ≤ (B+1)*L^j := by
    rw [Nat.succ_mul]
    have := Nat.one_le_pow j L hL
    omega
  have heval : smallGuard.bound.eval (B*L^j) ≤ a*Z := by
    apply (Procedure.clock_eval_pow ..).trans
    calc _ ≤ smallGuard.bound.eval 1*((B+1)*L^j)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hplus _)
         _ = a*L^(j*d) := by rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ (hpow _ hjd)
  have hdata : (Typed.directory D).length ≤ B*Z :=
    hd.trans (by dsimp [Z,N]; rw [Nat.mul_assoc]; gcongr)
  have hscale : recordScale D (B*L^j) ≤ c*Z := by
    have h₁ := Nat.mul_le_mul_left B (hpow _ hj)
    dsimp [recordScale,c]
    nlinarith only [hdata,heval,h₁,hp]
  have hZ : Z^10 = N^20*L^(e*10) := by
    rw [show Z = N^2*L^e from rfl,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  have h₁ := (hC D (B*L^j) hr).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hscale 10))
  rw [Nat.mul_pow,hZ,← Nat.mul_assoc] at h₁
  have hdom : Z ≤ N^20*L^(e*10) := by
    rw [← hZ]
    exact Nat.le_self_pow (by decide) _
  have hdata' := hdata.trans (Nat.mul_le_mul_left B hdom)
  have h1 : 1 ≤ N^20*L^(e*10) := hp.trans hdom
  have ho := getRecordGuards.output_length_le_cost D
  unfold Procedure.meter
  change _ ≤ (2*C*c^10+2*B+1)*N^20*L^(e*10)
  rw [Nat.mul_assoc (2*C*c^10+2*B+1),Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_assoc 2 C (c^10),Nat.mul_assoc 2 (C*c^10),Nat.mul_assoc 2 B]
  dsimp only [id_eq] at ho ⊢
  omega

/-- The stored one-copy mass, numerical field bounds, and fixed field count of each
physical record suffice for the clock of the native serializer. -/
theorem getRecordGuards_meter_of_fields (A B j R : ℕ) : ∃ K k : ℕ, ∀ (D : Directory) (p M E U n : ℕ),
    D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U ≤ B*(n+2)^j →
    (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
    getRecordGuards.meter D ≤ K*(M+E+1)^20*(n.size+1)^k := by
  let c₁ := 300*(8*A+4)*(B.size+j+1)
  let c₂ := (64*R+3)*(B.size+j+1)
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c 1
  refine ⟨K,k,fun D p M E U n hs hstore hr hu hrows => h D M E (n.size+1) (by omega) ?_ ?_⟩
  · rw [pow_one]
    have ht := typed_directory_length_static D p hs hstore hr hu
    change (Typed.directory D).length ≤ c₁*(M+1)^2*(n.size+1) at ht
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..)
      (Nat.pow_le_pow_left (by omega) 2)))
  · rw [pow_one]
    intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    have hw := CellMacro.Generator.size_of_polynomial_field hu
    have hw' : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_succ B.size]
      omega
    calc
      _ ≤ (64*R+3)*((B.size+j+1)*(n.size+1)) := Nat.mul_le_mul_left _ hw'
      _ = c₂*(n.size+1) := (Nat.mul_assoc ..).symm
      _ ≤ c*(n.size+1) := Nat.mul_le_mul_right _ (le_max_right ..)

/-- The public pass also works with a binary width bound directly, allowing
record addresses to depend on both the base input and the stretching factor. -/
theorem getRecordGuards_meter_of_width (A B j R : ℕ) :
    ∃ K k : ℕ, 0 < K ∧ 0 < k ∧ ∀ (D : Directory) (p M E U L : ℕ),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      1 ≤ L → U.size+1 ≤ B*L^j → (∀ r ∈ D.records, (Packet.record r).length ≤ R) →
      getRecordGuards.meter D ≤ K*(M+E+1)^20*L^k := by
  let c₁ := 300*(8*A+4)*B
  let c₂ := (64*R+3)*B
  let c := max c₁ c₂
  obtain ⟨K,k,h⟩ := getRecordGuards_meter_physical c j
  refine ⟨K+1,k+1,by omega,by omega,?_⟩
  intro D p M E U L hs hm hr hL hw hrows
  apply (h D M E L hL ?_ ?_).trans
  · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.pow_le_pow_right hL (by omega))
  · apply (typed_directory_length D p hr).trans
    have hW := words_length_from_static D p hs hm
    calc _ ≤ 300*((8*A+4)*(M+1)^2)*(B*L^j) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) hw
         _ = c₁*(M+1)^2*L^j := by dsimp [c₁]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..) (Nat.pow_le_pow_left (by omega) _))
  · intro r hx
    apply (rowInputs_of_fields D p hr hrows r hx).trans
    calc _ ≤ (64*R+3)*(B*L^j) := Nat.mul_le_mul_left _ hw
         _ = c₂*L^j := (Nat.mul_assoc ..).symm
         _ ≤ c*L^j := Nat.mul_le_mul_right _ (le_max_right ..)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportObservationFacts
section
/-! # Range and size of a genuine observed scalar count word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every stored named scalar is one of the declared report coordinates. -/
def Factor.IDRange (n : ℕ) : Factor → Prop
  | .gadget _ ids => ∀ i ∈ ids, i<n
  | _ => True

theorem Factor.IDBound.range {f : Factor} {n : ℕ} (h : f.IDBound (n-1)) (positive : 0<n) : f.IDRange n := by
  cases f with
  | gadget => intro i hi; exact (h i hi).trans_lt (by omega)
  | _ => trivial

private theorem factor_seen {f : Factor} {n : ℕ} (hf : f.IDRange n) (bank : ℕ → Bool)
    (off copy : ℕ) {o : Bool × Option ℕ} (run : f.observe bank off copy = some o) :
    ∀ i, o.2=some i → i<n := by
  cases f with
  | gadget ws ids =>
    cases ha : ids[word bank (ws.map (off+·))]? with
    | none => simp [Factor.observe,ha] at run
    | some k =>
      have eq := Option.some.inj (show some (false,some k)=some o by simpa only [Factor.observe,ha,Option.map_some] using run)
      subst o
      intro i hki
      have e : k=i := Option.some.inj hki
      exact e ▸ hf k (List.mem_of_getElem? ha)
  | sign ws rs =>
    cases ha : rs[word bank (ws.map (off+·))]? <;> simp only [Factor.observe,ha,Option.map_none,Option.map_some] at run
    all_goals cases run
    simp
  | truth | unary =>
    simp only [Factor.observe] at run
    split at run <;> cases run
    simp

private theorem list_seen {n : ℕ} (os : List Occurrence) (h : ∀ o ∈ os, o.factor.IDRange n) (bank : ℕ → Bool)
    {out : List (Bool × Option ℕ)}
    (seen : os.mapM (fun o => o.factor.observe bank o.offset o.copy) = some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ out.length=os.length := by
  induction os generalizing out with
  | nil => simp at seen; subst out; simp
  | cons o os ih =>
    cases first : o.factor.observe bank o.offset o.copy with
    | none => simp [List.mapM_cons,first] at seen
    | some a =>
      cases tail : os.mapM (fun o => o.factor.observe bank o.offset o.copy) with
      | none => simp [List.mapM_cons,first,tail] at seen
      | some rest =>
        simp [List.mapM_cons,first,tail] at seen
        subst out
        obtain ⟨ids,length⟩ := ih (fun x hx => h x (.tail _ hx)) tail
        refine ⟨?_,by simp [length]⟩
        intro i hi
        rcases a with ⟨b,tag⟩
        cases tag with
        | none => exact ids i hi
        | some j =>
          rcases List.mem_cons.mp hi with eq|hi
          · exact eq ▸ factor_seen (h o List.mem_cons_self) bank o.offset o.copy first j rfl
          · exact ids i hi

/-- The observed IDs are in the true table directory and each multiplicity
is at most the actual number of factor visits. -/
theorem Directory.observed_range_counts {D : Directory} {n : ℕ}
    (stored : ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.IDRange n) (bank : ℕ → Bool) {out : List (Bool × Option ℕ)}
    (seen : D.guardedObservations bank=some out) :
    (∀ i ∈ out.filterMap Prod.snd, i<n) ∧ ∀ i, (out.filterMap Prod.snd).count i ≤ D.visitCount := by
  have oc (o : Occurrence) (ho : o ∈ D.occurrences) : o.factor.IDRange n := by
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ho
    cases r with
    | box id base copies stride =>
      change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
        (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
      obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hr
      obtain ⟨f,hf,e⟩ := List.mem_map.mp hm
      subst o
      by_cases hi : id < D.boxes.length
      · rw [List.getD_eq_getElem _ _ hi] at hf
        exact stored _ (List.getElem_mem hi) f hf
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at hf
        cases hf
    | _ => cases hr
  obtain ⟨hr,hl⟩ := list_seen D.occurrences oc bank (Directory.guarded_some.mp seen).2
  refine ⟨hr,fun i => (List.count_le_length ..).trans ?_⟩
  have bound := List.length_filterMap_le Prod.snd out
  rw [hl] at bound
  exact bound.trans_eq D.visitCount_eq.symm

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellTeamIncomingCharge
section
/-! # Charging true cell inputs to the checked group schedule

The exterior bank of an owned cell consists of its original attached port
words and the incident ends of surviving crossing cables. Port deliveries and
one-copy opaque site descriptions charge the actual received intervals. Both
ends of a real cable may belong to the same processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open scoped Classical

/-- Sum a quantity only over members assigned to the running team. -/
def assignedSum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (size : I → ℕ) :=
  ∑ i, if owner i = team then size i else 0

/-- Grouping a family of delivered or attached items by its actual receiving cell
preserves the selected total with its complete multiplicities. -/
theorem assignedSum_fibers {I C : Type*} [Fintype I] [Fintype C] (cell : I → C)
    (owner : C → ℕ) (team : ℕ) (size : I → ℕ) :
    assignedSum owner team (fun c => ∑ i : {i // cell i=c}, size i.val) =
      assignedSum (owner ∘ cell) team size := by
  classical
  rw [assignedSum,assignedSum,← Fintype.sum_fiberwise cell (fun i => if (owner ∘ cell) i=team then size i else 0)]
  apply Finset.sum_congr rfl
  intro c _
  have eq (i : {i // cell i=c}) : cell i.val=c := i.property
  by_cases own : owner c=team <;> simp [Function.comp_apply,eq,own]

/-- Charge a subset of the genuinely delivered fields at their true receiver.
Injectivity prevents a paid private site string from being reused as multiple
independently transported boxes. -/
theorem assignedSum_subitems {I A C : Type*} [Fintype I] [Fintype A] (select : I ↪ A)
    (cell : I → C) (recv : A → C) (owner : C → ℕ) (team : ℕ) (size : I → ℕ) (incoming : A → ℕ)
    (route : ∀ i, recv (select i)=cell i) (span : ∀ i, size i ≤ incoming (select i)) :
    assignedSum (owner ∘ cell) team size ≤ assignedSum (owner ∘ recv) team incoming := by
  classical
  let load (a : A) := if owner (recv a)=team then incoming a else 0
  calc
    _ ≤ ∑ i : I, load (select i) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [Function.comp_apply,load]
      rw [route]
      split <;> first | exact span i | rfl
    _ = ∑ a ∈ Finset.univ.map select, load a := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Incoming width counts the actual words in the stored group weight at its
full scale. Thus the true checked native team total bounds every received bit. -/
theorem assignedIncoming_le_stored (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) := by
  classical
  intro owner
  let group (a : A) := label (recv a) D.1
  have byGroup : assignedSum (fun a => owner (group a)) team.val incoming =
      assignedSum owner team.val (incomingWidth label recv incoming D.1) := by
    change assignedSum (owner ∘ group) team.val incoming = _
    rw [← assignedSum_fibers group owner team.val incoming]
    apply Finset.sum_congr rfl
    intro s _
    by_cases yes : owner s = team.val
    · simp only [yes,ite_true,incomingWidth]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun _ => by simp [group]) _).symm
    · simp [yes]
  rw [byGroup,assignedSum,Finset.mul_sum,stored_team_eq result team]
  apply Finset.sum_le_sum
  intro s _
  by_cases owns : owner s = team.val
  · simp only [← show mem (teams.owners+s.val) = owner s from rfl] at owns
    simp only [show owner s = mem (teams.owners+s.val) from rfl,owns,ite_true,result.weights _ s.isLt,
      image.weight_eq s,TeamNative.scaledWeight,Nat.mul_add]
    omega
  · change 1000000*(if owner s=team.val then _ else _) ≤ (if owner s=team.val then _ else _)
    simp [owns]

/-- Exact physical delivery words and raw padded incidence charged to one successful
native capacity check, in the unscaled bit units used by the cell preparer. -/
theorem assigned_input_bounds (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1))
    (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ X ∧
      ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 := by
  intro owner
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 pass
  change mem (teams.totals+team.val) ≤ 1000000*X/256 at limit
  have h := assignedIncoming_le_stored result image team
  have d := Nat.div_le_self (1000000*X) 256
  change 1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) at h
  exact ⟨by omega,(ownedRaw_le_stored result image team).trans limit⟩

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P072
section


-- ORIGINAL MODULE OAI.Fused.B0299x6
section


-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeEventually
section
/-! # Eventual acceptance of the physical team-weight guard

Fix the packet format over the field before taking the processor length large.
The same threshold works for every team multiplicity, passing selector
declaration, balanced labeling, and admissible delivery inventory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical TeamScales Filter

universe u v

/-- At the paper's rounded dimensions, a verified group schedule satisfies both
native capacity tests on its actual output memory. -/
theorem PacketFormat.eventually_budget_passes {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups)
      (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks p.b p.K p.h D label recv w →
      passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := by
    rw [groups]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have cap := result.team_le_exterior image p.s select pass (exterior ξ r k) p.expansion
    (by dsimp [PacketFormat.expansion]; omega) hd η hη.le fixed p.expansion_le p.width p.selector balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data)
  exact result.passes_of_physical image (exterior ξ r k) cap

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightClock
section
/-! # The sparse public clock for the actual group scheduler -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Filter

/-- Tick allowance of the histogram, first-minimum assignment and capacity check. -/
def checkedTicks (l : Layout) (teams : TeamNative.Layout) :=
  ticks l + TeamNative.assignmentTicks teams +
    (TeamBudget.setup.slots+(teams.r+1)*(TeamBudget.row.slots+1)+1)

/-- Exact native instruction accounting for the three consecutive stages. -/
theorem checkedTicks_eq (l : Layout) (teams : TeamNative.Layout) (hg : teams.groups = l.groups) :
    checkedTicks l teams = 124+13*l.groups+21*(l.groups*l.groups)+13*l.cells+
      13*(teams.r+1)+12*(l.groups*(teams.r+1)) := by
  change 66+(l.groups*4+2+(l.groups*l.groups*21+2+(l.cells*13+2)))+
    (22+(4*(teams.r+1)+2+(teams.groups*(12*(teams.r+1)+9)+2)))+
    (25+(teams.r+1)*9+1) = _
  rw [hg]
  ring

/-- The native group scheduler fits the public descriptor envelope from Section 8.1. -/
theorem checkedTicks_le_envelope (l : Layout) (teams : TeamNative.Layout) (Z : ℕ)
    (hg : teams.groups = l.groups) (hr : teams.r+1 ≤ l.groups) (hd : l.groups ≤ Z) :
    checkedTicks l teams ≤ MeanChoice.scanEnvelope 256 l.cells 0 Z := by
  let A := (l.cells+1)*(Z+1)^6
  have pos : 0 < (Z+1)^6 := pow_pos (Nat.zero_lt_succ _) _
  have one : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) pos.ne')
  have cells : l.cells ≤ A := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ pos)
  have power : (Z+1)^2 ≤ (Z+1)^6 := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have room : (Z+1)^2 ≤ A := power.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  rw [pow_two] at room
  have dz : l.groups*l.groups ≤ A := (Nat.mul_self_le_mul_self (hd.trans (Nat.le_succ _))).trans room
  have dr : l.groups*(teams.r+1) ≤ A := (Nat.mul_le_mul_left _ hr).trans dz
  have gd : l.groups ≤ A := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ teams.r)).trans dr
  have rd : teams.r+1 ≤ A := hr.trans gd
  rw [checkedTicks_eq _ _ hg,MeanChoice.scanEnvelope]
  change _ ≤ 256*(l.cells+1)*(0+1)*(Z+1)^6
  rw [Nat.mul_one,Nat.mul_assoc]
  change _ ≤ 256*A
  omega

/-- The threshold is chosen before team size, cell count and the actual RAM layout.
Together with the grouping-room bounds this puts the full checked schedule
strictly below the public term `r n^0.95` of (8.3). -/
theorem eventually_checkedTicks {α : ℝ} (hα : 0 < α) (a B : ℕ) (small : α*a < 1/10^6) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout),
      1 ≤ r → teams.groups = l.groups → teams.r+1 ≤ l.groups → l.groups ≤ labelCount α a n →
      (l.cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (checkedTicks l teams : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  filter_upwards [MeanChoice.eventually_scanEnvelope hα a small 256 B] with n hn
  intro r l teams hr hg hR hd hc
  have bound := checkedTicks_le_envelope l teams (labelCount α a n) hg hR hd
  exact (Nat.cast_le (α := ℝ).2 bound).trans_lt (hn r l.cells 0 hr hc (by
    simpa using Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ)))

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0301x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionLastWriteLayout
section
/-! # Last writers from disjoint allocated destination intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM


variable {w : ℕ}

private theorem writes_iff_mem (mode : Role) (s : Bank w) (a : ℕ) :
    mode.writes s a ↔ ∃ d ∈ mode.destinations, a = (s d + s 16).val := by
  cases mode <;> simp [Role.writes,Role.destinations,or_and_right,exists_or]

/-- For a fitted slot, the actual write set is the list of selected destination bases
translated by the ordinary natural offset. -/
theorem Role.writes_bitBank_iff (mode : Role) (r : Range w) (team : Word w) {k a : ℕ}
    (hk : k < r.width.val)
    (fit : ∀ d ∈ mode.destinations, (r.bank team d).val + r.width.val ≤ 2^w) :
    mode.writes (r.bitBank team k) a ↔ ∃ d ∈ mode.destinations, a = (r.bank team d).val + k := by
  rw [writes_iff_mem]
  have addr (d : Reg) (hd : d ∈ mode.destinations) :
      (r.bitBank team k d + r.bitBank team k 16).val = (r.bank team d).val + k := by
    have room := fit d hd
    simp only [Range.bitBank,Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
      Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (hk.trans r.width.isLt),Nat.mod_eq_of_lt (by omega :
        (r.bank team d).val + k < 2^w)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,h.trans (addr d hd).symm⟩⟩

/-- An allocated read-only cell is absent from every selected in-range bit handler's
physical write set. -/
theorem Range.protectsCell.not_writes {r : Range w} {team : Word w} {a k : ℕ}
    (protect : r.protectsCell team a) {mode : Role} (sel : r.selected team = some (some mode))
    (hk : k < r.width.val) : ¬mode.writes (r.bitBank team k) a := by
  rw [mode.writes_bitBank_iff r team hk (fun d hd => (protect mode sel d hd).1)]
  rintro ⟨d,hd,h⟩
  have := (protect mode sel d hd).2
  omega

/-- Natural interval layout certifies the last writer of a consumer slot. A co-located
wire may use exactly the same base for its two destinations. Every other destination in
the row must be disjoint from the nominated span, and subsequent rows must protect the slot. -/
theorem LastWrite.of_intervals {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (row_lt : i < count) (slot_lt : j < (rows i).width.val)
    (sel : (rows i).selected team = some (some mode)) (d : Reg) (hd : d ∈ mode.destinations)
    (address : a = ((rows i).bank team d).val + j)
    (fit : ∀ e ∈ mode.destinations, ((rows i).bank team e).val + (rows i).width.val ≤ 2^w)
    (apart : ∀ e ∈ mode.destinations,
      ((rows i).bank team e).val = ((rows i).bank team d).val ∨
      ((rows i).bank team e).val + (rows i).width.val ≤ ((rows i).bank team d).val ∨
      ((rows i).bank team d).val + (rows i).width.val ≤ ((rows i).bank team e).val)
    (later : ∀ n, i < n → n < count → (rows n).protectsCell team a) :
    LastWrite rows team count i mode j a := by
  refine ⟨row_lt,slot_lt,sel,(mode.writes_bitBank_iff (rows i) team slot_lt fit).mpr ⟨d,hd,address⟩,?_,?_⟩
  · intro k hjk hk
    rw [mode.writes_bitBank_iff (rows i) team hk fit]
    rintro ⟨e,he,ha⟩
    have := apart e he
    omega
  · intro n hin hn next hnext k hk
    exact (later n hin hn).not_writes hnext hk

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataLastWrite
section
/-! # Last writers of the actual placed data inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- On the receiver, a data row selects either a local copy or a physical read
from team A. A data row never writes its nominal A destination. -/
theorem Range.receivingData (r : Range w) (hw : 0 < w) (tag : r.kind = 1) :
    r.selected r.teamB = some (some (if r.teamA = r.teamB then .dataHere else .receiveB)) := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  by_cases here : r.teamA = r.teamB <;>
    simp [Range.selected,Range.bank,decision,Decision.role,tag,one,here,Ne.symm]

theorem data_dest {r : Range w} {team : Word w} (hw : 0 < w) (tag : r.kind = 1)
    {mode : Role} (sel : r.selected team = some (some mode)) {reg : Reg}
    (dst : reg ∈ mode.destinations) : reg = 14 := by
  have one : (1 : Word w) ≠ 0 := fun h => by
    have v := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow hw.ne' (by decide : 1 < 2))] at v
    omega
  simp (config := {decide := true}) only [Range.selected,decision,Decision.role,Range.bank,tag] at sel
  split_ifs at sel <;> cases sel <;> simp_all [Role.destinations]

/-- The four transfer columns that concern a data destination. These are read from
the scheduler image by `DataWriter.range_fields`; the source columns locate
the source team and its prepared data. -/
structure DataColumns (rows : ℕ → Range w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → ℕ) (origin stride : ℕ) : Prop where
  /-- All entries of the data prefix have tag one. -/
  kind : ∀ i : Fin (d.directory pp lp).length, (rows i).kind = 1
  /-- Destination team is the owner of the actual cell. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamB.val = owner (d.directory pp lp)[i.val].cell
  /-- Length of the exact populated delivery piece. -/
  width : ∀ i : Fin (d.directory pp lp).length, (rows i).width.val = (d.directory pp lp)[i.val].width
  /-- Receiver location is its physical bank base plus the within-cell slot. -/
  destination : ∀ i : Fin (d.directory pp lp).length,
    (rows i).dstB.val = origin+(d.directory pp lp)[i.val].cell*stride+(d.directory pp lp)[i.val].slot

/-- In the completed data-plus-shared directory, each bit of a genuine populated
data demand is the last writer of its assigned cell input. Compaction retains the
candidate, the two slicing schemes distinguish logical lanes, and the supplied-word
allocation gives distinct absolute addresses even for two ranges on the same team. -/
theorem data_lastWrite_disjoint {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        (origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∨
         ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ origin) ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  let team := (rows i).teamB
  let mode : Role := if (rows i).teamA = team then .dataHere else .receiveB
  let a := d.deliveredAt pp lp origin stride ⟨i,j⟩
  have addr (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      d.deliveredAt pp lp origin stride ⟨n,k⟩ = (rows n).dstB.val+k.val :=
    congrArg (· + k.val) (cols.destination n).symm
  have input_lt (n : Fin (d.directory pp lp).length) (k : Fin (d.directory pp lp)[n.val].width) :
      (rows n).dstB.val+k.val < origin+cells*stride := addr n k ▸ place.deliveredAt_lt bound origin stride room ⟨n,k⟩
  have positive (n : Fin (d.directory pp lp).length) : 0 < (d.directory pp lp)[n.val].width := by
    have mem := List.getElem_mem n.isLt
    exact of_decide_eq_true (List.mem_filter.mp (show (d.directory pp lp)[n.val] ∈ d.directory pp lp from mem)).2
  have fit (n : Fin (d.directory pp lp).length) :
      (rows n).dstB.val+(rows n).width.val ≤ 2^w := by
    let k : Fin (d.directory pp lp)[n.val].width := ⟨_,Nat.sub_lt (positive n) (by decide : 0 < 1)⟩
    have h := (input_lt n k).trans_le fits
    dsimp [k] at h
    rw [cols.width]; omega
  have selected : (rows i).selected team = some (some mode) := (rows i).receivingData hw (cols.kind i)
  apply LastWrite.of_intervals (i.isLt.trans_le enough) (show j.val < (rows i).width.val by rw [cols.width]; exact j.isLt)
    selected 14 (by dsimp [mode]; split <;> decide) (addr i j)
  · intro e he; rw [data_dest hw (cols.kind i) selected he]; exact fit i
  · intro e he; exact Or.inl (congrArg (fun x => ((rows i).bank team x).val) (data_dest hw (cols.kind i) selected he))
  · intro n hin hn m hm reg hr
    by_cases raw : n < (d.directory pp lp).length
    · let p : Fin (d.directory pp lp).length := ⟨n,raw⟩
      have hreg : reg = 14 := data_dest hw (cols.kind p) hm hr
      subst reg
      refine ⟨fit p,?_⟩
      change a < (rows p).dstB.val ∨ (rows p).dstB.val+(rows p).width.val ≤ a
      by_contra! clash
      let k : Fin (d.directory pp lp)[p.val].width := ⟨a-(rows p).dstB.val,by rw [← cols.width p]; omega⟩
      have he : d.deliveredAt pp lp origin stride ⟨i,j⟩ = d.deliveredAt pp lp origin stride ⟨p,k⟩ := by
        rw [addr p k]; change a = (rows p).dstB.val+(a-(rows p).dstB.val); omega
      have same := congrArg (fun b : d.PopulatedBit pp lp => b.1.val) (place.deliveredAt_injective bound origin stride room he)
      exact (Nat.ne_of_lt hin) same
    · obtain ⟨start,cap⟩ := shared n (by omega) hn m hm reg hr
      refine ⟨cap,start.elim (fun lo => Or.inl ((place.deliveredAt_lt bound origin stride room ⟨i,j⟩).trans_le lo)) ?_⟩
      intro hi
      have lo : origin ≤ a := by
        change origin ≤ origin + _ + _ + _
        omega
      exact Or.inr (hi.trans lo)

/-- The data-first specialization places every later writable range above the data slabs. -/
theorem data_lastWrite {rows : ℕ → Range w} {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) (fits : origin+cells*stride ≤ 2^w) {owner : ℕ → ℕ}
    (cols : DataColumns rows d pp lp owner origin stride) (count : ℕ) (enough : (d.directory pp lp).length ≤ count)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width)
    (shared : ∀ k, (d.directory pp lp).length ≤ k → k < count → ∀ m,
      (rows k).selected (rows i).teamB = some (some m) → ∀ reg ∈ m.destinations,
        origin+cells*stride ≤ ((rows k).bank (rows i).teamB reg).val ∧
        ((rows k).bank (rows i).teamB reg).val + (rows k).width.val ≤ 2^w) :
    LastWrite rows (rows i).teamB count i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint place bound origin stride room hw fits cols count enough i j
  intro k hk hc m hm r hr
  obtain ⟨lo,fit⟩ := shared k hk hc m hm r hr
  exact ⟨Or.inl lo,fit⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSharedLastWrite
section
/-! # Last writes to the two ordered banks of each shared symbol pair -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA RoutingISA.Transmission VPVNP.BurstRAM



variable {w : ℕ}

/-- The physical ranges carry the shared writer's ordered endpoint banks, with each
declared shared width bounded by their common stride. -/
structure Layout.LastWriteFields (l : Layout) (rows : ℕ → Range w) : Prop where
  /-- First endpoint of the original pair. -/
  first : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstA.val = l.view s t
  /-- Second endpoint in the reverse bank. -/
  second : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).dstB.val = l.view t s
  /-- The stride covers the complete shared payload, including selectors. -/
  width : ∀ t < l.groups, ∀ s < t, (rows (l.rowIndex s t)).width.val ≤ l.stride

/-- All shared descriptor columns survive the scheduler. This applies directly to
the emitted record words after the count update and also to the image before it. -/
theorem Layout.shared_range_fields (l : Layout) {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j)
    {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    let r := tableRange tab m (l.rowIndex s t)
    r.kind.val = 0 ∧ r.teamA.val = src (l.owners+s) ∧ r.teamB.val = src (l.owners+t) ∧
      r.width.val = l.selectors+l.crossWidth src s t ∧ r.source.val = 0 ∧
      r.dstA.val = l.view s t ∧ r.dstB.val = l.view t s := by
  let i := l.rowIndex s t
  have hi : i < tab.count := count ▸ l.index_lt hs ht
  let base := cursorAt (Fin.ofNat _ tab.records : Word w) 7 i
  have cap := al.address (tab.contains_record hi (by decide : 6 < 7))
  have bv : base.val = tab.records+i*7 := cursorVal tab.records 7 i (by omega)
  have column (j : Fin 7) : readings m (base + Fin.ofNat _ j.val).val = l.row src s t j := by
    have inside := tab.contains_record hi j.isLt
    rw [addFieldVal _ _ (by have := j.isLt; omega), bv,
      show tab.records+i*7+j.val = 7*i+tab.records+j.val by omega,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside)]
    simpa only [Layout.address,← recordBase,Nat.add_comm (7*i) tab.records] using records t ht s hs j
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings m base.val = 0
  simpa [Layout.row] using column 0

/-- The actual scheduler image and the shared emitter's exact seven-word rows supply
all fields needed for last-writer reconstruction. -/
theorem Layout.LastWriteFields.of_scheduled {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (image : tab.Image row before (readings m))
    (al : tab.Allocated w) (fit : l.Fits w src) (recordBase : tab.records = l.records)
    (count : tab.count = l.dataCount + l.groups.choose 2)
    (records : ∀ t < l.groups, ∀ s < t, ∀ j : Fin 7,
      before (l.address (l.rowIndex s t)+j.val) = l.row src s t j) :
    l.LastWriteFields (tableRange tab m) := by
  have cols t ht s hs := l.shared_range_fields image al recordBase count records (s := s) (t := t) hs ht
  exact ⟨fun t ht s hs => (cols t ht s hs).2.2.2.2.2.1,
    fun t ht s hs => (cols t ht s hs).2.2.2.2.2.2,
    fun t ht s hs => (cols t ht s hs).2.2.2.1 ▸ fit.widthFit t ht s hs⟩

/-- The shared pass's completed image supplies all recorded columns for the scheduler. -/
theorem Layout.LastWriteFields.of_image {l : Layout} {tab : TableLayout} {row : ℕ → TableRow}
    {src before : ℕ → ℕ} {m : Memory w} (shared : l.Image src (l.dataCount+l.groups.choose 2) before)
    (image : tab.Image row before (readings m)) (al : tab.Allocated w) (fit : l.Fits w src)
    (recordBase : tab.records = l.records) (count : tab.count = l.dataCount+l.groups.choose 2) :
    l.LastWriteFields (tableRange tab m) :=
  of_scheduled image al fit recordBase count (fun t ht s hs => shared.rows t ht s hs (l.index_lt hs ht))

theorem index_covered (l : Layout) {i : ℕ} (hi : l.dataCount ≤ i)
    (endAt : i < l.dataCount+l.groups.choose 2) : ∃ t < l.groups, ∃ s < t, i = l.rowIndex s t := by
  have find (n : ℕ) (lt : i < l.dataCount+n.choose 2) : ∃ t < n, ∃ s < t, i = l.rowIndex s t := by
    induction n with
    | zero => simp at lt; omega
    | succ n ih =>
      by_cases prior : i < l.dataCount+n.choose 2
      · obtain ⟨t,ht,s,hs,eq⟩ := ih prior
        exact ⟨t,ht.trans n.lt_succ_self,s,hs,eq⟩
      · rw [choose_succ_two] at lt
        exact ⟨n,n.lt_succ_self,i-(l.dataCount+n.choose 2),by omega,by dsimp [Layout.rowIndex]; omega⟩
  exact find l.groups endAt

private theorem key_inj {g u v x y : ℕ} (hv : v < g) (hy : y < g) (eq : u*g+v = x*g+y) :
    u = x ∧ v = y := by
  have hdiv := congrArg (· / g) eq
  rw [Nat.mul_comm u g,Nat.mul_comm x g] at hdiv
  have hmod := congrArg (· % g) eq
  have hg : 0 < g := Nat.zero_lt_of_lt hv
  simpa only [Nat.mul_add_div hg, Nat.div_eq_of_lt hv,Nat.div_eq_of_lt hy,Nat.add_zero,
    Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy] using And.intro hdiv hmod

theorem destination_key {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (team : Word w) {s t : ℕ} (hs : s < t) (ht : t < l.groups) {mode : Role} {d : Reg}
    (hd : d ∈ mode.destinations) : ∃ k < l.groups^2,
    ((rows (l.rowIndex s t)).bank team d).val = l.banks+l.stride*k ∧
      (k = s*l.groups+t ∨ k = t*l.groups+s) := by
  have cases : d = 13 ∨ d = 14 := by cases mode <;> simp_all [Role.destinations]
  rcases cases with rfl | rfl
  · exact ⟨_,square_key (hs.trans ht) ht,fields.first t ht s hs,Or.inl rfl⟩
  · exact ⟨_,square_key ht (hs.trans ht),fields.second t ht s hs,Or.inr rfl⟩

theorem ordered_span {l : Layout} {a b : ℕ} (h : a < b) :
    l.banks+l.stride*a+l.stride ≤ l.banks+l.stride*b := by
  have n := Nat.mul_le_mul_left l.stride h
  rw [Nat.mul_succ] at n
  omega

/-- Every selected destination of the pair has this bit as its last writer. This applies
to both local shared stores and the single store of either remote receiving role. -/
theorem Layout.shared_lastWrite {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (d : Reg) (hd : d ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j
      (((rows (l.rowIndex s t)).bank team d).val+j) := by
  obtain ⟨k,hk,bk,orient⟩ := destination_key fields team hs ht hd
  have width := fields.width t ht s hs
  apply LastWrite.of_intervals (l.index_lt hs ht) hj sel d hd rfl
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    have before := ordered_span (l := l) hv
    omega
  · intro e he
    obtain ⟨v,hv,be,_⟩ := destination_key fields team hs ht he
    rcases lt_trichotomy v k with h | h | h
    · have before := ordered_span (l := l) h
      omega
    · rw [be,bk,h]
      exact Or.inl rfl
    · have before := ordered_span (l := l) h
      omega
  · intro n hin hn next hnsel e he
    have begins : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    obtain ⟨t',ht',s',hs',rfl⟩ := index_covered l (begins.trans hin.le) hn
    obtain ⟨v,hv,be,orient'⟩ := destination_key fields team hs' ht' he
    have w' := fields.width t' ht' s' hs'
    have endFit := ordered_span (l := l) hv
    refine ⟨by omega,?_⟩
    have ne : k ≠ v := by
      intro eq
      rcases orient with hk' | hk' <;> rcases orient' with hv' | hv' <;> rw [hk',hv'] at eq
      · obtain ⟨rfl,rfl⟩ := key_inj ht ht' eq
        exact Nat.lt_irrefl _ hin
      · have ⟨_,_⟩ := key_inj ht (hs'.trans ht') eq
        omega
      · have ⟨_,_⟩ := key_inj (hs.trans ht) ht' eq
        omega
      · obtain ⟨rfl,rfl⟩ := key_inj (hs.trans ht) (hs'.trans ht') eq
        exact Nat.lt_irrefl _ hin
    rcases Nat.lt_or_gt_of_ne ne with h | h <;> have := ordered_span (l := l) h <;> omega


/-- The first endpoint's actual store is final at the forward ordered view. -/
theorem Layout.shared_lastWrite_A {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesA : 13 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view s t+j) := by
  rw [← fields.first t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 13 writesA

/-- The second endpoint's actual store is final at the reverse ordered view. -/
theorem Layout.shared_lastWrite_B {l : Layout} {rows : ℕ → Range w} (fields : l.LastWriteFields rows)
    (room : l.banks+l.stride*l.groups^2 ≤ 2^w) (team : Word w) {s t j : ℕ}
    (hs : s < t) (ht : t < l.groups) {mode : Role}
    (sel : (rows (l.rowIndex s t)).selected team = some (some mode))
    (hj : j < (rows (l.rowIndex s t)).width.val) (writesB : 14 ∈ mode.destinations) :
    LastWrite rows team (l.dataCount+l.groups.choose 2) (l.rowIndex s t) mode j (l.view t s+j) := by
  rw [← fields.second t ht s hs]
  exact shared_lastWrite fields room team hs ht sel hj 14 writesB

end Cube.SharedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataColumns
section
/-! # Correspondence of the two native seven-column encodings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

private theorem row_words (r : Row) : r.words.length = 7 := rfl

private theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

/-- Native scheduled rows have the destination columns used by `data_lastWrite`
whenever the public owner table encodes the fixed-stride bank allocation and the
shared-row appender retains the data prefix written by the native compiler. -/
theorem DataColumns.of_image {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (m : Memory w) (count : (d.directory pp lp).length ≤ l.count)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride)
    (recorded : ∀ i : Fin (d.directory pp lp).length, ∀ j : Fin 7,
      before (l.records+i.val*7+j.val) =
        (DataWriter.record emit (readings m) (d.directory pp lp)[i.val])[j.val]'j.isLt) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  have fields (i : Fin (d.directory pp lp).length) :=
    DataWriter.range_fields image al (i.isLt.trans_le count) emit m (d.directory pp lp)[i.val] (recorded i)
  refine ⟨fun i => ?_,fun i => (fields i).2.2.1.trans (owners i).1,
    fun i => (fields i).2.2.2.1,fun i => ?_⟩
  · apply Fin.ext
    have bound := (tableRange l after i).kind.isLt
    rw [(fields i).1] at bound ⊢
    rw [Fin.val_one',Nat.mod_eq_of_lt bound]
  · rw [(fields i).2.2.2.2.2.2,(owners i).2]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataMaterialized
section
/-! # The original data prefix in the combined native transfer table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The shared writer appends after every lowered delivery and updates only the
separate count word. Thus every scalar, including the absolute receiver address
and substituted source, survives with its initial data-row meaning. -/
theorem DataWriter.retained_record {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output) (count : g.dataCount = emit.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    {i : ℕ} (hi : i < emit.count) {r : Row}
    (raw : demandAt (readings m) (emit.input+i*7) = r)
    (fitted : ∀ x ∈ record emit (readings m) r, x < 2^w) (j : Fin 7) :
    before (emit.output+i*7+j.val) = (record emit (readings m) r)[j.val]'j.isLt := by
  rw [shared.outside]
  · have val := (publish_read emit pub m sep).2 i hi j
    change (publish emit pub m (emit.output+i*7+j.val)).val = _
    rw [val]
    unfold encoded
    simp only [List.getElem_map,raw]
    apply word_val
    exact fitted _ (List.getElem_mem j.isLt)
  · rw [frame]; have := j.isLt; rcases sep with lo | hi'; all_goals omega
  · left; unfold Cube.SharedRows.Layout.address; rw [output,count]; have := j.isLt; omega

/-- Feed the actual two consecutive writer outputs into the scheduler. A true cell-owner
table and the compacted placement records yield the exact columns used in the final
last-write proof. -/
theorem DataColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ) (origin stride : ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w)
    (owners : ∀ i : Fin (d.directory pp lp).length,
      let cell := (d.directory pp lp)[i.val].cell
      readings m (emit.owners+cell*2) = owner cell ∧
      readings m (emit.owners+cell*2+1) = origin+cell*stride) :
    DataColumns (tableRange l after) d pp lp owner origin stride := by
  apply DataColumns.of_image image al d pp lp owner origin stride emit m (data.trans_le full) owners
  intro i j; rw [sched]
  exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0301x1
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionPlacedData
section
/-! # Last writers across the combined data and shared symbol-pair layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function


/-- Every selected shared destination lies in the fitted symbol-pair arena. This is
derived from the two real ordered endpoints of every emitted strict symbol pair. -/
theorem shared_destination_span {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ g.banks+g.stride*g.groups^2 := by
  obtain ⟨t,ht,s,hs,rfl⟩ := Cube.SharedRows.index_covered g after doneAt
  obtain ⟨v,hv,base,_⟩ := Cube.SharedRows.destination_key shared team hs ht dest
  rw [base]
  have hi := Cube.SharedRows.ordered_span (l := g) hv
  have wid := shared.width t ht s hs
  omega

/-- Each fitted pair bank supplies a fitted word interval for an actual shared role. -/
theorem shared_destination_bounds {w : ℕ} {g : Cube.SharedRows.Layout} {rows : ℕ → Range w}
    (shared : g.LastWriteFields rows) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (k : ℕ) (after : g.dataCount ≤ k) (doneAt : k < g.dataCount+g.groups.choose 2)
    (team : Word w) (mode : Role) (reg : Reg) (dest : reg ∈ mode.destinations) :
    g.banks ≤ ((rows k).bank team reg).val ∧
      ((rows k).bank team reg).val+(rows k).width.val ≤ 2^w := by
  obtain ⟨lo,hi⟩ := shared_destination_span shared k after doneAt team mode reg dest
  exact ⟨lo,hi.trans room⟩

/-- With the packed-cell and pair arenas disjoint, every actual populated data bit is
the final physical store at its assigned consumer slot. Both writer images may be
obtained from the native programs via `DataColumns.of_writers` and
`Cube.SharedRows.Layout.LastWriteFields.of_scheduled`. -/
theorem placed_data_lastWrite_disjoint {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) := by
  apply data_lastWrite_disjoint placement bound origin stride room hw dataRoom cols _ (by omega)
  intro k hk hke mode _ reg hreg
  obtain ⟨lo,hi⟩ := shared_destination_span shared k (by rwa [← count]) hke (rows i).teamB mode reg hreg
  exact ⟨disjoint.elim (fun h => Or.inl (h.trans lo)) (fun h => Or.inr (hi.trans h)),hi.trans capacity⟩

/-- Data-first specialization of the two-order last-writer result. -/
theorem placed_data_lastWrite {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width) :
    LastWrite rows (rows i).teamB (g.dataCount+g.groups.choose 2) i.val
      (if (rows i).teamA = (rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩) :=
  placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count (Or.inl disjoint)
    (by omega) capacity i j

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPlacedProtection
section
/-! # Preservation of the source arrays below the cell and pair banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function


/-- Every reached store of a populated data row lies inside its cell allocation. -/
theorem data_destination_bounds {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    (i : Fin (d.directory pp lp).length) (team : Word w) (mode : Role)
    (sel : (rows i).selected team = some (some mode)) (reg : Reg) (dest : reg ∈ mode.destinations) :
    origin ≤ ((rows i).bank team reg).val ∧
      ((rows i).bank team reg).val+(rows i).width.val ≤ origin+cells*stride := by
  obtain rfl := RoutingISA.Transmission.data_dest hw (cols.kind i) sel dest
  let r := (d.directory pp lp)[i.val]
  have positive : 0 < r.width := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt :
    r ∈ d.directory pp lp)).2
  let j : Fin r.width := ⟨r.width-1,by omega⟩
  have upper := placement.deliveredAt_lt bound origin stride room ⟨i,j⟩
  change origin+r.cell*stride+r.slot+j.val < origin+cells*stride at upper
  change origin ≤ (rows i).dstB.val ∧ (rows i).dstB.val+(rows i).width.val ≤ _
  rw [cols.destination,cols.width]
  change origin ≤ origin+r.cell*stride+r.slot ∧ origin+r.cell*stride+r.slot+r.width ≤ _
  dsimp only [j] at upper
  omega

/-- All native data and symbol-pair writes protect every processor or prepared pin
address below the first cell bank. The statement holds for any selected role on any
team, even when a later shared row is local to both endpoints. -/
theorem placed_protects_below_banks {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (dataRoom : origin+cells*stride ≤ 2^w) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < min origin g.banks) : (rows k).protectsCell team a := by
  intro mode sel reg dest
  by_cases hd : k < (d.directory pp lp).length
  · obtain ⟨lo,hi⟩ := data_destination_bounds placement bound origin stride room hw cols ⟨k,hd⟩ team mode sel reg dest
    exact ⟨hi.trans (by omega),Or.inl ((lt_min_iff.mp low).1.trans_le lo)⟩
  · obtain ⟨lo,hi⟩ := shared_destination_bounds shared capacity k (by omega) reached team mode reg dest
    exact ⟨hi,Or.inl ((lt_min_iff.mp low).2.trans_le lo)⟩

/-- Data-first specialization of the protected prefix. -/
theorem placed_protects_below {w : ℕ} {rows : ℕ → Range w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns rows d pp lp owner origin stride)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w)
    {k : ℕ} (reached : k < g.dataCount+g.groups.choose 2) (team : Word w)
    {a : ℕ} (low : a < origin) : (rows k).protectsCell team a :=
  placed_protects_below_banks placement bound origin stride room hw cols shared count (by omega) capacity
    reached team (lt_min_iff.mpr ⟨low,by omega⟩)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0296
section


-- SOURCE OAI.Computability.BorderVNP.CubeISASelectorRead
section
/-! # Reading the little-endian selector of one physical cube packet

Register 24 contains the packet prefix base, 41 the number of bits, and 42 the
exclusive number of valid selector ranks. The decoded rank returns in 43.
The loop visits the input positions backwards, accumulating high bits first.
Any nonbinary memory word or spare rank takes an actual rejection instruction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SelectorRead

open RoutingISA VPVNP.BurstRAM VPVNP.RAMSerialization Finset

/-- Interpret a possibly malformed word array by testing each addressed word for one.
The native test checks binarity separately, so this defines a value on every input. -/
def decoded (mem : ℕ → ℕ) (base width : ℕ) : Word width :=
  (wordBits width).symm (fun j => decide (mem (base+j.val) = 1))

/-- All input words are bits and the ordinal they encode lies in the selector range. -/
def Valid (mem : ℕ → ℕ) (base width count : ℕ) : Prop :=
  (∀ j < width, mem (base+j) < 2) ∧ (decoded mem base width).val < count

theorem digit (mem : ℕ → ℕ) (base width k : ℕ) (hk : k < width) :
    (if mem (base+k) = 1 then 1 else 0) = (decoded mem base width).val / 2^k % 2 := by
  let a := decoded mem base width
  have h : a.val.testBit k = decide (mem (base+k)=1) :=
    (VPVNP.LiveHeader.testBit_wordBits a ⟨k,hk⟩).trans (congrFun ((wordBits width).apply_symm_apply _) ⟨k,hk⟩)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have e : a.val/2^k%2 = 1 ↔ mem (base+k)=1 := by simpa only [decide_eq_decide] using h
  change _ = a.val/2^k%2
  split <;> omega

/-- The two increments are the cursor and the two-valued alphabet limit. -/
def init : RoutingISA.Code := .block [.constant 50 0,.constant 43 0,.constant 51 1,.constant 52 2]

/-- Reject a nonbinary word. A one increments the doubled accumulator. -/
def appendBit : RoutingISA.Code := .ifLt 54 52
  (.ifEq 54 51 (.binary .add 43 43 51) .nop) .reject

/-- Read the next reverse-indexed input word and double the accumulated prefix. -/
def fetchBit : RoutingISA.Code := .block [.binary .sub 53 41 51,.binary .sub 53 53 50,
  .binary .add 53 24 53,.load 54 53,.binary .add 43 43 43]

/-- Read one addressed source word, starting at the most significant position. -/
def step : RoutingISA.Code := .seq fetchBit (.seq appendBit (.binary .add 50 50 51))

/-- The final unsigned comparison rejects unused ranks. -/
def reader : RoutingISA.Code := .seq init (.seq (.whileLt 50 41 step) (requireLt 43 42))

private theorem append_eval (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) :
    appendBit.evalNat p mem reg =
      if reg 54 = 1 then Function.update reg 43 (reg 43+1) else reg := by
  by_cases h : reg 54 = 1 <;> simp [appendBit,Code.evalNat,addressOp,one,two,h]

private theorem append_safe {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.safeReadOnly w p mem reg ↔ reg 54 < 2 := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.safeReadOnly,one,two,h]

private theorem append_fit {w : ℕ} (p : Arg → ℕ) (mem : ℕ → ℕ) (reg : Reg → ℕ)
    (one : reg 51 = 1) (two : reg 52 = 2) (fits : reg 54 = 1 → reg 43+1 < 2^w) :
    appendBit.relaxReject.safeReadOnly w p mem reg := by
  by_cases h : reg 54 = 1
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,addressOpFits,one,two,h,fits h]
  · simp [appendBit,Code.relaxReject,Code.safeReadOnly,one,two,h]

private structure At (mem : ℕ → ℕ) (base width count i : ℕ) (z : NatState) : Prop where
  memory : z.mem = mem
  packet : z.reg 24 = base
  bits : z.reg 41 = width
  choices : z.reg 42 = count
  ordinal : z.reg 43 = (decoded mem base width).val / 2^(width-i)
  cursor : z.reg 50 = i
  one : z.reg 51 = 1
  two : z.reg 52 = 2

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem step_test (mem : ℕ → ℕ) (base width count i : ℕ) (s : Bank w) (m : Memory w)
    (room : base+width ≤ 2^w) (word : width ≤ w) (hi : i < width)
    (hs : At mem base width count i (.ofWords s m)) :
    TestRun pub mac step s m step.slots (mem (base+(width-1-i)) < 2) (At mem base width count (i+1)) := by
  let k := width-1-i
  let q := (decoded mem base width).val
  let a := q/2^(k+1)
  let x := mem (base+k)
  have h24 : readings s 24 = base := hs.packet
  have h41 : readings s 41 = width := hs.bits
  have h42 : readings s 42 = count := hs.choices
  have prev : k+1 = width-i := by dsimp [k]; omega
  have h43 : readings s 43 = a := by change readings s 43 = q/2^(k+1); rw [prev]; exact hs.ordinal
  have h50 : readings s 50 = i := hs.cursor
  have h51 : readings s 51 = 1 := hs.one
  have h52 : readings s 52 = 2 := hs.two
  have hm : readings m = mem := hs.memory
  have hk : k < width := by dsimp [k]; omega
  have pfit : base+k < 2^w := by omega
  have ifit : i+1 < 2^w := lt_of_le_of_lt hi (h41 ▸ (s 41).isLt)
  have qfit : q < 2^w := (decoded mem base width).isLt.trans_le (Nat.pow_le_pow_right (by decide) word)
  have readBit := digit mem base width k hk
  have next : a+a+(if x = 1 then 1 else 0) = q/2^k := by
    rw [show (if x = 1 then 1 else 0) = q/2^k%2 from readBit]
    dsimp [a]
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    omega
  have nfit : q/2^k < 2^w := (Nat.div_le_self ..).trans_lt qfit
  have dbl : a+a < 2^w := by omega
  have plus : x = 1 → a+a+1 < 2^w := by intro hx; rw [ite_eq_left hx] at next; omega
  let t := fetchBit.evalNat (readings pub) (readings m) (readings s)
  have ht : t = Function.update (Function.update (Function.update (readings s) 53 (base+k)) 54 x) 43 (a+a) := by
    simp (config := {decide := true}) [t,fetchBit,Code.block,Code.evalNat,addressOp,h24,h41,h50,h51,h43,hm,k,x]
  have t54 : t 54 = x := by simp (config := {decide := true}) [ht]
  have t43 : t 43 = a+a := by simp [ht]
  have t51 : t 51 = 1 := by simp (config := {decide := true}) [ht,h51]
  have t52 : t 52 = 2 := by simp (config := {decide := true}) [ht,h52]
  have ok := append_safe (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have fit := append_fit (w := w) (readings pub) (readings m) t t51 t52 (by rw [t54,t43]; exact plus)
  have vals := append_eval (readings pub) (readings m) t t51 t52
  rw [t54,t43] at vals
  rw [t54] at ok
  have small : 1 ≤ width := by omega
  have sub : i ≤ width-1 := by omega
  change base+(width-1-i) < 2^w at pfit
  have same : width-(i+1) = k := by dsimp [k]; omega
  have fetch : fetchBit.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetchBit,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      h24,h41,h50,h51,h43,pfit,small,sub,dbl]
  let z := appendBit.evalNat (readings pub) (readings m) t
  have zz : z = Function.update t 43 (q/2^k) := by
    dsimp only [z]
    rw [vals,← next]
    by_cases hx : x = 1
    · simp [hx]
    · simp [hx,← t43]
  have inc : addressOpFits w .add (z 50) (z 51) := by
    simpa (config := {decide := true}) [zz,ht,addressOpFits,h50,h51] using ifit
  apply CubeLengths.readTest _ s m _ _ (by decide)
  · change fetchBit.safeReadOnly w _ _ _ ∧ appendBit.relaxReject.safeReadOnly w _ _ t ∧
      addressOpFits w .add ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 50)
        ((appendBit.relaxReject.evalNat (readings pub) (readings m) t) 51)
    exact ⟨fetch,fit,by simpa only [Code.evalNat_relaxReject] using inc⟩
  · change (fetchBit.safeReadOnly w _ _ _ ∧ appendBit.safeReadOnly w _ _ t ∧
      addressOpFits w .add (z 50) (z 51)) ↔ x < 2
    simp only [fetch,ok,inc,true_and,and_true]
  · let out := Function.update z (50 : Reg) (z 50+z 51)
    change At mem base width count (i+1) ⟨out,readings m⟩
    refine ⟨hm,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [out,zz,ht,h24,h41,h42,h50,h51,h52,same,q]

/-- Registers changed by the selector reader. All other words survive. -/
def Scratch (j : Reg) : Prop := j = 43 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54

private theorem keeps (j : Reg) (h : ¬ Scratch j) : reader.keeps j = true := by
  simp only [Scratch,not_or] at h
  obtain ⟨h43,h50,h51,h52,h53,h54⟩ := h
  simp [reader,step,fetchBit,appendBit,init,requireLt,Code.block,Code.keeps,h43,h50,h51,h52,h53,h54]

/-- The actual fixed selector reader returns exactly on valid binary, in-range
inputs and outputs the precise rank. The two static words are the selector bit
width and count. Registers outside the declared scratch bank and all memory survive. -/
theorem reader_run (s : Bank w) (m : Memory w) (base width count : ℕ)
    (hb : readings s 24 = base) (hw : readings s 41 = width) (hc : readings s 42 = count)
    (two : 2 < 2^w) (word : width ≤ w) (room : base+width ≤ 2^w) :
    TestRun pub mac reader s m (init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
      (Valid (readings m) base width count) (fun z => z.mem = readings m ∧
        z.reg 43 = (decoded (readings m) base width).val ∧ ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  let mem := readings m
  let I := At mem base width count
  let good i := mem (base+(width-1-i)) < 2
  have one : 1 < 2^w := by omega
  have zero : (decoded mem base width).val/2^width = 0 := Nat.div_eq_of_lt (decoded mem base width).isLt
  have start : TestRun pub mac init s m init.slots True (I 0) := by
    apply CubeLengths.readTest _ s m _ _ (by decide)
    · change init.safeReadOnly _ _ _ _
      simp [init,Code.block,Code.safeReadOnly,one,two]
    · simp [init,Code.block,Code.safeReadOnly,one,two]
    · refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,Code.block,Code.evalNat,hb,hw,hc,zero]
  have loop (u : Bank w) (mu : Memory w) (hs : I 0 (.ofWords u mu)) :
      TestRun pub mac (.whileLt 50 41 step) u mu (width*(step.slots+1)+1)
        (∀ j < width, mem (base+j) < 2) (I width) := by
    apply (test_counted_loop 50 41 step width (fun _ => step.slots) good I
      (fun _ _ hz => ⟨hz.cursor,hz.bits⟩) (fun i hi t mt hz => step_test mem base width count i t mt
        room word hi hz) 0 (Nat.zero_le _) u mu hs).mono (by simp) ?_ (fun _ hz => hz)
    constructor
    · intro h j hj
      have rev : width-1-(width-1-j) = j := by omega
      simpa only [good,rev] using h (width-1-j) (Nat.zero_le _) (by omega)
    · intro h j _ hj
      exact h (width-1-j) (by omega)
  have finish (u : Bank w) (mu : Memory w) (hs : I width (.ofWords u mu)) :
      TestRun pub mac (requireLt 43 42) u mu (requireLt 43 42).slots
        ((decoded mem base width).val < count) (I width) := by
    have h43 : readings u 43 = (decoded mem base width).val := by simpa [NatState.ofWords] using hs.ordinal
    have h42 : readings u 42 = count := hs.choices
    apply CubeLengths.readTest _ u mu _ _ (by decide)
    · simp [requireLt,Code.relaxReject,Code.safeReadOnly]
    · simp [requireLt,Code.safeReadOnly,h42,h43]
    · simpa [NatState.ofWords,requireLt,Code.evalNat] using hs
  have all := (start.seq fun u mu hz => (loop u mu hz).seq finish).mono
    (cost' := init.slots+width*(step.slots+1)+1+(requireLt 43 42).slots)
    (ok' := Valid mem base width count) (Q := I width) (by omega) (by simp [Valid]) (fun _ hp => hp)
  have post {es t mt} (r : Runs pub mac reader s m es t mt) (h : I width (.ofWords t mt)) :
      readings mt = mem ∧ readings t 43 = (decoded mem base width).val ∧
        ∀ j, ¬ Scratch j → readings t j = readings s j :=
    ⟨h.memory,by simpa [NatState.ofWords] using h.ordinal,fun j hj => congrArg Fin.val (r.keepsReg (keeps j hj))⟩
  constructor
  · intro valid
    obtain ⟨es,t,mt,r,cap,h⟩ := all.complete valid
    exact ⟨es,t,mt,r,cap,post r h⟩
  · intro es t mt r
    obtain ⟨valid,h⟩ := all.sound r
    exact ⟨valid,post r h⟩

open Tally

variable {n K h : ℕ}

/-- Concrete physical bits of an actual selector in its fixed-width prefix. -/
def Stored (mem : ℕ → ℕ) (base : ℕ) (u : Selector n K h) : Prop :=
  ∀ j : Fin (selectorWidth n K h), mem (base+j.val) =
    (wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j).toNat

/-- The RAM prefix decodes to the selector's actual mixed-radix rank. -/
theorem Stored.rank {mem : ℕ → ℕ} {base : ℕ} {u : Selector n K h} (stored : Stored mem base u) :
    (decoded mem base (selectorWidth n K h)).val = (selectorOrder n K h u).val := by
  let x : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have e : decoded mem base (selectorWidth n K h) = x := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [decoded,Equiv.apply_symm_apply]
    funext j
    rw [stored j]
    change decide ((wordBits _ x j).toNat=1) = wordBits _ x j
    cases wordBits _ x j <;> decide
  exact congrArg Fin.val e

/-- The accepted raw prefixes are exactly the unique encodings of valid physical
selectors, including an empty range, a zero-bit field, and unused binary codes. -/
theorem valid_iff_existsUnique (mem : ℕ → ℕ) (base : ℕ) :
    Valid mem base (selectorWidth n K h) (Fintype.card (Selector n K h)) ↔
      ∃! u : Selector n K h, Stored mem base u := by
  constructor
  · rintro ⟨bits,rank⟩
    let v := decoded mem base (selectorWidth n K h)
    let u := (selectorOrder n K h).symm ⟨v.val,rank⟩
    have he : (selectorOrder n K h u).val = v.val := by simp [u]
    refine ⟨u,fun j => ?_,fun t ht => (selectorOrder n K h).injective (Fin.ext (ht.rank.symm.trans he.symm))⟩
    have wordEq : (⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ : Word (selectorWidth n K h)) = v := Fin.ext he
    change mem (base+j.val) = (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)
      ⟨(selectorOrder n K h u).val,he ▸ v.isLt⟩ j).toNat
    rw [wordEq]
    have hb := bits j.val j.isLt
    have e : wordBits _ v j = decide (mem (base+j.val)=1) := congrFun ((VPVNP.RAMSerialization.wordBits _).apply_symm_apply _) j
    rw [e]
    by_cases one : mem (base+j.val)=1 <;> simp [one]
    omega
  · rintro ⟨u,stored,_⟩
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)

/-- On a physical selector bank, the checked native reader returns its true
ordinal to the packet decoder while preserving its caller's data. -/
theorem physical_run (s : Bank w) (m : Memory w) (base : ℕ) (u : Selector n K h)
    (stored : Stored (readings m) base u)
    (hb : readings s 24 = base) (hw : readings s 41 = selectorWidth n K h)
    (hc : readings s 42 = Fintype.card (Selector n K h)) (two : 2 < 2^w)
    (room : base+selectorWidth n K h ≤ 2^w) :
    BoundedRun pub mac reader s m (init.slots+selectorWidth n K h*(step.slots+1)+1+(requireLt 43 42).slots)
      (fun z => z.mem = readings m ∧ z.reg 43 = (selectorOrder n K h u).val ∧
        ∀ j, ¬ Scratch j → z.reg j = readings s j) := by
  have word : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow (hc ▸ (s 42).isLt.le)
  have run := reader_run (pub := pub) (mac := mac) s m base _ _ hb hw hc two word room
  have valid : Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    refine ⟨fun j hj => ?_,stored.rank ▸ (selectorOrder n K h u).isLt⟩
    rw [stored ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  exact (run.complete valid).mono le_rfl (fun _ hz => ⟨hz.1,hz.2.1.trans stored.rank,hz.2.2⟩)

end Cube.SelectorRead

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeModel
section
/-! # Reading the compact cube declaration into its public word arrays

The source begins after the branch bit and epoch profile. Its first field
is the grouping coordinate. Only upper-triangular symbol pairs occupy input
bits. The RAM output has a zero-filled lower triangle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead

/-- Fixed scalar and array layout, before looking at any candidate bits. -/
structure Layout where
  /-- Address of the secondary declaration header. -/
  header : ℕ
  /-- First source bit address, after the branch and epoch profile. -/
  source : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of candidate directions. -/
  a : ℕ
  /-- Width of the grouping coordinate word. -/
  cw : ℕ
  /-- Width of one declared row entry. -/
  rw : ℕ
  /-- Largest legal row entry. -/
  cap : ℕ
  /-- Base of the dense claimed rows. -/
  dense : ℕ
  /-- Base of the public directional totals. -/
  totals : ℕ

/-- Number of physical dense entries, including the zero lower triangle. -/
def Layout.entries (l : Layout) := l.d*l.d*l.a

/-- Address of the next upper-triangular input field at a dense cursor. -/
def Layout.start (l : Layout) := fieldStart l.source l.d l.a l.cw l.rw

/-- The declared coordinate followed by every transmitted row word passes its
individual binary and range tests. -/
def Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  Cube.SelectorRead.Valid m l.source l.cw l.a ∧
    ∀ k < l.entries, upper l.d l.a k → Cube.SelectorRead.Valid m (l.start k) l.rw (l.cap+1)

/-- Value to store for one dense row entry. -/
def Layout.value (l : Layout) (m : ℕ → ℕ) (k : ℕ) :=
  if upper l.d l.a k then (decoded m (l.start k) l.rw).val else 0

/-- Complete memory image after the coordinate and a prefix of the dense array. -/
def Layout.image (l : Layout) (m : ℕ → ℕ) (k addr : ℕ) :=
  if l.dense ≤ addr ∧ addr < l.dense+k then l.value m (addr-l.dense)
  else if addr = l.header+5 then (decoded m l.source l.cw).val else m addr

/-- The input and all outputs have representable addresses and are disjoint. -/
structure Fits (l : Layout) (w : ℕ) : Prop where
  /-- Literals zero, one and two are available. -/
  small : 2 < 2^w
  /-- The exclusive range bound for row values is representable. -/
  bound : l.cap+1 < 2^w
  /-- Coordinate field fits the decoder's word. -/
  coordWidth : l.cw ≤ w
  /-- Row field fits the decoder's word. -/
  rowWidth : l.rw ≤ w
  /-- Positive cut dimension. -/
  dimension : 0 < l.a
  /-- Exclusive array count fits a counter. -/
  count : l.entries < 2^w
  /-- Last output address for the dense table fits. -/
  denseEnd : l.dense+l.entries ≤ 2^w
  /-- Coordinate cell is addressable. -/
  coordinate : l.header+5 < 2^w
  /-- All cursor positions up to the end are representable. -/
  stream : l.start l.entries < 2^w
  /-- No dense write aliases the coordinate cell. -/
  different : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5
  /-- The compact input is disjoint from the dense output. -/
  sourceRows : l.start l.entries ≤ l.dense ∨ l.dense+l.entries ≤ l.source
  /-- The compact input is disjoint from the coordinate output. -/
  sourceCoordinate : l.header+5 < l.source ∨ l.start l.entries ≤ l.header+5

/-- Natural input address after the next candidate position. -/
theorem Layout.start_succ (l : Layout) (k : ℕ) :
    l.start (k+1) = l.start k + if upper l.d l.a k then l.rw else 0 := by
  by_cases h : upper l.d l.a k <;> simp [Layout.start,fieldStart,fieldsBefore,h,Nat.add_mul,Nat.add_assoc]

/-- The compact cursor never retreats. -/
theorem Layout.start_mono (l : Layout) : Monotone l.start :=
  monotone_nat_of_le_succ fun k => by rw [l.start_succ]; omega

/-- One dense store extends the exact memory image by a single word. -/
theorem Layout.image_step (l : Layout) (m : ℕ → ℕ) (k : ℕ) :
    Function.update (l.image m k) (l.dense+k) (l.value m k) = l.image m (k+1) := by
  funext addr
  by_cases h : addr = l.dense+k
  · subst addr
    simp [Layout.image]
  · rw [Function.update_of_ne h]
    have eq : l.dense ≤ addr ∧ addr < l.dense+k+1 ↔ l.dense ≤ addr ∧ addr < l.dense+k := by omega
    simp only [Layout.image,← Nat.add_assoc,eq]

/-- Every read in the compact input sees the original word throughout the traversal. -/
theorem Fits.input {l : Layout} {w k addr : ℕ} (room : Fits l w) (m : ℕ → ℕ) (hk : k ≤ l.entries)
    (lo : l.source ≤ addr) (hi : addr < l.start l.entries) : l.image m k addr = m addr := by
  have r := room.sourceRows
  have c := room.sourceCoordinate
  simp [Layout.image,show ¬(l.dense ≤ addr ∧ addr < l.dense+k) by omega,show addr ≠ l.header+5 by omega]

/-- Reader validity and decoded ordinal depend only on the visited compact bits. -/
theorem decoded_congr (m m' : ℕ → ℕ) (base bits count : ℕ) (h : ∀ j < bits, m (base+j) = m' (base+j)) :
    decoded m base bits = decoded m' base bits ∧
    (Cube.SelectorRead.Valid m base bits count ↔ Cube.SelectorRead.Valid m' base bits count) := by
  have he : decoded m base bits = decoded m' base bits := by
    apply congrArg (VPVNP.RAMSerialization.wordBits _).symm
    exact funext fun j => by rw [h j.val j.isLt]
  exact ⟨he,by unfold Cube.SelectorRead.Valid; rw [he]; exact and_congr_left' (forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj])⟩

/-- Read primary and secondary metadata; registers 30--34 are also the input
registers for the subsequent column-total computation. -/
def setup : Code := .block [
  readFrame 28 62 63 59, CubeLengths.field 29 2, CubeLengths.field 30 1, CubeLengths.field 31 3,
  CubeLengths.field 32 4, .binary .mul 33 28 28, CubeLengths.field 34 12,
  CubeLengths.field 20 10,CubeLengths.field 21 11,readFrame 22 62 63 63,.constant 62 5,
  .binary .add 22 22 62,readFrame 24 62 63 25,.constant 25 1,.binary .add 24 24 25,
  CubeLengths.field 62 9,.binary .add 24 24 62,.constant 23 0,.copy 41 20,.copy 42 32]

/-- Store the chosen coordinate, advance over its encoded bits, and install the
decoder's width and exclusive bound for the row fields. -/
def beginRows : Code := .block [.store 22 43,.binary .add 24 24 20,.copy 41 21,.binary .add 42 34 25]

/-- Decode the row and column symbol indices from the dense ordinal. -/
def classify : Code := .block [.binary .div 35 23 32,.binary .div 36 35 28,.binary .mod 37 35 28]

/-- A real upper field consumes exactly one width; a lower field only supplies zero. -/
def fieldValue : Code := .ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))

/-- Store the decoded value or padding zero and advance the dense ordinal. -/
def writeValue : Code := .block [.binary .add 27 30 23,.store 27 43,.binary .add 23 23 25]

/-- One dense table iteration. -/
def step : Code := .seq classify (.seq fieldValue writeValue)

/-- Full fixed instruction sequence for the compact header. -/
def decode : Code := .seq setup (.seq reader (.seq beginRows (.whileLt 23 29 step)))

/-- The public registers retained for column aggregation after the header scan. -/
structure Static (l : Layout) (reg : Reg → ℕ) : Prop where
  /-- Coordinate bit width. -/
  cw : reg 20 = l.cw
  /-- Entry bit width. -/
  rw : reg 21 = l.rw
  /-- Chosen coordinate cell in the secondary header. -/
  chosen : reg 22 = l.header+5
  /-- Unit increment. -/
  one : reg 25 = 1
  /-- Symbol alphabet size. -/
  d : reg 28 = l.d
  /-- Dense loop bound. -/
  count : reg 29 = l.entries
  /-- Row array base. -/
  dense : reg 30 = l.dense
  /-- Total array base. -/
  totals : reg 31 = l.totals
  /-- Direction count. -/
  a : reg 32 = l.a
  /-- Square symbol-row count. -/
  rows : reg 33 = l.d*l.d
  /-- Largest legal entry. -/
  cap : reg 34 = l.cap

/-- The exact registers and prefix memory reached by the traversal. -/
structure State (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  /-- Fixed loop data. -/
  fixed : Static l z.reg
  /-- Current dense entry. -/
  cursor : z.reg 23 = k
  /-- Actual compact-stream pointer. -/
  compact : z.reg 24 = l.start k
  /-- Width of the active row word. -/
  bits : z.reg 41 = l.rw
  /-- Exclusive bound on the active word. -/
  bound : z.reg 42 = l.cap+1
  /-- Image after the first dense entries. -/
  memory : z.mem = l.image old k

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderSpelling
section
/-! # The compact physical spelling of the cube declaration

The coordinate is followed by one fixed-width word for each genuine unordered
pair and cut. Dense lower-triangle entries consume no bits. The field positions
in this spelling are those used by the native decoder on the actual copy of
the common header, immediately following the geometry profile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA RoutingISA.CubeLengths TeamContraction.JointHeader VPVNP.BurstRAM

variable {n d cap w : ℕ}

/-- The little-endian word of one genuine symbol-pair entry at a dense index. -/
def field (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : Physical.Code (cap+1) :=
  let p := (entryOrder d (n+1)).symm t
  f.2 (Sym2.mk p.1.1 p.1.2) p.2

/-- Bits emitted at one dense index, with an empty block below the diagonal. -/
def chunk (f : Broadcast n d cap) (t : Fin (d*d*(n+1))) : List Bool :=
  if upper d (n+1) t.val then List.ofFn (field f t) else []

/-- The concatenation of the first `k` row-major entry chunks. -/
def rowBits (f : Broadcast n d cap) : ℕ → List Bool
  | 0 => []
  | k+1 => rowBits f k ++ if hk : k < d*d*(n+1) then chunk f ⟨k,hk⟩ else []

/-- Compact bit spelling of one raw cube broadcast. -/
def spelling (f : Broadcast n d cap) : List Bool :=
  List.ofFn f.1 ++ rowBits f (d*d*(n+1))

/-- The prefix bit length counts exactly the genuine upper-triangle fields. -/
theorem length_rowBits (f : Broadcast n d cap) (k : ℕ) (hk : k ≤ d*d*(n+1)) :
    (rowBits f k).length = fieldsBefore d (n+1) k * Nat.clog 2 (cap+1) := by
  induction k with
  | zero => simp [rowBits, fieldsBefore]
  | succ k ih =>
    have hlt : k < d*d*(n+1) := hk
    by_cases h : upper d (n+1) k <;> simp [rowBits,hlt,chunk,h,ih hlt.le,fieldsBefore,Nat.add_mul]

private theorem earlier {f : Broadcast n d cap} {k l : ℕ} (hkl : k ≤ l) {m : Memory w} {base : ℕ}
    (h : FlatAt m base (rowBits f l)) : FlatAt m base (rowBits f k) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih h.left

private theorem ofFn_bit (hw : 0 < w) {m : Memory w} {source len : ℕ} {bits : Fin len → Bool}
    (h : FlatAt m source (List.ofFn bits)) (j : Fin len) :
    readings m (source+j.val) = (bits j).toNat := by
  have e := h ⟨j.val,by simp⟩
  change (m _).val = _
  rw [show m (source+j.val) = DiagonalResidueRAM.word w (bits j).toNat by simpa using e]
  exact DiagonalResidueRAM.word_val w _ ((Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hw.ne'))

/-- Actual copied physical bits of the leading coordinate field. -/
theorem coordinate_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (j : Fin (Nat.clog 2 (n+1))) :
    readings m (source+j.val) = (f.1 j).toNat :=
  ofFn_bit hw h.left j

/-- Actual copied physical bits of a row field, read by the native cursor. -/
theorem row_bits (hw : 0 < w) {f : Broadcast n d cap} {m : Memory w} {source : ℕ}
    (h : FlatAt m source (spelling f)) (t : Fin (d*d*(n+1))) (hu : upper d (n+1) t.val)
    (j : Fin (Nat.clog 2 (cap+1))) :
    readings m (fieldStart source d (n+1) (Nat.clog 2 (n+1)) (Nat.clog 2 (cap+1)) t.val+j.val) =
      (field f t j).toNat := by
  have hrows : FlatAt m (source+Nat.clog 2 (n+1)) (rowBits f (d*d*(n+1))) := by
    simpa only [List.length_ofFn] using (FlatAt.right (xs := List.ofFn f.1) (ys := rowBits f _) h)
  have hp := earlier (k := t.val+1) t.isLt hrows
  rw [rowBits, dite_eq_left t.isLt] at hp
  have hc := FlatAt.right hp
  simpa only [chunk,ite_eq_left hu,length_rowBits f t.val t.isLt.le,fieldStart] using ofFn_bit hw
    (show FlatAt m ((source+Nat.clog 2 (n+1))+(rowBits f t.val).length) (List.ofFn (field f t)) by
      simpa only [chunk,ite_eq_left hu] using hc) j

/-- The native unsigned decoder recovers exactly the corresponding raw code. -/
theorem read_bits {mem : ℕ → ℕ} {source limit : ℕ} {code : Physical.Code limit}
    (h : ∀ j, mem (source+j.val) = (code j).toNat) :
    (SelectorRead.decoded mem source (Nat.clog 2 limit)).val = readCode limit code := by
  have e : (fun j : Fin (Nat.clog 2 limit) => decide (mem (source+j.val) = 1)) = code := by
    funext j
    rw [h]
    cases code j <;> rfl
  simp only [SelectorRead.decoded,readCode,e]

/-- The dynamic bit decoder is reading the copied evaluation-mode header after
the geometry prefix and before the terminal subtotal fields. -/
theorem from_common_header {f : Broadcast n d cap} {m : Memory w} {base : ℕ} (geometry : List Bool)
    (claims : List (List Bool)) (extra : ℕ)
    (h : FlatAt m base (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    FlatAt m (base+1+geometry.length) (spelling f) := by
  have h₁ := FlatAt.left (xs := TeamContraction.JointHeader.spelling (geometry++spelling f) claims) h
  have h₂ : FlatAt m (base+1) ((geometry++spelling f)++claims.flatten) :=
    FlatAt.right (xs := [true]) h₁
  exact h₂.left.right

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderSpellingCard
section
/-! # Completeness of the compact cube broadcast representation

Sorting an unordered symbol pair supplies one upper-triangle row. Thus
the compact stream has exactly one bit position per broadcast bit, and
all raw streams of its fixed length correspond bijectively to raw broadcasts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA RoutingISA.CubeLengths Physical Finset VPVNP.BurstRAM

variable {n d cap : ℕ}

/-- Dense indices in the upper triangle index exactly the unordered pairs
and all of their coordinate entries. -/
def upperEntries (d a : ℕ) : {k : Fin (d*d*a) // upper d a k.val} ≃ Sym2 (Fin d) × Fin a :=
  let group : {p : (Fin d × Fin d) × Fin a // p.1.1 ≤ p.1.2} ≃
      {st : Fin d × Fin d // st.1 ≤ st.2} × Fin a :=
    ⟨fun x => (⟨x.val.1,x.property⟩,x.val.2), fun x => ⟨(x.1.val,x.2),x.1.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  ((Equiv.subtypeEquiv (entryOrder d a).symm (fun k => upper_iff k)).trans group).trans
    (Sym2.sortEquiv.symm.prodCongr (Equiv.refl _))

private theorem fieldsBefore_sum (d a k : ℕ) :
    fieldsBefore d a k = ∑ j ∈ range k, if upper d a j then 1 else 0 := by
  induction k with
  | zero => simp [fieldsBefore]
  | succ k ih =>
    rw [fieldsBefore, sum_range_succ, ih]
    by_cases h : upper d a k <;> simp [h]

/-- There is one emitted field per cut for every unordered symbol pair, including diagonal pairs. -/
theorem fieldsBefore_last (d a : ℕ) :
    fieldsBefore d a (d*d*a) = Fintype.card (Sym2 (Fin d))*a := by
  rw [fieldsBefore_sum,← Fin.sum_univ_eq_sum_range]
  calc
    _ = (univ.filter fun k : Fin (d*d*a) => upper d a k.val).card := by simp
    _ = Fintype.card {k : Fin (d*d*a) // upper d a k.val} := (Fintype.card_subtype _).symm
    _ = _ := by simpa using Fintype.card_congr (upperEntries d a)

/-- Exact physical length, omitting unused square-table entries. -/
def length (n d cap : ℕ) : ℕ :=
  Nat.clog 2 (n+1) + Fintype.card (Sym2 (Fin d))*(n+1)*Nat.clog 2 (cap+1)

/-- Every raw broadcast uses the same physical length. -/
theorem spelling_length (f : Broadcast n d cap) : (spelling f).length = length n d cap := by
  simp [spelling,length,length_rowBits f _ le_rfl,fieldsBefore_last]

private theorem pack_flat (xs : List Bool) :
    TeamContraction.JointHeader.FlatAt (w := 1)
      (fun j => DiagonalResidueRAM.word 1 (xs[j]?.getD false).toNat) 0 xs := by
  intro i
  simp

/-- Equality of the compact input words recovers every raw bit of the original
broadcast, regardless of whether its encoded integers are in range. -/
theorem spelling_injective : Function.Injective (spelling (n := n) (d := d) (cap := cap)) := by
  intro f g eqn
  let m : Memory 1 := fun j => DiagonalResidueRAM.word 1 ((spelling f)[j]?.getD false).toNat
  have hf : TeamContraction.JointHeader.FlatAt m 0 (spelling f) := pack_flat _
  have hg : TeamContraction.JointHeader.FlatAt m 0 (spelling g) := eqn ▸ hf
  have bi : Function.Injective Bool.toNat := by decide
  apply Prod.ext
  · funext j
    exact bi (((coordinate_bits (by decide) hf j).symm).trans (coordinate_bits (by decide) hg j))
  · funext pair j bit
    let st := Sym2.sortEquiv pair
    let k := entryOrder d (n+1) (st.val,j)
    have hu : upper d (n+1) k.val := (upper_iff _).mpr (by simpa only [k,Equiv.symm_apply_apply] using st.property)
    have ef : field f k = f.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have eg : field g k = g.2 pair j := by
      simp only [field,k,Equiv.symm_apply_apply]
      rw [show Sym2.mk st.val.1 st.val.2 = pair from Sym2.sortEquiv.symm_apply_apply pair]
    have h := ((row_bits (by decide) hf k hu bit).symm).trans (row_bits (by decide) hg k hu bit)
    rw [ef,eg] at h
    exact bi h

/-- The compact spelling as a fixed-width physical Boolean bank. -/
def spellingWord (f : Broadcast n d cap) (j : Fin (length n d cap)) : Bool :=
  (spelling f)[j.val]'(by simpa only [spelling_length] using j.isLt)

/-- Raw broadcasts and fixed-length header segments correspond in both directions.
Consequently the compact encoding introduces no additional guessed bits. -/
noncomputable def wordEquiv (n d cap : ℕ) : Broadcast n d cap ≃ (Fin (length n d cap) → Bool) := by
  let e := spellingWord (n := n) (d := d) (cap := cap)
  apply Equiv.ofBijective e
  apply (Fintype.bijective_iff_injective_and_card e).mpr
  constructor
  · intro f g he
    apply spelling_injective
    apply List.ext_getElem (by simp [spelling_length])
    intro i hi _
    exact congrFun he ⟨i, by simpa only [spelling_length] using hi⟩
  · classical
    have dom : Fintype.card (Broadcast n d cap) =
        2^(Nat.clog 2 (n+1)) * (2^(Nat.clog 2 (cap+1)*(n+1)*Fintype.card (Sym2 (Fin d)))) := by
      simp only [Broadcast,Physical.Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_bool,← pow_mul]
    have cod : Fintype.card (Fin (length n d cap) → Bool) = 2^(length n d cap) := by simp
    rw [dom,cod,length,pow_add]
    congr 2
    ac_rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeStep
section
/-! # Exact native upper-field and padding iterations of the public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

private def core (j : Reg) : Prop := j=20 ∨ j=21 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=29 ∨
  j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34

private theorem staticKeep {l : Layout} {r t : Reg → ℕ} (old : Static l r)
    (keep : ∀ j, core j → t j = r j) : Static l t := by
  obtain ⟨a,b,c,d,e,f,g,h,i,k,p⟩ := old
  exact ⟨(keep 20 (by simp [core])).trans a,(keep 21 (by simp [core])).trans b,
    (keep 22 (by simp [core])).trans c,(keep 25 (by simp [core])).trans d,
    (keep 28 (by simp [core])).trans e,(keep 29 (by simp [core])).trans f,
    (keep 30 (by simp [core])).trans g,(keep 31 (by simp [core])).trans h,
    (keep 32 (by simp [core])).trans i,(keep 33 (by simp [core])).trans k,
    (keep 34 (by simp [core])).trans p⟩

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Registers ready to store the next dense value; the compact cursor already
points at the following actual field. -/
private structure WriteState (l : Layout) (old : ℕ → ℕ) (k : ℕ) (z : NatState) : Prop where
  fixed : Static l z.reg
  cursor : z.reg 23 = k
  compact : z.reg 24 = l.start (k+1)
  bits : z.reg 41 = l.rw
  bound : z.reg 42 = l.cap+1
  value : z.reg 43 = l.value old k
  memory : z.mem = l.image old k

private theorem classify_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    BoundedRun pub mac classify s m classify.slots (fun z => State l old k z ∧
      z.reg 36 = k/l.a/l.d ∧ z.reg 37 = k/l.a%l.d) := by
  have hd : 0 < l.d := by
    by_contra! zero
    have eq : l.d = 0 := by omega
    simp [Layout.entries,eq] at hk
  have c : readings s 23 = k := hs.cursor
  have a : readings s 32 = l.a := hs.fixed.a
  have d : readings s 28 = l.d := hs.fixed.d
  have safe : classify.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [classify,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,
      a,d,hd,room.dimension]
  obtain ⟨es,t,r,cost,eq⟩ := classify.runReadOnly pub mac m s safe
  have keep (j : Reg) (ne : j ≠ 35 ∧ j ≠ 36 ∧ j ≠ 37) : readings t j = readings s j := by
    simpa [classify,Code.block,Code.evalNat,ne.1,ne.2.1,ne.2.2] using congrFun eq j
  have low (j : Reg) (h : core j) : readings t j = readings s j := by
    apply keep
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨es,t,m,r,cost,⟨staticKeep hs.fixed low,(keep 23 (by decide)).trans hs.cursor,
    (keep 24 (by decide)).trans hs.compact,(keep 41 (by decide)).trans hs.bits,
    (keep 42 (by decide)).trans hs.bound,hs.memory⟩,?_,?_⟩
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 36
  · simpa (config := {decide := true}) [classify,Code.block,Code.evalNat,addressOp,a,d,c,NatState.ofWords] using congrFun eq 37

private theorem write_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : WriteState l old k (.ofWords s m)) :
    BoundedRun pub mac writeValue s m writeValue.slots (State l old (k+1)) := by
  let z := NatState.ofWords s m
  have h23 : z.reg 23 = k := hs.cursor
  have h30 : z.reg 30 = l.dense := hs.fixed.dense
  have h25 : z.reg 25 = 1 := hs.fixed.one
  have a : l.dense+k < 2^w := by have := room.denseEnd; omega
  have i : k+1 < 2^w := by have := room.count; omega
  have safe : writeValue.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [writeValue,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,
      addressOpFits,h23,h25,h30,i,a]
  apply (writeValue.runFixed pub mac s m safe).mono le_rfl
  intro t ht
  rw [ht]
  change State l old (k+1) (writeValue.fixedEval (readings pub) z)
  have kept (j : Reg) (hj : j ≠ 23 ∧ j ≠ 27) : (writeValue.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [writeValue,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2]
  have low (j : Reg) (hj : core j) := kept j (by rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have h43 : z.reg 43 = l.value old k := hs.value
  have hm : z.mem = l.image old k := hs.memory
  refine ⟨staticKeep hs.fixed low,?_,(kept 24 (by decide)).trans hs.compact,
    (kept 41 (by decide)).trans hs.bits,(kept 42 (by decide)).trans hs.bound,?_⟩
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h25]
  · simp (config := {decide := true}) [writeValue,Code.block,Code.fixedEval,Code.evalNat,addressOp,h23,h30,h43,hm,l.image_step]

theorem branch {x y : Reg} {yes no : Code} {s : Bank w} {m : Memory w} {T : ℕ} {ok : Prop} {P : NatState → Prop}
    (checked : TestRun pub mac (if s x < s y then yes else no) s m T ok P) :
    TestRun pub mac (.ifLt x y yes no) s m (T+1) ok P := by
  refine ⟨fun good => ?_,?_⟩
  · obtain ⟨es,t,mt,r,cost,post⟩ := checked.complete good
    exact ⟨_,t,mt,.ifLt r,show 1+traceCost es ≤ T+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt sub => exact checked.sound sub

/-- A uniform physical allowance for one dense entry. It bounds both a zero
write to a padding row and a genuine binary field read. -/
def entryCost (rw : ℕ) := classify.slots + (Cube.SelectorRead.init.slots+rw*(Cube.SelectorRead.step.slots+1)+
  1+(requireLt 43 42).slots+1+1) + writeValue.slots

private theorem choose_run (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m))
    (low : readings s 36 = k/l.a/l.d) (high : readings s 37 = k/l.a%l.d) :
    TestRun pub mac fieldValue s m
      (Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots+1+1)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)) (WriteState l old k) := by
  let readCost := Cube.SelectorRead.init.slots+l.rw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots
  have cond : s 37 < s 36 ↔ ¬upper l.d l.a k := by
    change readings s 37 < readings s 36 ↔ ¬_ ≤ _
    rw [high,low]; omega
  change TestRun pub mac (.ifLt 37 36 (.constant 43 0) (.seq reader (.binary .add 24 24 21))) s m
    (readCost+1+1) _ _
  apply branch
  by_cases h : upper l.d l.a k
  · rw [ite_eq_right (fun g => cond.mp g h)]
    have lo : l.source ≤ l.start k := by dsimp [Layout.start,fieldStart]; omega
    have finish : l.start k+l.rw ≤ l.start l.entries := by
      simpa only [l.start_succ k,ite_eq_left h] using l.start_mono (show k+1 ≤ l.entries from hk)
    have roomRead : l.start k+l.rw ≤ 2^w := finish.trans room.stream.le
    have hm : readings m = l.image old k := hs.memory
    have same (j : ℕ) (hj : j < l.rw) : readings m (l.start k+j) = old (l.start k+j) := by
      rw [hm]
      apply room.input old hk.le <;> omega
    have ⟨value,valid⟩ := decoded_congr (readings m) old (l.start k) l.rw (l.cap+1) same
    have rd := reader_run (pub := pub) (mac := mac) s m (l.start k) l.rw (l.cap+1)
      hs.compact hs.bits hs.bound room.small room.rowWidth roomRead
    have bump (t : Bank w) (mt : Memory w) (hr : (NatState.ofWords t mt).mem = readings m ∧
        (NatState.ofWords t mt).reg 43 = (decoded (readings m) (l.start k) l.rw).val ∧
        ∀ j, ¬Scratch j → (NatState.ofWords t mt).reg j = readings s j) :
        TestRun pub mac (.binary .add 24 24 21) t mt 1 True (WriteState l old k) := by
      have keep (j : Reg) (hj : ¬Scratch j) : readings t j = readings s j := hr.2.2 j hj
      have ht24 : readings t 24 = l.start k := (keep 24 (by simp [Scratch])).trans hs.compact
      have ht21 : readings t 21 = l.rw := (keep 21 (by simp [Scratch])).trans hs.fixed.rw
      let c := Code.binary .add 24 24 21
      have safe : c.safeReadOnly w (readings pub) (readings mt) (readings t) := by
        change readings t 24 + readings t 21 < 2^w; rw [ht24,ht21]; exact finish.trans_lt room.stream
      obtain ⟨es,u,r,cost,eq⟩ := c.runReadOnly pub mac mt t safe
      have untouched (j : Reg) (hj : j ≠ 24) : readings u j = readings t j := by simpa [c,Code.evalNat,hj] using congrFun eq j
      have stable (j : Reg) (hj : core j) : readings u j = readings s j := by
        rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact (untouched _ (by decide)).trans (keep _ (by simp [Scratch]))
      have hs43 : readings t 43 = (decoded old (l.start k) l.rw).val := hr.2.1.trans (congrArg Fin.val value)
      have run : BoundedRun pub mac c t mt 1 (WriteState l old k) := by
        refine ⟨es,u,mt,r,cost,staticKeep hs.fixed stable,
          (untouched 23 (by decide)).trans ((keep 23 (by simp [Scratch])).trans hs.cursor),?_,
          (untouched 41 (by decide)).trans ((keep 41 (by simp [Scratch])).trans hs.bits),
          (untouched 42 (by decide)).trans ((keep 42 (by simp [Scratch])).trans hs.bound),?_,hr.1.trans hm⟩
        · simpa [NatState.ofWords,c,Code.evalNat,addressOp,ht24,ht21,l.start_succ,h] using congrFun eq 24
        · simpa only [Layout.value,ite_eq_left h,NatState.ofWords] using (untouched 43 (by decide)).trans hs43
      exact run.asTest rfl
    apply (rd.seq bump).mono le_rfl ?_ (fun _ hp => hp)
    simp only [and_true,h,true_implies,valid]
  · rw [ite_eq_left (cond.mpr h)]
    let c := Code.constant 43 0
    obtain ⟨es,t,r,cost,eq⟩ := c.runReadOnly pub mac m s (show (0 : Word 8).val < 2^w from Nat.two_pow_pos _)
    have keep (j : Reg) (hj : j ≠ 43) : readings t j = readings s j := by simpa [c,Code.evalNat,hj] using congrFun eq j
    have core' (j : Reg) (hj : core j) : readings t j = readings s j := by
      rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact keep _ (by decide)
    have run : BoundedRun pub mac c s m 1 (WriteState l old k) := by
      refine ⟨es,t,m,r,cost,staticKeep hs.fixed core',(keep 23 (by decide)).trans hs.cursor,
        ?_,(keep 41 (by decide)).trans hs.bits,(keep 42 (by decide)).trans hs.bound,?_,hs.memory⟩
      · simpa only [l.start_succ k,ite_eq_right h,Nat.add_zero,NatState.ofWords] using (keep 24 (by decide)).trans hs.compact
      · simpa [c,Code.evalNat,Layout.value,h,NatState.ofWords] using congrFun eq 43
    exact (run.asTest rfl).mono (by omega) (by simp [h]) (fun _ hp => hp)

/-- Every returning dense iteration consumes exactly the prescribed input bits and
stores the prescribed value; malformed upper fields have no returning path. -/
theorem step_test (l : Layout) (old : ℕ → ℕ) (k : ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hk : k < l.entries) (hs : State l old k (.ofWords s m)) :
    TestRun pub mac step s m (entryCost l.rw)
      (upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1))
      (State l old (k+1)) := by
  have first := (classify_run (pub := pub) (mac := mac) l old k s m room hk hs).asTest (by decide)
  apply (first.seq fun t mt hp => (choose_run l old k t mt room hk hp.1 hp.2.1 hp.2.2).seq
    (fun u mu hz => (write_run l old k u mu room hk hz).asTest (by decide))).mono
  · simp [entryCost,Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeFrame
section
/-! # Installing the compact decoder from the actual primary and secondary frames -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits

/-- Meaning of the static words read by the compact header program. The source
starts one word past the branch bit and the specified number of epoch bits. -/
structure AtFrame (l : Layout) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Frame 63 supplies the secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Frame 59 supplies the grouping alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Actual common-header bit location after the epoch words. -/
  source : frameField pub mem 25 + 1 + mem (l.header+9) = l.source
  /-- Static claimed table base. -/
  dense : mem (l.header+1) = l.dense
  /-- Static dense table length. -/
  entries : mem (l.header+2) = l.entries
  /-- Static totals table base. -/
  totals : mem (l.header+3) = l.totals
  /-- Direction count. -/
  dimension : mem (l.header+4) = l.a
  /-- Width of the coordinate field. -/
  cw : mem (l.header+10) = l.cw
  /-- Width of each subtotal field. -/
  rw : mem (l.header+11) = l.rw
  /-- Public cap of every subtotal. -/
  cap : mem (l.header+12) = l.cap

/-- State at the first coordinate bit, before any external header field is decoded. -/
structure Initial (l : Layout) (old : ℕ → ℕ) (z : NatState) : Prop where
  /-- All persistent dimensions and pointers are loaded from the physical frames. -/
  fixed : Static l z.reg
  /-- Initially no dense field is processed. -/
  cursor : z.reg 23 = 0
  /-- Source points at the first coordinate bit. -/
  source : z.reg 24 = l.source
  /-- The reader is set to the exact coordinate field width. -/
  width : z.reg 41 = l.cw
  /-- Coordinate limit is the physical direction count. -/
  bound : z.reg 42 = l.a
  /-- Setup reads only the physical memory. -/
  memory : z.mem = old

private theorem primarySafe {w : ℕ} (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (reg : Reg → ℕ)
    (h : p 0+f.val < 2^w) : (readFrame d 62 63 f).safeReadOnly w p m reg := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,h]
  omega

/-- Actual frame traversal leaves a fully initialized coordinate decoder and public
column-aggregation registers. The shared memory is retained byte for byte. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (frame : AtFrame l (readings pub) (readings m)) (room : Fits l w)
    (primary : readings pub 0 + 63 < 2^w) (header : l.header+12 < 2^w) :
    BoundedRun pub mac setup s m setup.slots (Initial l (readings m)) := by
  let p := readings pub
  let mem := readings m
  let reg := readings s
  have pr (d : Reg) (f : Word 8) (hf : f.val ≤ 63) (t : Reg → ℕ) :=
    primarySafe (w := w) d f p mem t (by change readings pub 0+_ < _; omega)
  have sec (d : Reg) (f : Word 8) (hf : f.val ≤ 12) (t : Reg → ℕ) :=
    CubeLengths.fieldSafe d f p mem t primary (by change frameField (readings pub) (readings m) 63+f.val < _
                                                  rw [frame.header]; omega)
  have p59 := pr 28 59 (by decide)
  have p63 := pr 22 63 (by decide)
  have p25 := pr 24 25 (by decide)
  have f2 := sec 29 2 (by decide)
  have f1 := sec 30 1 (by decide)
  have f3 := sec 31 3 (by decide)
  have f4 := sec 32 4 (by decide)
  have f12 := sec 34 12 (by decide)
  have f10 := sec 20 10 (by decide)
  have f11 := sec 21 11 (by decide)
  have f9 := sec 62 9 (by decide)
  obtain ⟨ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap⟩ := frame
  change frameField p mem 63 = l.header at ptr
  change frameField p mem 59 = l.d at alphabet
  change frameField p mem 25 + 1 + mem (l.header+9) = l.source at source
  change mem (l.header+1) = l.dense at dense
  change mem (l.header+2) = l.entries at entries
  change mem (l.header+3) = l.totals at totals
  change mem (l.header+4) = l.a at a
  change mem (l.header+10) = l.cw at cw
  change mem (l.header+11) = l.rw at rw
  change mem (l.header+12) = l.cap at cap
  have lo : l.source ≤ l.start l.entries := by dsimp [Layout.start,fieldStart]; omega
  have sourceFit : l.source < 2^w := lo.trans_lt room.stream
  have start1 : frameField p mem 25 + 1 < 2^w := by omega
  have square : l.d*l.d < 2^w :=
    (Nat.le_mul_of_pos_right (l.d*l.d) room.dimension).trans_lt room.count
  have five : 5 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have head5 : l.header+5 < 2^w := room.coordinate
  have safe : setup.safeReadOnly w p mem reg := by
    simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,p59,p63,p25,f2,f1,f3,f4,f12,f10,f11,f9,
      CubeLengths.fieldValue,readFrameFixed,Code.evalNat,addressOpFits,addressOp,alphabet,ptr,source,sourceFit,start1,square,five,one,head5]
  obtain ⟨es,t,r,cost,eq⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,m,r,cost,?_⟩
  change Initial l mem ⟨readings t,mem⟩
  rw [eq]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,rfl⟩ <;>
    simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,CubeLengths.fieldValue,addressOp,
      ptr,alphabet,source,dense,entries,totals,a,cw,rw,cap,p,mem]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecode
section
/-! # The complete native common-header declaration decoder

The program reads the coordinate and the packed upper-triangular words, writes
the full claimed table, and computes the ordinary column sums in a separate
array. Its success predicate checks every source word in its actual bit range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open VPVNP.BurstRAM Cube.DeclarationBits Cube.SelectorRead Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem begin_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m))
    (rank : readings s 43 = (decoded old l.source l.cw).val) :
    BoundedRun pub mac beginRows s m beginRows.slots (State l old 0) := by
  let z := NatState.ofWords s m
  have v20 : z.reg 20 = l.cw := hs.fixed.cw
  have v21 : z.reg 21 = l.rw := hs.fixed.rw
  have v22 : z.reg 22 = l.header+5 := hs.fixed.chosen
  have v23 : z.reg 23 = 0 := hs.cursor
  have v24 : z.reg 24 = l.source := hs.source
  have v25 : z.reg 25 = 1 := hs.fixed.one
  have v34 : z.reg 34 = l.cap := hs.fixed.cap
  have v43 : z.reg 43 = (decoded old l.source l.cw).val := rank
  have hm : z.mem = old := hs.memory
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have small : l.source+l.cw < 2^w := end0 ▸ (l.start_mono (Nat.zero_le _)).trans_lt room.stream
  have safe : beginRows.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [beginRows,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,v20,v24,v25,v34,small,room.bound]
  apply (beginRows.runFixed pub mac s m safe).mono le_rfl
  rintro t ht
  rw [ht]
  change State l old 0 (beginRows.fixedEval (readings pub) z)
  have keep (j : Reg) (hj : j ≠ 24 ∧ j ≠ 41 ∧ j ≠ 42) :
      (beginRows.fixedEval (readings pub) z).reg j = z.reg j := by
    simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,hj.1,hj.2.1,hj.2.2]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨(keep 20 (by decide)).trans a,(keep 21 (by decide)).trans b,(keep 22 (by decide)).trans c,
    (keep 25 (by decide)).trans d,(keep 28 (by decide)).trans e,(keep 29 (by decide)).trans f,
    (keep 30 (by decide)).trans g,(keep 31 (by decide)).trans h,(keep 32 (by decide)).trans i,
    (keep 33 (by decide)).trans j,(keep 34 (by decide)).trans k⟩,(keep 23 (by decide)).trans v23,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v24,v20,end0]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,v21]
  · simp (config := {decide := true}) [beginRows,Code.block,Code.fixedEval,Code.evalNat,addressOp,v25,v34]
  · funext x
    by_cases hx : x = l.header+5 <;>
      simp [beginRows,Code.block,Code.fixedEval,Code.evalNat,Layout.image,v22,v43,hm,hx]

private theorem coordinate_run (l : Layout) (old : ℕ → ℕ) (s : Bank w) (m : Memory w)
    (room : Fits l w) (hs : Initial l old (.ofWords s m)) :
    TestRun pub mac reader s m (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+(requireLt 43 42).slots)
      (Cube.SelectorRead.Valid old l.source l.cw l.a)
      (fun z => Initial l old z ∧ z.reg 43 = (decoded old l.source l.cw).val) := by
  have end0 : l.source+l.cw = l.start 0 := by simp [Layout.start,fieldStart,fieldsBefore]
  have fit := (end0 ▸ (l.start_mono (Nat.zero_le _)).trans room.stream.le : l.source+l.cw ≤ 2^w)
  have hm : readings m = old := hs.memory
  apply (reader_run (pub := pub) (mac := mac) s m l.source l.cw l.a hs.source hs.width hs.bound
    room.small room.coordWidth fit).mono le_rfl (by rw [hm]) ?_
  rintro z ⟨mem,rank,keep⟩
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := hs.fixed
  refine ⟨⟨⟨(keep 20 (by simp [Scratch])).trans a,(keep 21 (by simp [Scratch])).trans b,
    (keep 22 (by simp [Scratch])).trans c,(keep 25 (by simp [Scratch])).trans d,(keep 28 (by simp [Scratch])).trans e,
    (keep 29 (by simp [Scratch])).trans f,(keep 30 (by simp [Scratch])).trans g,(keep 31 (by simp [Scratch])).trans h,
    (keep 32 (by simp [Scratch])).trans i,(keep 33 (by simp [Scratch])).trans j,(keep 34 (by simp [Scratch])).trans k⟩,
    (keep 23 (by simp [Scratch])).trans hs.cursor,(keep 24 (by simp [Scratch])).trans hs.source,
    (keep 41 (by simp [Scratch])).trans hs.width,(keep 42 (by simp [Scratch])).trans hs.bound,
    mem.trans hm⟩,hm ▸ rank⟩

/-- Cost of the coordinate reader and every entry in the rectangular scan. -/
def cost (l : Layout) := setup.slots + (Cube.SelectorRead.init.slots+l.cw*(Cube.SelectorRead.step.slots+1)+1+
  (requireLt 43 42).slots + (beginRows.slots + (l.entries*(entryCost l.rw+1)+1)))

/-- Exact native decoding of every compact field, including rejection of spare
binary codes. The declared table and coordinate are the only changed words. -/
theorem decode_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w) :
    TestRun pub mac decode s m (cost l) (Valid l (readings m)) (State l (readings m) l.entries) := by
  let old := readings m
  let first := (setup_run pub mac s m l frame room primary header).asTest (by decide)
  let good k := upper l.d l.a k → Cube.SelectorRead.Valid old (l.start k) l.rw (l.cap+1)
  have loop (t : Bank w) (mt : Memory w) (hs : State l old 0 (.ofWords t mt)) :=
    test_counted_loop (pub := pub) (macros := mac) 23 29 step l.entries (fun _ => entryCost l.rw) good (State l old)
      (fun _ _ hz => ⟨hz.cursor,hz.fixed.count⟩)
      (fun k hk u mu hz => step_test l old k u mu room hk hz) 0 (Nat.zero_le _) t mt hs
  apply (first.seq fun t mt hz => (coordinate_run l old t mt room hz).seq fun u mu hp =>
    ((begin_run l old u mu room hp.1 hp.2).asTest (by decide)).seq loop).mono
  · simp [cost]
  · simp [Valid,good,old]
  · exact fun _ hp => hp

/-- Compact decoding followed by the genuine column-total materialization pass. -/
def program : Code := .seq decode HeaderTotals.program

/-- Complete output image of the decoded coordinate, dense claim, and derived totals. -/
def Layout.finalImage (l : Layout) (mem : ℕ → ℕ) :=
  HeaderTotals.image (l.image mem l.entries) l.dense l.totals l.a (l.d*l.d) l.a

/-- The whole decoder including totals returns exactly on valid compact words. It
computes every total in native word operations, bounded by the public cap. -/
theorem program_run (l : Layout) (s : Bank w) (m : Memory w) (room : Fits l w)
    (frame : AtFrame l (readings pub) (readings m)) (primary : readings pub 0+63 < 2^w) (header : l.header+12 < 2^w)
    (totalsRoom : l.totals+l.a ≤ 2^w) (different : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense)
    (sumRoom : l.d*l.d*l.cap < 2^w) :
    TestRun pub mac program s m (cost l + HeaderTotals.cost l.a (l.d*l.d)) (Valid l (readings m))
      (fun z => z.mem = l.finalImage (readings m)) := by
  let old := readings m
  have dec := decode_run (pub := pub) (mac := mac) l s m room frame primary header
  have strengthened : TestRun pub mac decode s m (cost l) (Valid l old)
      (fun z => State l old l.entries z ∧ Valid l old) := by
    exact ⟨fun ok => (dec.complete ok).mono le_rfl (fun _ hp => ⟨hp,ok⟩),
      fun r => ⟨(dec.sound r).1,(dec.sound r).2,(dec.sound r).1⟩⟩
  apply (strengthened.seq (b := HeaderTotals.program) (cb := HeaderTotals.cost l.a (l.d*l.d))
    (ob := True) (Q := fun z => z.mem = l.finalImage old) ?_).mono le_rfl (by simp [old]) (fun _ hp => hp)
  rintro t mt ⟨hs,valid⟩
  have hm : readings mt = l.image old l.entries := hs.memory
  have bounded (j : ℕ) (hj : j < l.a) (k : ℕ) (hk : k < l.d*l.d) :
      readings mt (l.dense+k*l.a+j) ≤ l.cap := by
    have key : k*l.a+j < l.entries := by
      calc _ < (k+1)*l.a := by rw [Nat.add_mul]; omega
           _ ≤ _ := Nat.mul_le_mul_right _ hk
    rw [hm]
    have inside : l.dense ≤ l.dense+k*l.a+j ∧ l.dense+k*l.a+j < l.dense+l.entries := by omega
    simp only [Layout.image,ite_eq_left inside,show l.dense+k*l.a+j-l.dense = k*l.a+j by omega,Layout.value]
    split
    · exact Nat.le_of_lt_succ ((valid.2 _ key ‹_›).2)
    · exact Nat.zero_le _
  apply ((HeaderTotals.run pub mac t mt l.dense l.totals l.a (l.d*l.d) l.cap hs.fixed.dense hs.fixed.totals
    hs.fixed.a hs.fixed.rows (by have := room.small; omega) room.denseEnd totalsRoom different sumRoom bounded).asTest (by decide)).mono
    le_rfl Iff.rfl
  intro z hz
  simpa only [hm,Layout.finalImage] using hz

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeReadout
section
/-! # Individual words returned by the native declaration decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderDecode

open Cube.SelectorRead Finset

/-- A visited dense entry is exactly its decoded upper value or lower zero. -/
theorem Layout.imageEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries) :
    l.image old l.entries (l.dense+k) = l.value old k := by
  simp [Layout.image,hk]

/-- The compact decoder stores the precise coordinate word at the secondary
header's fifth offset. -/
theorem Layout.finalCoordinate (l : Layout) (old : ℕ → ℕ)
    (dense : l.header+5 < l.dense ∨ l.dense+l.entries ≤ l.header+5)
    (totals : l.header+5 < l.totals ∨ l.totals+l.a ≤ l.header+5) :
    l.finalImage old (l.header+5) = (decoded old l.source l.cw).val := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ l.header+5 ∧ l.header+5 < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ l.header+5 ∧ l.header+5 < l.dense+l.entries) by omega),ite_true]

/-- The subsequent column pass preserves each decoded dense word. -/
theorem Layout.finalEntry (l : Layout) (old : ℕ → ℕ) {k : ℕ} (hk : k < l.entries)
    (separate : l.dense+l.entries ≤ l.totals ∨ l.totals+l.a ≤ l.dense) :
    l.finalImage old (l.dense+k) = l.value old k := by
  simp only [Layout.finalImage,HeaderTotals.image,
    ite_eq_right (show ¬(l.totals ≤ l.dense+k ∧ l.dense+k < l.totals+l.a) by omega),l.imageEntry old hk]

/-- Each public total is the exact natural sum of the dense decoded values in its column. -/
theorem Layout.finalTotal (l : Layout) (old : ℕ → ℕ) {j : ℕ} (hj : j < l.a) :
    l.finalImage old (l.totals+j) = ∑ k ∈ range (l.d*l.d), l.value old (k*l.a+j) := by
  simp only [Layout.finalImage,HeaderTotals.image,ite_eq_left (show l.totals ≤ l.totals+j ∧ l.totals+j < l.totals+l.a by omega),
    Nat.add_sub_cancel_left,HeaderTotals.sumAt]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [Nat.add_assoc]
  apply l.imageEntry
  calc k*l.a+j < (k+1)*l.a := by rw [Nat.add_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right l.a hk

/-- Every word outside the coordinate cell, dense claimed rows, and totals is
preserved, including the actual-row table in a disjoint allocation. -/
theorem Layout.finalOutside (l : Layout) (old : ℕ → ℕ) {x : ℕ} (coordinate : x ≠ l.header+5)
    (dense : x < l.dense ∨ l.dense+l.entries ≤ x) (totals : x < l.totals ∨ l.totals+l.a ≤ x) :
    l.finalImage old x = old x := by
  simp only [Layout.finalImage,HeaderTotals.image,Layout.image,
    ite_eq_right (show ¬(l.totals ≤ x ∧ x < l.totals+l.a) by omega),
    ite_eq_right (show ¬(l.dense ≤ x ∧ x < l.dense+l.entries) by omega),ite_eq_right coordinate]

end RoutingISA.HeaderDecode

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderBroadcast
section
/-! # The native common-header decoder computes the physical cube broadcast

Each field value below is the formal little-endian value in the manuscript's
raw declaration. The bounds checked by the machine accept every passing raw
declaration. Dense claimed rows and every column total have their mathematical
values after the ordinary word program, including empty or zero-valued fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Instantiate the native layout with the fixed widths of the physical cube broadcast. -/
def layout (n d cap header source dense totals : ℕ) : HeaderDecode.Layout :=
  ⟨header,source,d,n+1,Nat.clog 2 (n+1),Nat.clog 2 (cap+1),cap,dense,totals⟩

/-- The source fields are binary, and the only additional native input tests
are the legal ranges for the grouping coordinate and for the actual row words. -/
theorem valid_iff {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d cap header source dense totals) (readings m) ↔
      readCode (n+1) f.1 < n+1 ∧ ∀ r j, readCode (cap+1) (f.2 r j) < cap+1 := by
  let l := layout n d cap header source dense totals
  have coord := read_bits (coordinate_bits hw hs)
  have check (k : Fin (d*d*(n+1))) (h : upper d (n+1) k.val) :
      SelectorRead.Valid (readings m) (l.start k.val) l.rw (cap+1) ↔ readCode (cap+1) (field f k) < cap+1 := by
    have digits := row_bits hw hs k h
    have hd := read_bits digits
    exact ⟨fun ok => hd ▸ ok.2, fun hr =>
      ⟨fun j hj => (digits ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)), hd.symm ▸ hr⟩⟩
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨coord ▸ hc.2, fun pair j => ?_⟩
    let st := Sym2.sortEquiv pair
    let k := CubeLengths.entryOrder d (n+1) (st.val,j)
    have h : upper d (n+1) k.val := (upper_iff _).mpr (by simpa [k] using st.property)
    have hh := (check k h).mp (hr k.val k.isLt h)
    simpa only [field,k,Equiv.symm_apply_apply,show Sym2.mk st.val.1 st.val.2 = pair from
      Sym2.sortEquiv.symm_apply_apply pair] using hh
  · rintro ⟨hc,hr⟩
    exact ⟨⟨fun j hj => (coordinate_bits hw hs ⟨j,hj⟩).trans_lt (Nat.lt_succ_of_le (Bool.toNat_le _)),
      coord.symm ▸ hc⟩, fun k hk h => (check ⟨k,hk⟩ h).mpr (hr _ _)⟩

/-- The row values of the decoder's actual shared-memory image agree with
all of the compact input words, with canonical zero padding below the diagonal. -/
theorem final_rows {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) :
    let l := layout n d cap header source dense totals
    CubeLengths.StoredRows (l.finalImage (readings m)) dense (fun r j => readCode _ (f.2 r j)) := by
  intro l a b j
  let k := CubeLengths.entryOrder d (n+1) ((a,b),j)
  change l.finalImage (readings m) (l.dense+k.val) = _
  rw [l.finalEntry (readings m) k.isLt apart]
  have hu : upper d (n+1) k.val ↔ a ≤ b := by simpa only [k,Equiv.symm_apply_apply] using upper_iff k
  by_cases hab : a ≤ b
  · have h := hu.mpr hab
    have he := read_bits (row_bits hw hs k h)
    change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_left h, ite_eq_left hab]
    simpa only [l,layout,HeaderDecode.Layout.start,field,k,Equiv.symm_apply_apply] using he
  · change (if upper d (n+1) k.val then _ else 0) = if a ≤ b then _ else _
    rw [ite_eq_right (mt hu.mp hab),ite_eq_right hab]

/-- The columns built by the word program are the genuine sums over unordered
physical row declarations, counted once even on the diagonal. -/
theorem final_totals {f : Broadcast n d cap} (header source dense totals : ℕ)
    (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f))
    (apart : dense+d*d*(n+1) ≤ totals ∨ totals+(n+1) ≤ dense) (j : Fin (n+1)) :
    let l := layout n d cap header source dense totals
    l.finalImage (readings m) (totals+j.val) = ∑ r, readCode _ (f.2 r j) := by
  intro l
  let z : CubeLengths.Layout := ⟨0,dense,l.entries,totals,n+1,0⟩
  have col := (final_rows header source dense totals hw hs apart).column_sum (l := z) rfl j
  change l.finalImage (readings m) (l.totals+j.val) = _
  rw [l.finalTotal (readings m) j.isLt,← col]
  apply Finset.sum_congr rfl
  intro k hk
  have lt : k*(n+1)+j.val < l.entries := by
    have h := Finset.mem_range.mp hk
    change k < d*d at h
    change k*(n+1)+j.val < (d*d)*(n+1)
    exact (Nat.add_lt_add_left j.isLt _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (n+1) h)
  exact (l.finalEntry (readings m) lt apart).symm

/-- A physically passing declaration always meets the native decoder's range
tests, because its entries are bounded by the actual column widths. -/
theorem valid_of_passing {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (f : Broadcast n d (declarationCap n d blocks B h s)) (hf : passesBroadcast B s select f)
    (header source dense totals : ℕ) (hw : 0 < w) {m : Memory w} (hs : FlatAt m source (spelling f)) :
    HeaderDecode.Valid (layout n d (declarationCap n d blocks B h s) header source dense totals) (readings m) := by
  apply (valid_iff header source dense totals hw hs).mpr
  obtain ⟨i,hi,hr⟩ := hf
  exact ⟨hi ▸ i.isLt,fun r j => Nat.lt_succ_of_le
    ((declared_entry_le B s select _ hr r j).trans (cutWidth_le_cap B s select j))⟩

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderBroadcastRun
section
/-! # Physical execution of the compact cube header parser

The mode bit, geometry profile, and previous saved common-header copy fix the
source addresses. On a physical broadcast segment the native decoder rejects
precisely the out-of-range fields. Every returned row and total is read from
the shared memory produced by the actual ordinary team instruction sequence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open Physical RoutingISA VPVNP.BurstRAM TeamContraction.JointHeader

variable {n d cap w : ℕ}

/-- Execute the parser on the actual copied common header. The native test
accepts exactly the legal raw coordinate and entry values, and its concrete
memory image supplies the physical declaration arrays and their sums. -/
theorem program_from_copy (f : Broadcast n d cap) (geometry : List Bool) (claims : List (List Bool))
    (extra header saved dense totals : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w)
    (copied : FlatAt m saved (TeamContraction.JointHeader.padded
      (TeamContraction.JointHeader.spelling (geometry++spelling f) claims) extra)) :
    let source := saved+1+geometry.length
    let l := layout n d cap header source dense totals
    0 < w → HeaderDecode.Fits l w → HeaderDecode.AtFrame l (readings pub) (readings m) →
      (pub 0).val+63 < 2^w → header+12 < 2^w → totals+(n+1) ≤ 2^w →
      (dense+l.entries ≤ totals ∨ totals+(n+1) ≤ dense) →
      (header+5 < totals ∨ totals+(n+1) ≤ header+5) → d*d*cap < 2^w →
      TestRun pub mac HeaderDecode.program r m (HeaderDecode.cost l + HeaderTotals.cost (n+1) (d*d))
        (readCode (n+1) f.1 < n+1 ∧ ∀ pair j, readCode (cap+1) (f.2 pair j) < cap+1)
        (fun z => z.mem = l.finalImage (readings m) ∧ z.mem (header+5) = readCode (n+1) f.1 ∧
          CubeLengths.StoredRows z.mem dense (fun pair j => readCode (cap+1) (f.2 pair j)) ∧
          ∀ j : Fin (n+1), z.mem (totals+j.val) = ∑ pair, readCode (cap+1) (f.2 pair j)) := by
  intro source l hw fit atFrame primary head dst apart different sum
  have raw : FlatAt m source (spelling f) := from_common_header geometry claims extra copied
  apply (HeaderDecode.program_run (mac := mac) l r m fit atFrame primary head dst apart sum).mono le_rfl
    (valid_iff header source dense totals hw raw)
  intro z image
  rw [image]
  exact ⟨rfl,(l.finalCoordinate _ fit.different different).trans (read_bits (coordinate_bits hw raw)),
    final_rows header source dense totals hw raw apart,final_totals header source dense totals hw raw apart⟩

/-- Only the paper's unique passing raw word can represent a successful cube
length declaration. Conversely that word gives a successful length declaration. -/
theorem word_passes_iff {blocks B K h s : ℕ} (select : Packet n d blocks → Selector n K h)
    (raw : Fin (length n d (declarationCap n d blocks B h s)) → Bool) :
    passesBroadcast B s select ((wordEquiv n d _).symm raw) ↔
      raw = spellingWord (broadcast B s select) := by
  rw [passesBroadcast_iff,Equiv.symm_apply_eq]
  rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterLayout
section
/-! # The scatter layout for an owned side of a physical cube packet

At each reserved endpoint the team guesses just the bits of its own demands.
A directed supply crossing the cut is copied from the shared group-pair list,
and a supply inside the group is guessed just once for both incident vertices.
Only positions below the selected edge width are used. The fixed table for a
selector, grouping coordinate and forced corner bit is independent of the input size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM

variable {n b h K s : ℕ}

/-- Addressed positions of the two rectangles following a packet selector. -/
abbrev BodySlot (n b h s : ℕ) := (Ends n × Fin (h*b)) ⊕ (Edge (n+1) × Fin (h*s))

/-- Width of the demand and supply rectangles. -/
def bodyWidth (n b h s : ℕ) := Fintype.card (Ends n)*(h*b)+Fintype.card (Edge (n+1))*(h*s)

/-- Consecutive rectangle addresses following the selector use the native edge and end orders. -/
def bodyOrder (n b h s : ℕ) : BodySlot n b h s ≃ Fin (bodyWidth n b h s) :=
  (Equiv.sumCongr (((endOrder n).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
    (((edgeOrder (n+1)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv

/-- An end's rectangular index agrees with the public bank offset. -/
theorem bodyOrder_end (e : Ends n) (j : Fin (h*b)) :
    selectorWidth n K h+(bodyOrder n b h s (.inl (e,j))).val = demandOffset n b h K e j := by
  change selectorWidth n K h+(j.val+(h*b)*(endOrder n e).val) = _+_*_+_
  ring

/-- A supply's reserved slot agrees with the table lookup's edge address. -/
theorem bodyOrder_supply (e : Edge (n+1)) (j : Fin (h*s)) :
    selectorWidth n K h+(bodyOrder n b h s (.inr (e,j))).val = supplyOffset n b h K s e j.val := by
  change selectorWidth n K h+(Fintype.card (Ends n)*(h*b)+(j.val+(h*s)*(edgeOrder (n+1) e).val)) = (_+_)+_*_+_
  ring

/-- The shared selector prefix uses the little-endian order expected by the lookup. -/
def selectorPositions (u : Selector n K h) : List Position :=
  List.ofFn fun j : Fin (selectorWidth n K h) => Position.selector
    (VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)

/-- Placement and input bit of a single position of the two rectangles. -/
def ownedPosition (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    BodySlot n b h s → Position
  | .inl (e,j) =>
    if finTwoEquiv ((if e.2 then stop e.1 else start e.1) i) = bit
    then .localBit (x e j) else .unused
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) u.2 e then
      if e.2 = i then .crossing (z e ⟨j.val,hj⟩)
      else if finTwoEquiv (e.1 i) = bit then .localBit (z e ⟨j.val,hj⟩) else .unused
    else .unused

/-- The expected routed or private source at every bank offset after the selector. -/
def bodyPositions (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    List Position := List.ofFn fun j => ownedPosition u i bit x z ((bodyOrder n b h s).symm j)

/-- The fixed source modes depend on the decoded selector and chosen group only. -/
def bodyModes (b s : ℕ) (u : Selector n K h) (i : Fin (n+1)) (bit : Bool) : List Mode :=
  (bodyPositions (b := b) (s := s) u i bit (fun _ _ => false) (fun _ _ => false)).map
    (fun p => p.digit.mode)

/-- The mode table physically inserted in the instruction program applies to all assignments. -/
theorem bodyModes_eq (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).map (fun p => p.digit.mode) = bodyModes b s u i bit := by
  simp only [bodyModes,bodyPositions,List.map_ofFn,Function.comp_def]
  congr 1
  funext j
  cases (bodyOrder n b h s).symm j with
  | inl q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,k⟩; simp only [ownedPosition]; split_ifs <;> rfl

/-- The scatter creates all and only the data required to look up an owned vertex. -/
theorem image_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w) (u : Selector n K h)
    (i : Fin (n+1)) (bit : Bool) (v : Vertex (n+1)) (hv : finTwoEquiv (v i) = bit)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    let sel := image (selectorPositions u) base m
    let out := image (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
    VertexAt out base u v x z := by
  intro sel out
  have bitval (t : Bool) : (wordBit w t).val = t.toNat := by
    apply Nat.mod_eq_of_lt
    have h : 1 < 2^w := one_lt_pow₀ (by decide) hw.ne'
    exact t.toNat_le.trans_lt h
  have body {q : BodySlot n b h s} {t : Bool} (hq : (ownedPosition u i bit x z q).value = some t) :
      (out (base+selectorWidth n K h+(bodyOrder n b h s q).val)).val = t.toNat := by
    let j := bodyOrder n b h s q
    have len : (bodyPositions u i bit x z).length = bodyWidth n b h s := List.length_ofFn
    have h := image_at (bodyPositions u i bit x z) (base+selectorWidth n K h) sel
      ⟨j.val, by rw [len]; exact j.isLt⟩ (b := t) (by simpa [bodyPositions,j] using hq)
    exact (congrArg Fin.val h).trans (bitval _)
  constructor
  · intro j
    have len : (selectorPositions u).length = selectorWidth n K h := List.length_ofFn
    change (image _ _ sel _).val = _
    rw [image_outside _ _ _ (Or.inl (by have := j.isLt; omega))]
    have hj := image_at (selectorPositions u) base m ⟨j.val,by rw [len]; exact j.isLt⟩
      (b := VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
        (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j)
      (by simp [selectorPositions,Position.value])
    exact (congrArg Fin.val hj).trans (bitval _)
  · intro e he j
    rw [← bodyOrder_end (s := s) e j, ← Nat.add_assoc]
    apply body
    simp [ownedPosition,he,hv,Position.value]
  · intro e he j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le u e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply body
    simp only [ownedPosition,show k.val < payload (onEdge s) u.2 e from j.isLt,dite_eq_left]
    by_cases hi : e.2 = i
    · simp [hi,Position.value,k]
    · have localBit : finTwoEquiv (e.1 i) = bit := by
        obtain he | he := he
        · simpa [he] using hv
        · have eq : head e i = e.1 i := by simp [head, step, Pi.single_eq_of_ne (Ne.symm hi)]
          rw [← eq,he,hv]
      simp [hi,localBit,Position.value,k]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterStreams
section
/-! # The selector and crossing streams consumed by a physical packet

The per-packet crossing stream visits the directed edges in bank order and copies
exactly the selected prefix of every edge in the chosen direction. The length
is the packet's contribution to its broadcast row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

/-- A bit in the routed selector prefix, if this is a selector position. -/
def Position.selectorBit : Position → Option Bool
  | .selector b => some b | _ => none

/-- A bit in the routed crossing suffix, if this position lies on the chosen cut. -/
def Position.crossBit : Position → Option Bool
  | .crossing b => some b | _ => none

/-- Values of the two routed input streams in memory. -/
def BitsAt {w : ℕ} (m : Memory w) (addr : ℕ) (bs : List Bool) : Prop :=
  ∀ j : Fin bs.length, m (addr+j.val) = wordBit w bs[j]

/-- The head of a routed word is the bit at its incoming cursor. -/
theorem BitsAt.head {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : m addr = wordBit w b := by simpa using h 0

/-- Reading one routed word exposes the remaining stream at the next address. -/
theorem BitsAt.tail {w : ℕ} {m : Memory w} {addr : ℕ} {b : Bool} {bs : List Bool}
    (h : BitsAt m addr (b::bs)) : BitsAt m (addr+1) bs := by
  intro j
  simpa [Nat.add_assoc,Nat.add_comm 1] using h j.succ

/-- The physical cursor counters after this scatter. -/
theorem advance_counts (ps : List Position) (c : Cursor) :
    advance ps c = ⟨c.selector+(ps.filterMap Position.selectorBit).length,
      c.crossing+(ps.filterMap Position.crossBit).length,c.dest+ps.length⟩ := by
  induction ps generalizing c with
  | nil => simp [advance]
  | cons p ps ih =>
    rw [advance,ih]
    cases p <;> simp [List.filterMap_cons,Cursor.next,Position.selectorBit,Position.crossBit,Nat.add_assoc,Nat.add_comm 1]

/-- The two actual routed lists in their disjoint source region supply the hypotheses of the native image theorem. -/
theorem prepared_of_streams {w : ℕ} (src : Set ℕ) (ps : List Position) (c : Cursor) (m : Memory w)
    (sels : BitsAt m c.selector (ps.filterMap Position.selectorBit))
    (cross : BitsAt m c.crossing (ps.filterMap Position.crossBit))
    (selIn : ∀ j < (ps.filterMap Position.selectorBit).length, c.selector+j ∈ src ∧ c.selector+j < 2^w)
    (crossIn : ∀ j < (ps.filterMap Position.crossBit).length, c.crossing+j ∈ src ∧ c.crossing+j < 2^w)
    (destOut : ∀ j < ps.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) : Prepared src ps c m := by
  induction ps generalizing c with
  | nil => trivial
  | cons p ps ih =>
    have dest := destOut 0 (by simp)
    simp only [Nat.add_zero] at dest
    have dest' (j : ℕ) (hj : j < ps.length) := destOut (j+1) (by simpa using hj)
    cases p with
    | selector b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := selIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,sels.head⟩,?_⟩
      exact ih (c.next (.selector b)) sels.tail cross
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using selIn (j+1) (by omega))
        crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | crossing b =>
      simp only [List.filterMap_cons,Position.selectorBit,Position.crossBit,List.length_cons] at sels cross selIn crossIn
      have hdr := crossIn 0 (by omega)
      refine ⟨⟨dest.1,dest.2,by simpa using hdr.1,by simpa using hdr.2,cross.head⟩,?_⟩
      exact ih (c.next (.crossing b)) sels cross.tail selIn
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using crossIn (j+1) (by omega))
        (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)
    | localBit b | unused =>
      refine ⟨⟨dest.1,dest.2,trivial⟩,?_⟩
      exact ih _ sels cross selIn crossIn (fun j hj => by simpa [Cursor.next,Nat.add_assoc,Nat.add_comm 1] using dest' j hj)

variable {n b h K s : ℕ}

private theorem filterMap_length {α β : Type*} (xs : List α) (f : α → Option β) :
    (xs.filterMap f).length = (xs.map fun x => (f x).isSome.toNat).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : f x <;> simp [hx,ih, Nat.add_comm]

private theorem prefix_count {m k : ℕ} (hk : k ≤ m) :
    (∑ j : Fin m, (if j.val < k then 1 else 0 : ℕ)) = k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then 1 else 0)]
  have cut : (Finset.range m).filter (· < k) = Finset.range k := by ext j; simp; omega
  rw [← Finset.sum_filter,cut]
  simp

/-- The number of copied crossing bits is independent of which of the two endpoint groups performs the scatter. -/
theorem body_cross_length (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((bodyPositions u i bit x z).filterMap Position.crossBit).length =
      ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  classical
  rw [filterMap_length]
  simp only [bodyPositions,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [← Equiv.sum_comp (bodyOrder n b h s)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hd (e : Ends n) (j : Fin (h*b)) :
      (Position.crossBit (ownedPosition u i bit x z (.inl (e,j)))).isSome.toNat = 0 := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  have he (e : Edge (n+1)) (j : Fin (h*s)) :
      (Position.crossBit (ownedPosition u i bit x z (.inr (e,j)))).isSome.toNat =
        (if e.2 = i then (if j.val < payload (onEdge s) u.2 e then 1 else 0) else 0) := by
    simp only [ownedPosition]
    split_ifs <;> rfl
  simp only [hd,he,Finset.sum_const_zero,zero_add]
  simp [Finset.sum_ite_irrel,prefix_count (supplyWidth_le u _ s)]

/-- An owned physical packet consumes precisely its contribution to the verified declaration row. -/
theorem body_crossCount {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (p : Packet n d blocks) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool) :
    ((bodyPositions (select p) i bit x z).filterMap Position.crossBit).length =
      Physical.crossCount b s select (.inl p) i := body_cross_length ..

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSingletonRun
section
/-! # Complete singleton callback and uniqueness of the physical guess trace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Positions in the actual bank interval, using the current row's group equality. -/
def singlePositions (same : Bool) (bs : List Bool) : List Position :=
  bs.map (if same then Position.localBit else Position.crossing)

/-- A diagonal singleton family consumes no routed crossing bits. An off-diagonal
family consumes its full width, in endpoint-label order. -/
theorem single_advance (same : Bool) (bs : List Bool) (c : Cursor) :
    advance (singlePositions same bs) c =
      ⟨c.selector,c.crossing+(if same then 0 else bs.length),c.dest+bs.length⟩ := by
  rw [advance_counts]
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih =>
      simp [singlePositions] at ih
      simp [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- Complete singleton execution, including two actual frame reads, destination
arithmetic, the public diagonal test and all guessed or copied bit stores. -/
theorem scatterSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ) (bs : List Bool)
    (bank alphabet u v sel cross : ℕ) (r : Bank w) (m : Memory w)
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = bs.length)
    (rsel : r 36 = word w sel) (rcross : r 37 = word w cross)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet bs.length u v+bs.length < 2^w)
    (input : Prepared src (singlePositions (decide (r 14 = r 15)) bs)
      ⟨sel,cross,singleBase bank alphabet bs.length u v⟩ m) :
    let ps := singlePositions (decide (r 14 = r 15)) bs
    let c : Cursor := ⟨sel,cross,singleBase bank alphabet bs.length u v⟩
    ∃ t es, Runs pub mac scatterSingle r m es t (image ps c.dest m) ∧
      TraceOK es ((ps.map Position.digit).flatMap Digit.choices) es.length ∧
      traceCost es ≤ startSingle.slots+5*bs.length+2 ∧ (advance ps c).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,55,56,57,59,60,62,63] : List Reg) → t j = r j := by
  intro ps c
  obtain ⟨pre,t0,run,cost,h38,h57,h59,keep⟩ :=
    startSingle_run pub mac r m bank alphabet bs.length u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  let ds := ps.map Position.digit
  let final := result ds t0 m
  let path := walkTrace ds t0 m
  have hc : c.loaded t0 := ⟨(keep 36 (by decide)).trans rsel,(keep 37 (by decide)).trans rcross,h38,h59⟩
  have modes : ds.map Digit.mode =
      List.replicate bs.length (if t0 14 = t0 15 then Mode.privateBit else Mode.crossing) := by
    rw [keep 14 (by decide),keep 15 (by decide)]
    by_cases eq : r 14 = r 15 <;> simp [ds,ps,singlePositions,eq,List.map_map,Function.comp_def,Position.digit,Digit.mode]
  obtain ⟨ready,img,regs⟩ := result_image src ps c t0 m hc input
  have body : Runs pub mac singleBody t0 m (tick w::path) final.bank final.mem :=
    (singleBody_iff bs.length c.dest t0 m h59 h38 h57 destFit).mpr ⟨ds,modes,rfl,rfl,rfl⟩
  have headEvents := run.unsigned_events (by decide)
  have head : TraceOK pre [] pre.length := ⟨rfl,by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (headEvents e he).1, fun e he => (headEvents e he).2⟩
  obtain ⟨trace,bound⟩ := walk_cost ds t0 m
  have len : ds.length = bs.length := by simp [ds,ps,singlePositions]
  refine ⟨final.bank,pre++(tick w::path),img ▸ run.seq body,?_,?_,ready,?_⟩
  · simpa [path] using head.append trace.cons_tick
  · change VPVNP.RAMBuckets.cost _ _ ≤ _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost pre + (1+traceCost path) ≤ _
    change traceCost path ≤ 5*ds.length+1 at bound
    rw [len] at bound
    omega
  · intro j hj
    simp at hj
    exact (regs j (by simp [hj])).trans (keep j (by simp [hj]))

/-- Even for arbitrary returning runs, a fixed sequence of private bits fixes the
registers, memory and all probe events of the entire singleton callback. -/
theorem scatterSingle_unique {r : Bank w} {m : Memory w} {bank alphabet u v len : ℕ}
    (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) {es fs t mt t' mt'}
    (he : Runs pub mac scatterSingle r m es t mt) (hf : Runs pub mac scatterSingle r m fs t' mt')
    (choices : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = t' ∧ mt = mt' := by
  obtain ⟨pre,t0,run,_,h38,h57,h59,_⟩ :=
    startSingle_run pub mac r m bank alphabet len u v ru rv rl alphabetAt bankAt frameFit keyFit destFit
  obtain ⟨_,_,_,_,rfl,p₁,b₁⟩ := Runs.seq_iff.mp he
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₁
  obtain ⟨_,_,_,_,rfl,p₂,b₂⟩ := Runs.seq_iff.mp hf
  obtain ⟨rfl,rfl,rfl⟩ := run.unique_of_deterministic (by decide) p₂
  obtain ⟨xs,hxs,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₁
  obtain ⟨ys,hys,rfl,rfl,rfl⟩ := (singleBody_iff len _ _ _ h59 h38 h57 destFit).mp b₂
  have a := (walk_cost xs t0 m).1.2.1
  have b := (walk_cost ys t0 m).1.2.1
  simp only [List.flatMap_append,List.flatMap_cons,List.append_cancel_left_eq] at choices
  have eq := choices_injective (hxs.trans hys.symm) (a.symm.trans (choices.trans b))
  subst ys
  exact ⟨rfl,rfl,rfl⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0297x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexWriter
section
/-! # Writing the local packet-vertex reference directory

Each incident group processes its own half of the packet vertices. The native
loop writes three words per vertex: the packet bit-bank base, the selected term
ordinal, and the canonical physical vertex ordinal. It visits each local rank
once and writes exactly three words without touching the packet bit bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Initialize the local rank and the three small arithmetic constants. -/
def setup : Code := .block [.constant 53 0, .constant 54 1, .constant 55 2, .constant 56 3]

/-- Emit one owned vertex triple. Input registers 24, 43, 44, 45, 46, 47
hold the packet base, selector, binary place, fixed bit, local count, and
directory base. The running local rank is register 53. -/
def body : Code := .block [
  .binary .div 50 53 44, .binary .mul 50 55 50, .binary .add 50 50 45,
  .binary .mul 50 44 50, .binary .mod 51 53 44, .binary .add 50 50 51,
  .binary .mul 51 56 53, .binary .add 51 47 51, .store 51 24, .binary .add 51 51 54,
  .store 51 43, .binary .add 51 51 54, .store 51 50, .binary .add 53 53 54]

/-- Complete sparse directory pass for one packet incident at one local grouping symbol. -/
def pass : Code := .seq setup (.whileLt 53 46 body)

/-- Resulting shared memory after a prefix of the local ranks. -/
def image (base packet selector scale bit : ℕ) (before : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => before
  | k+1 => Function.update (Function.update (Function.update
      (image base packet selector scale bit before k) (base+3*k) packet) (base+3*k+1) selector)
      (base+3*k+2) (insertBit scale bit k)

/-- Every triple in a written prefix contains precisely its declared packet base,
selector ordinal, and the inserted physical vertex index. -/
theorem image_at {k j : ℕ} (hj : j < k) (base packet selector scale bit : ℕ) (before : ℕ → ℕ) :
    let m := image base packet selector scale bit before k
    m (base+3*j) = packet ∧ m (base+3*j+1) = selector ∧ m (base+3*j+2) = insertBit scale bit j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k
    · subst j
      simp [image, Function.update_of_ne]
    · have hj' : j < k := by omega
      simpa only [image, Function.update_of_ne (show base+3*j ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+1 ≠ base+3*k by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+2 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k+1 by omega),
        Function.update_of_ne (show base+3*j+2 ≠ base+3*k by omega)] using ih hj'

/-- Words outside the output triple array retain their initial contents. -/
theorem image_outside (base packet selector scale bit : ℕ) (before : ℕ → ℕ) (k x : ℕ)
    (hx : x < base ∨ base+3*k ≤ x) : image base packet selector scale bit before k x = before x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [image, Function.update_of_ne (show x ≠ base+3*k+2 by omega),
      Function.update_of_ne (show x ≠ base+3*k+1 by omega),
      Function.update_of_ne (show x ≠ base+3*k by omega)] using ih (by omega)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The native word loop computes the precise memory image in linear local
vertex time. The loop counter bound is half the cube, independent of how many
packets other groups own. -/
theorem pass_run {n : ℕ} (i : Fin (n+1)) (bit : Bool) (s : Bank w) (m : Memory w)
    (scale : (s 44).val = 2^i.val) (digit : (s 45).val = bit.toNat)
    (count : (s 46).val = 2^n) (capacity : (s 47).val + 3*2^n ≤ 2^w)
    (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    BoundedRun pub macros pass s m (15*2^n+5) fun z =>
      z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) (2^n) ∧
      ∀ r : Reg, r.val < 50 → z.reg r = (s r).val := by
  let pre (k : ℕ) (z : NatState) := (∀ r : Reg, r.val < 50 → z.reg r = (s r).val) ∧
    z.reg 53 = k ∧ z.reg 54 = 1 ∧ z.reg 55 = 2 ∧ z.reg 56 = 3 ∧
    z.mem = image (s 47).val (s 24).val (s 43).val (2^i.val) bit.toNat (readings m) k
  have regs (k : ℕ) (z : NatState) (hz : pre k z) : z.reg 53 = k ∧ z.reg 46 = 2^n :=
    ⟨hz.2.1, (hz.1 46 (by decide)).trans count⟩
  have step (k : ℕ) (hk : k < 2^n) (u : Bank w) (mm : Memory w) (hp : pre k (.ofWords u mm)) :
      BoundedRun pub macros body u mm 14 (pre (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨hr,r53,r54,r55,r56,mem⟩
    have r24 := hr 24 (by decide); have r43 := hr 43 (by decide); have r47 := hr 47 (by decide)
    have r44 := (hr 44 (by decide)).trans scale; have r45 := (hr 45 (by decide)).trans digit
    have hscale : 0 < 2^i.val := pow_pos (by decide) _
    have hindex := (VertexIndex.insert_lt i bit ⟨k,hk⟩).trans_le indices
    change 2^i.val*(2*(k/2^i.val)+bit.toNat)+k%2^i.val < 2^w at hindex
    have hmul : 2*(k/2^i.val)+bit.toNat ≤ 2^i.val*(2*(k/2^i.val)+bit.toNat) :=
      Nat.le_mul_of_pos_left _ hscale
    have safe : body.fixedSafe w (readings pub) st := by
      simp (config := {decide := true}) [body, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.evalNat, Code.safeReadOnly, addressOpFits, addressOp, st,
        r44,r45,r47,r53,r54,r55,r56, hscale]
      omega
    apply (body.runFixed pub macros u mm safe).mono (by decide)
    intro z he
    subst z
    refine ⟨fun r h => (body.fixedEval_protected _ st (by decide) r h).trans (hr r h), ?_⟩
    simp (config := {decide := true}) [body, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, r24,r43,r44,r45,r47,r53,r54,r55,r56, mem, image, insertBit]
  have hs : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    change 0 < 2^w ∧ 1 < 2^w ∧ 2 < 2^w ∧ 3 < 2^w
    omega
  have init := (setup.runFixed pub macros s m hs).mono (show setup.slots ≤ 4 by decide) (Q := pre 0) (by
    intro z hz
    subst z
    refine ⟨fun r hr => setup.fixedEval_protected _ _ (by decide) r hr, ?_⟩
    simp (config := {decide := true}) [setup, Code.block, Code.fixedEval, Code.evalNat, image, NatState.ofWords])
  exact (init.seq fun u mm hu => run_counted_loop pub macros 53 46 body (2^n) 14 pre regs step 0
    (Nat.zero_le _) u mm hu).mono (by simp; omega) fun _ hz => ⟨hz.2.2.2.2.2,hz.1⟩

/-- The triple ordinal is exactly the ordinal used by the selected local-table
reader for the owned vertex. -/
theorem image_vertex {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (j : Fin (2^n)) (base packet selector : ℕ) (before : ℕ → ℕ) :
    image base packet selector (2^i.val) (ownerBit i p.1.2 high).toNat before (2^n) (base+3*j.val+2) =
      (Tally.vertexOrder (n+1) (owned p i high j).val).val :=
  (image_at j.isLt base packet selector _ _ before).2.2.trans (number_owned p i high j).symm

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexPrepare
section
/-! # Computing the grouping bit and loop scales at a packet

The endpoint symbols and the orientation are supplied by the physical packet
decoder. A team compares its own grouping symbol to the upper endpoint, flips
the first coordinate on reversed packets, and builds both powers of two by
a scan of the fixed number of cube coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.VertexIndex VPVNP.BurstRAM

/-- Group owner in 39, proposed grouping coordinate in 40, cube dimension
minus one in 48. The upper group and orientation come from packet registers
15 and 25. This initialization leaves the selector and packet base in place. -/
def shapeSetup : Code := .block [
  .constant 50 0, .constant 51 1, .constant 52 2, .copy 44 51, .copy 46 51,
  .ifEq 39 15 (.copy 45 51) (.copy 45 50),
  .ifEq 40 50 (.ifEq 25 51 (.binary .sub 45 51 45) .nop) .nop]

/-- Double the full half-cube count at each coordinate and the grouping place
only while below the declared grouping coordinate. -/
def shapeBody : Code := .block [
  .binary .mul 46 52 46, .ifLt 50 40 (.binary .mul 44 52 44) .nop, .binary .add 50 50 51]

/-- Prepare the inserted-bit arithmetic from the group and packet words. -/
def prepareShape : Code := .seq shapeSetup (.whileLt 50 48 shapeBody)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The actual native computation of the owner bit, half-cube count, and
grouping place, with a fixed number of instructions per coordinate. -/
theorem prepareShape_run {n d blocks : ℕ} (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (s : Bank w) (m : Memory w)
    (upper : (s 15).val = (p.1.1 i).val.2.val) (ori : (s 25).val = p.1.2.toNat)
    (group : (s 39).val = (groupSymbol p i high).val) (coord : (s 40).val = i.val)
    (dim : (s 48).val = n) (capacity : 2^n < 2^w) (two : 2 < 2^w) :
    BoundedRun pub macros prepareShape s m (shapeSetup.slots+n*(shapeBody.slots+1)+1) fun z =>
      z.reg 44 = 2^i.val ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^n ∧
      z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val := by
  let inv (k : ℕ) (z : NatState) := z.reg 50 = k ∧ z.reg 48 = n ∧ z.reg 51 = 1 ∧ z.reg 52 = 2 ∧
    z.reg 44 = 2^(min k i.val) ∧ z.reg 45 = (ownerBit i p.1.2 high).toNat ∧ z.reg 46 = 2^k ∧
    z.mem = readings m ∧ (∀ r : Reg, r.val < 44 → z.reg r = (s r).val) ∧ z.reg 47 = (s 47).val
  have cond : ((s 39).val = (s 15).val) ↔ high = true := by
    rw [upper, group]
    cases high with
    | false => exact iff_of_false (Nat.ne_of_lt (p.1.1 i).property) (by decide)
    | true => simp [groupSymbol]
  have hi : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
  have init : BoundedRun pub macros shapeSetup s m shapeSetup.slots (inv 0) := by
    let st := NatState.ofWords s m
    have hw : w ≠ 0 := by rintro rfl; norm_num at two
    have safe : shapeSetup.fixedSafe w (readings pub) st := by
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
        simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOpFits, st, NatState.ofWords, readings, cond, coord, ori, hh, h, hw, two]
    apply (shapeSetup.runFixed pub macros s m safe).mono le_rfl
    intro z he
    subst z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => shapeSetup.fixedEval_protected _ _ (by decide) r hr, ?_⟩ <;>
      cases high <;> cases hh : p.1.2 <;> by_cases h : i.val = 0 <;>
      simp (config := {decide := true}) [shapeSetup, Code.block, Code.fixedEval, Code.evalNat, addressOp,
        dim, ownerBit, ← hi, hh, h, NatState.ofWords, readings, cond, coord, ori]
  have step (k : ℕ) (hk : k < n) (u : Bank w) (mm : Memory w) (hp : inv k (.ofWords u mm)) :
      BoundedRun pub macros shapeBody u mm shapeBody.slots (inv (k+1)) := by
    let st := NatState.ofWords u mm
    rcases hp with ⟨h50,h48,h51,h52,h44,h45,h46,hmem,hrest,h47⟩
    have h40 := (hrest 40 (by decide)).trans coord
    have fit : 2^(k+1) < 2^w := (Nat.pow_le_pow_right (by decide) hk).trans_lt capacity
    have inc : k+1 < 2^w := (show k+1 ≤ n from hk).trans_lt (Nat.lt_two_pow_self.trans capacity)
    have fd : 2 * 2^(min k i.val) < 2^w := by
      rw [← pow_succ']; exact (Nat.pow_le_pow_right (by decide) (by omega : min k i.val+1 ≤ k+1)).trans_lt fit
    rw [pow_succ'] at fit
    have safe : shapeBody.fixedSafe w (readings pub) st := by
      by_cases hl : k < i.val <;>
        simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.evalNat, Code.safeReadOnly, addressOp, addressOpFits, st, h50,h51,h52,h40,h44,h46,hl,fit,fd,inc]
    apply (shapeBody.runFixed pub macros u mm safe).mono le_rfl
    intro z he
    subst z
    have hnext : 2^min (k+1) i.val = if k < i.val then 2*2^min k i.val else 2^min k i.val := by
      by_cases hl : k < i.val
      · simp [hl, Nat.min_eq_left hl.le, pow_succ']
      · simp [hl, Nat.min_eq_right (by omega : i.val ≤ k+1), Nat.min_eq_right (by omega : i.val ≤ k)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun r hr => (shapeBody.fixedEval_protected _ st (by decide) r hr).trans (hrest r hr), ?_⟩ <;>
      by_cases hl : k < i.val <;>
      simp (config := {decide := true}) [shapeBody, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, h50,h48,h51,h52,h40,h44,h45,h46,hmem,h47,hnext,hl,pow_succ']; omega
  exact (init.seq fun u mm hu => run_counted_loop pub macros 50 48 shapeBody n shapeBody.slots inv
    (fun _ _ hp => ⟨hp.1,hp.2.1⟩) step 0 (Nat.zero_le _) u mm hu).mono (by simp; omega)
    fun _ hp => by
      rcases hp with ⟨_,_,_,_,h44,h45,h46,mem,rest,h47⟩
      exact ⟨(by simpa [Nat.min_eq_right (by omega : i.val ≤ n)] using h44), h45,h46,mem,rest,h47⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumDecoder
section
/-! # Native radix decoding of the physical selector word

The selector numbering puts its copy number above all the directed-edge
digits. Starting with the whole encoded selector, one quotient and remainder
per slot recover the canonical edge ordinal while leaving the copy number
in the final quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- The edge ordinal in the physical packet bank gives the direction as its low digit. -/
theorem edgeOrder_mod {a : ℕ} (e : Edge a) : (edgeOrder a e).val % a = e.2.val := by
  rw [edgeOrder_val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e.2.isLt]

/-- Every low-order radix digit of the full canonical selector is its indicated edge. -/
theorem selectorOrder_digit {n h K : ℕ} (u : Selector n K h) (i : Fin h) :
    (selectorOrder n K h u).val / Fintype.card (Edge (n+1))^i.val % Fintype.card (Edge (n+1)) =
      (edgeOrder (n+1) (u.2 i)).val := by
  let E := Fintype.card (Edge (n+1))
  let f : Fin h → Fin E := fun k => edgeOrder (n+1) (u.2 k)
  have hE : 0 < E := Fintype.card_pos
  have digit : (finFunctionFinEquiv f).val / E^i.val % E = (f i).val :=
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) i)
  change ((finFunctionFinEquiv f).val + E^h*u.1.val) / E^i.val % E = (f i).val
  have exp : h = i.val+(1+(h-i.val-1)) := by have := i.isLt; omega
  have factor : E^h*u.1.val = E^i.val*(E*(E^(h-i.val-1)*u.1.val)) := by
    have he := congrArg (E ^ ·) exp
    rw [pow_add, pow_add, pow_one] at he
    rw [he]
    ac_rfl
  rw [factor,Nat.add_mul_div_left _ _ (pow_pos hE _),Nat.add_mul_mod_self_left,digit]

/-- Decoded digit array after the first `i` stores. -/
def digitImage (old : ℕ → ℕ) (dst radix code i a : ℕ) : ℕ :=
  if dst ≤ a ∧ a < dst+i then code / radix^(a-dst) % radix else old a

private theorem digitImage_succ (old : ℕ → ℕ) (dst radix code i : ℕ) :
    Function.update (digitImage old dst radix code i) (dst+i) (code / radix^i % radix) =
      digitImage old dst radix code (i+1) := by
  funext a
  by_cases eq : a = dst+i
  · subst a
    simp [digitImage]
  · rw [Function.update_of_ne eq]
    have same : (dst ≤ a ∧ a < dst+i) ↔ (dst ≤ a ∧ a < dst+(i+1)) := by omega
    simp only [digitImage,same]

/-- Fixed quotient, remainder and store sequence for the next edge ordinal. -/
def decodeStep : RoutingISA.Code := .block [
  .binary .mod 52 51 44, .binary .add 53 47 50, .store 53 52,
  .binary .div 51 51 44, .binary .add 50 50 55]

/-- Decode the word in register 43 in radix 44 into `r48` words at address `r47`. -/
def decodeLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 43])
  (.whileLt 50 48 decodeStep)

private def decodeReady (dst radix count : ℕ) (z : NatState) : Prop :=
  z.reg 44 = radix ∧ z.reg 47 = dst ∧ z.reg 48 = count

private theorem decodeReady_keep {dst radix count : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : decodeReady dst radix count z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    decodeReady dst radix count (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 44 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 48 (by decide)).trans hz.2.2⟩

/-- Execute the actual selector decoder. The complete selector word is preserved in
register 43 and the scratch array contains all of its indicated low-order edge ordinals. -/
theorem decodeLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (dst radix count code : ℕ)
    (rc : (r 43).val = code) (rd : (r 44).val = radix)
    (rb : (r 47).val = dst) (rh : (r 48).val = count)
    (pos : 0 < radix) (room : dst+count ≤ 2^w) :
    BoundedRun pub macros decodeLoop r m (6*count+4) (fun z =>
      z.mem = digitImage (readings m) dst radix code count ∧
      ∀ k : Reg, k.val < 50 → z.reg k = (r k).val) := by
  let image := digitImage (readings m) dst radix code
  let P i z := decodeReady dst radix count z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = code / radix^i ∧ z.mem = image i ∧ ∀ k : Reg, k.val < 50 → z.reg k = (r k).val
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt pos).trans_lt (rd ▸ (r 44).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros decodeStep t mt 5 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : decodeReady dst radix count z := hp.1
    obtain ⟨d,b,_⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have q : z.reg 51 = code / radix^i := hp.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.1
    have rfit : dst+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rh ▸ (r 48).isLt)
    have safe : decodeStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
        d,b,idx,one,pos,rfit,inc]
    apply (decodeStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (decodeStep.fixedEval (readings pub) z)
    refine ⟨decodeReady_keep hp.1 (by decide) _,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,q,d,Nat.div_div_eq_div_mul,pow_succ]
    · simp (config := {decide := true}) [decodeStep,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,q,d,b,mem,image,digitImage_succ]
    · intro k hk
      exact (decodeStep.fixedEval_protected _ z (lo := 50) (by decide) k hk).trans (hp.2.2.2.2.2 k hk)
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 43]
  have ready : decodeReady dst radix count (.ofWords r m) := ⟨rd,rb,rh⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 decodeStep) (t := (count-0)*(5+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 decodeStep count 5 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨decodeReady_keep ready (by decide) _,?_,?_,?_,?_,?_⟩
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat]
      · simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,RoutingISA.Code.evalNat,
          NatState.ofWords,readings,rc]
      · funext a
        simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,NatState.ofWords,image,digitImage]
      · intro k hk
        exact init.fixedEval_protected _ _ (lo := 50) (by decide) k hk))
  exact run.mono (by change 3+(count-0)*(5+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumPhysical
section
/-! # Native row totals for the actual selected packet and singleton

A packet decodes its selector into scratch words and tallies their directions.
The row postcondition gives the genuine physical crossing count, while the
decoded edge ordinals remain available for subsequent local vertex processing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical Tally

/-- Decode the whole physical selector, then accumulate the actual local crossing widths. -/
def packetFromSelector : RoutingISA.Code := .seq decodeLoop packetLoop

/-- A packet contributes its precise physical counts to the contiguous array and
leaves the canonical edge ordinals in scratch. All other memory words are preserved. -/
theorem packetFromSelector_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base src b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks)
    (rsel : (r 43).val = (selectorOrder n K h (select p)).val)
    (radix : (r 44).val = Fintype.card (Edge (n+1)))
    (rb : (r 45).val = base) (rd : (r 46).val = n+1) (rs : (r 47).val = src)
    (rh : (r 48).val = h) (rwth : (r 49).val = s)
    (room : base+(n+1) ≤ 2^w) (scratch : src+h ≤ 2^w)
    (separate : src+h ≤ base ∨ base+(n+1) ≤ src)
    (fit : ∀ j < n+1, readings m (base+j) + h*s < 2^w) :
    BoundedRun pub macros packetFromSelector r m (15*h+7) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inl p) j) ∧
      (∀ i : Fin h, z.mem (src+i) = (edgeOrder (n+1) ((select p).2 i)).val) ∧
      ∀ a, (a < base ∨ base+(n+1) ≤ a) → (a < src ∨ src+h ≤ a) → z.mem a = readings m a) := by
  let u := select p
  let E := Fintype.card (Edge (n+1))
  let raw := (selectorOrder n K h u).val
  have decode := decodeLoop_run pub macros r m src E h raw rsel radix rs rh Fintype.card_pos scratch
  rw [show 15*h+7 = (6*h+4)+(9*h+3) by omega]
  apply decode.seq
  intro t mt hd
  obtain ⟨hmem,keep⟩ := hd
  change readings mt = digitImage (readings m) src E raw h at hmem
  have decoded (k : Fin h) : readings mt (src+k) = (edgeOrder (n+1) (u.2 k)).val := by
    rw [hmem,digitImage,ite_eq_left (by have := k.isLt; omega),Nat.add_sub_cancel_left]
    exact selectorOrder_digit u k
  have untouched (a : ℕ) (ha : a < src ∨ src+h ≤ a) : readings mt a = readings m a := by
    rw [hmem,digitImage,ite_eq_right (by omega)]
  have rowOld (j : ℕ) (hj : j < n+1) : readings mt (base+j) = readings m (base+j) :=
    untouched _ (by omega)
  let dir k := (mt (src+k)).val % (n+1)
  have count := packetLoop_run pub macros t mt base (n+1) src h s
    ((keep 45 (by decide)).trans rb) ((keep 46 (by decide)).trans rd)
    ((keep 47 (by decide)).trans rs) ((keep 48 (by decide)).trans rh)
    ((keep 49 (by decide)).trans rwth) (Nat.succ_pos n) room scratch separate
    (fun j hj => (rowOld j hj).symm ▸ fit j hj)
  apply count.mono le_rfl
  intro z hz
  change z.mem = packetImage (readings mt) base s dir h at hz
  have directions (i : Fin h) : dir i = ((select p).2 i).2.val := by
    change readings mt (src+i) % (n+1) = _
    rw [decoded,edgeOrder_mod]
  have outside (a : ℕ) (ha : a < base ∨ base+(n+1) ≤ a) : z.mem a = readings mt a := by
    have no (k : ℕ) : a ≠ base+dir k := by have : dir k < n+1 := Nat.mod_lt _ (Nat.succ_pos n); omega
    simp [hz,packetImage,no]
  refine ⟨fun j => ?_, fun i => (outside (src+i) (by have := i.isLt; omega)).trans (decoded i),
    fun a ha hb => (outside a ha).trans (untouched a hb)⟩
  rw [hz,packetImage_crossCount b s base select p _ _ directions,rowOld _ j.isLt]

/-- The row update for a physical singleton reads its original ordered endpoints
and preserves the complement of the row array, including other singleton slots. -/
theorem singlePhysical_run {w n d blocks K h : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (slot : SingleSlot n d blocks (h*b))
    (rb : (r 45).val = base) (rdim : (r 46).val = n+1) (rd : (r 47).val = d)
    (rx : (r 24).val = (finFunctionFinEquiv slot.1.val.1).val)
    (ry : (r 25).val = (finFunctionFinEquiv slot.1.val.2).val)
    (room : base+(n+1) ≤ 2^w)
    (fit : ∀ j : Fin (n+1), readings m (base+j) + crossCount b s select (.inr slot) j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*(n+1)+5) (fun z =>
      (∀ j : Fin (n+1), z.mem (base+j) = readings m (base+j) + crossCount b s select (.inr slot) j) ∧
      ∀ a, a < base ∨ base+(n+1) ≤ a → z.mem a = readings m a) := by
  have pos : 0 < d := Nat.zero_lt_of_lt (slot.1.val.1 0).isLt
  have safe (j : ℕ) (hj : j < n+1) :
      readings m (base+j) + unequalDigit d (finFunctionFinEquiv slot.1.val.1)
        (finFunctionFinEquiv slot.1.val.2) j < 2^w := by
    have he := unequalDigit_crossCount b s select slot (⟨j,hj⟩ : Fin (n+1))
    rw [show j = (⟨j,hj⟩ : Fin (n+1)).val from rfl,he]
    exact fit ⟨j,hj⟩
  apply (singleLoop_run pub macros r m base (n+1) d _ _ rb rdim rd rx ry pos room safe).mono le_rfl
  intro z hz
  refine ⟨fun j => ?_,fun a ha => ?_⟩
  · rw [hz,singleImage_crossCount]
  · rw [hz,singleImage,ite_eq_right (by omega),Nat.add_zero]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumSubtotals
section
/-! # The local mixed-radix tallies equal the physical declaration row

A strict row runs the packet counter and both singleton orientations.
A diagonal row has only one singleton orientation. The sums below are over
exactly the accepted positions of those counters and their physical bit slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open Physical Owned
open scoped Classical BigOperators

variable {n d blocks h K : ℕ}

private theorem fiberSum {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] (f : X → ℕ) :
    (∑ x : {x // P x}, f x.val) = ∑ x : X, if P x then f x else 0 := by
  exact (Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) f).symm.trans (Finset.sum_filter ..)

private theorem rowSum {width : ℕ} (i j : Fin (n+1)) (r : Sym2 (Fin d))
    (f : Item n d blocks width → Fin (n+1) → ℕ) :
    (∑ p : {p : Packet n d blocks // itemRow i (.inl p : Item n d blocks width) = r}, f (.inl p.val) j) +
    (∑ z : {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = r},
      f (.inr z.val) j) = subtotals itemRow f i r j := by
  rw [fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks width) = r)
    (fun p => f (.inl p) j), fiberSum (fun z : SingleSlot n d blocks width =>
      itemRow i (.inr z : Item n d blocks width) = r) (fun z => f (.inr z) j),
    subtotals, Fintype.sum_sum_type]

/-- For unequal row symbols the packet slots and the two disjoint singleton scans
give the actual declared count at every candidate coordinate. -/
theorem strictRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    (∑ t : {t : Fin (packetTrials n d blocks) // packetTrialValid t},
        crossCount b s select (.inl (packetRowEquiv i sym t).val) j) +
    (∑ k : SingleScan blocks (h*b) i sym.val.1 sym.val.2 ⊕ SingleScan blocks (h*b) i sym.val.2 sym.val.1,
        crossCount b s select (.inr (singleStrictRowEquiv blocks (h*b) i _ _ sym.property.ne k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  let e := (packetRowEquiv (blocks := blocks) i sym).trans
    (Equiv.subtypeEquivRight fun p => (packet_itemRow_eq_iff (width := h*b) i sym p).symm)
  let g := singleStrictRowEquiv blocks (h*b) i sym.val.1 sym.val.2 sym.property.ne
  exact (congrArg₂ (· + ·)
    (Equiv.sum_comp e (fun p => crossCount b s select (.inl p.val) j))
    (Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j))).trans (rowSum ..)

/-- For a diagonal row there are no packet contributions and one ordered singleton
scan gives the entire row. In particular the selected cut itself has zero width. -/
theorem diagonalRow_subtotal (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    (∑ k : SingleScan blocks (h*b) i a a,
        crossCount b s select (.inr (singleDiagRowEquiv blocks (h*b) i a k).val) j) =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  let g := singleDiagRowEquiv blocks (h*b) i a
  rw [Equiv.sum_comp g (fun z => crossCount b s select (.inr z.val) j)]
  have empty (p : Packet n d blocks) : itemRow i (.inl p : Item n d blocks (h*b)) ≠ Sym2.mk a a :=
    fun eq => packet_row_not_diag i p (eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  rw [← rowSum i j (Sym2.mk a a) (crossCount b s select),
    fiberSum (fun p : Packet n d blocks => itemRow i (.inl p : Item n d blocks (h*b)) = Sym2.mk a a)
      (fun p => crossCount b s select (.inl p) j)]
  simp [empty]

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyImage
section
/-! # Exact memory image of a row's accepted singleton intervals

The prefix sum ranges over the numeric trials of one ordered row. A failed
trial contributes zero; an accepted pair contributes all scalar offsets in
its padded interval. These are exactly the physical singleton slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.RowAccum Cube.Physical.Owned Finset

variable {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)

/-- The two full packed labels decoded at this ordered row trial. -/
def labels (t : Fin (singlePairTrials n d)) : ℕ × ℕ :=
  let u := (singleOrderedPairs i a b t).val
  ((finFunctionFinEquiv u.1).val, (finFunctionFinEquiv u.2).val)

/-- Contribution of one accepted trial to an individual addressed memory word. -/
def contribution (base bits : ℕ) (t : Fin (singlePairTrials n d)) (addr : ℕ) : ℕ :=
  if singleTrialValid i a b t then
    familyImage (fun _ => 0) base (n+1) d (labels i a b t).1 (labels i a b t).2 bits addr
  else 0

/-- Memory after processing the first `k` numeric trials. -/
def prefixImage (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) : ℕ :=
  before x + ∑ t ∈ range k, if ht : t < singlePairTrials n d then
    contribution i a b base bits ⟨t,ht⟩ x else 0

/-- Every earlier memory subtotal is bounded by every later one. -/
theorem prefix_le (base bits : ℕ) (before : ℕ → ℕ) {k l : ℕ} (h : k ≤ l) (x : ℕ) :
    prefixImage i a b base bits before k x ≤ prefixImage i a b base bits before l x :=
  Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) _

/-- A valid trial applies exactly the aggregate native family update. -/
theorem prefix_visit (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) =
      familyImage (prefixImage i a b base bits before t.val) base (n+1) d (labels i a b t).1
        (labels i a b t).2 bits := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv, familyImage, Nat.add_assoc]

/-- Failed label pairs consume no scalar-interval work and make no memory change. -/
theorem prefix_skip (base bits : ℕ) (before : ℕ → ℕ) (t : Fin (singlePairTrials n d))
    (hv : ¬singleTrialValid i a b t) :
    prefixImage i a b base bits before (t.val+1) = prefixImage i a b base bits before t.val := by
  funext x
  simp [prefixImage, sum_range_succ, t.isLt, contribution, hv]

/-- At a row word, the last prefix is the starting word plus the sum of
the actual physical crossing counts in this orientation. -/
theorem final_cut {blocks h K : ℕ} (base B s : ℕ) (before : ℕ → ℕ)
    (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    prefixImage i a b base (blocks*(h*B)) before (singlePairTrials n d) (base+j) =
      before (base+j) + ∑ k : SingleScan blocks (h*B) i a b,
        crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j := by
  classical
  rw [prefixImage, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  congr 1
  simp only [Fin.is_lt, dite_true, Fin.eta, contribution, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := singleTrialValid i a b) (Finset.univ.filter (singleTrialValid i a b)) (fun _ => by simp)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [familyImage, zero_add, Nat.le_add_right, Nat.add_lt_add_iff_left,j.isLt,and_self,
    ite_true, Nat.add_sub_cancel_left]
  let f := fun k : Fin (blocks*(h*B)) => crossCount B s select (.inr (singleOrderedEquiv blocks (h*B)
    i a b (t,k)).val) j
  have he (k : Fin (blocks*(h*B))) : f k = unequalDigit d (labels i a b t.val).1 (labels i a b t.val).2 j :=
    (unequalDigit_crossCount B s select (singleOrderedEquiv blocks (h*B) i a b (t,k)).val j).symm
  change _ = ∑ k, f k
  simp [he]

/-- Memory words outside the declared row are invariant under the whole ordered pass. -/
theorem final_outside (base bits : ℕ) (before : ℕ → ℕ) (k x : ℕ) (hx : x < base ∨ base+(n+1) ≤ x) :
    prefixImage i a b base bits before k x = before x := by
  apply Nat.add_eq_left.mpr
  apply sum_eq_zero
  intro t _
  split
  · simp [contribution, familyImage, show ¬(base ≤ x ∧ x < base+(n+1)) by omega]
  · rfl

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterVisits
section
/-! # The ordered packet and singleton streams of a declaration row

Packets appear in the order of the native mixed-radix trial counter. Each
accepted singleton pair contributes its bit offsets in increasing order
before the next pair starts. The two orientations of a strict row have
disjoint singleton streams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Owned
open scoped BigOperators

variable {n d : ℕ}

/-- The packet stream emitted by the ascending counter for this strict row. -/
def packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : List (Packet n d blocks) :=
  (List.finRange (packetTrials n d blocks)).filterMap (packetTrial i s)

/-- The two nested ascending native loops for one orientation of a singleton row. -/
def singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : List (SingleSlot n d blocks width) :=
  (List.finRange (singlePairTrials n d)).flatMap fun t =>
    (List.finRange (blocks*width)).filterMap (singleTrial i a b t)

/-- The counter obtained from the packet's remaining symbol pairs, orientation and block. -/
def packetOrdinal {blocks : ℕ} (i : Fin (n+1)) (p : Packet n d blocks) : Fin (packetTrials n d blocks) :=
  (packetDigits n d blocks).symm (((fun j => (p.1.1 (i.succAbove j)).val),p.1.2),p.2)

/-- The pair counter reconstructed by removing the grouping coordinate from the two labels. -/
def singleCounter {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : Fin (singlePairTrials n d) :=
  (singleOtherLabels n d).symm (i.removeNth z.1.val.1,i.removeNth z.1.val.2)

/-- The linear ordinal of the singleton in its two nested loops, with the bit offset varying fastest. -/
def singleOrdinal {blocks width : ℕ} (i : Fin (n+1)) (z : SingleSlot n d blocks width) : ℕ :=
  (singleCounter i z).val*(blocks*width)+z.2.val

private theorem packet_hit {blocks : ℕ} (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks))
    (p : Packet n d blocks) (h : packetTrial i s t = some p) : p.1.1 i = s ∧ packetOrdinal i p = t := by
  unfold packetTrial at h
  split at h
  · rename_i ht
    cases Option.some.inj h
    exact ⟨(packetRowEquiv i s ⟨t,ht⟩).property,congrArg Subtype.val ((packetRowEquiv i s).symm_apply_apply ⟨t,ht⟩)⟩
  · contradiction

private theorem single_hit {blocks width : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (j : Fin (blocks*width)) (z : SingleSlot n d blocks width) (h : singleTrial i a b t j = some z) :
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∧ singleCounter i z = t ∧ z.2 = j := by
  obtain ⟨hx,hj⟩ := (singleTrial_some_iff i a b t j z).mp h
  have hs := (singleOrderedPairs i a b t).property
  rw [hx] at hs
  refine ⟨hs,?_,hj.symm⟩
  change (singleOrderedPairs i a b).symm ⟨z.1.val,hs⟩ = t
  rw [← (show singleOrderedPairs i a b t = ⟨z.1.val,hs⟩ from Subtype.ext hx), Equiv.symm_apply_apply]

/-- A packet is emitted exactly on the strict row of its grouping symbols. -/
theorem mem_packetVisits (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) (p : Packet n d blocks) :
    p ∈ packetVisits blocks i s ↔ p.1.1 i = s := by
  simp only [packetVisits,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,ht⟩; exact (packet_hit i s t p ht).1
  · intro hp
    exact ((packetTrial_exactly_once (width := 0) i s p).mpr ((packet_itemRow_eq_iff i s p).mpr hp)).exists

/-- The ordered singleton scan emits precisely the slots with its designated source and destination symbols. -/
theorem mem_singleVisits (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ↔ z.1.val.1 i = a ∧ z.1.val.2 i = b := by
  simp only [singleVisits,List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨t,j,h⟩; exact (single_hit i a b t j z h).1
  · intro hz
    let x := (singleOrderedEquiv blocks width i a b).symm ⟨z,hz⟩
    have hx : singleOrderedEquiv blocks width i a b x = ⟨z,hz⟩ := Equiv.apply_symm_apply ..
    exact ⟨x.1.val,x.2,by simp only [singleTrial,dite_eq_left x.1.property,hx]⟩

/-- Every successive packet in the emitted list has a strictly larger actual trial ordinal. -/
theorem packetVisits_sorted (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    (packetVisits blocks i s).Pairwise (fun p q => packetOrdinal i p < packetOrdinal i q) := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro t u h p hp q hq
  rw [(packet_hit i s t p hp).2,(packet_hit i s u q hq).2]; exact h

/-- Both the outer pair counter and the inner bit scan preserve strict linear order. -/
theorem singleVisits_sorted (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (singleVisits blocks width i a b).Pairwise (fun z y => singleOrdinal i z < singleOrdinal i y) := by
  unfold singleVisits
  rw [List.pairwise_flatMap]
  constructor
  · intro t _
    apply (List.pairwise_lt_finRange _).filterMap
    intro j k hj z hz y hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hz
    obtain ⟨_,hu,hk'⟩ := single_hit i a b t k y hy
    simp only [singleOrdinal,ht,hu,hj',hk',Nat.add_lt_add_iff_left]
    exact hj
  · apply (List.pairwise_lt_finRange _).imp
    intro t u htu z hz y hy
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hz
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hy
    obtain ⟨_,ht,hj'⟩ := single_hit i a b t j z hj
    obtain ⟨_,hu,hk'⟩ := single_hit i a b u k y hk
    simp only [singleOrdinal,ht,hu,hj',hk']
    have hm := Nat.mul_le_mul_right (blocks*width) (show t.val+1 ≤ u.val from htu)
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left j.isLt _).trans_le (hm.trans (Nat.le_add_right ..))

/-- No packet can be emitted twice. -/
theorem packetVisits_nodup (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d) : (packetVisits blocks i s).Nodup :=
  (packetVisits_sorted blocks i s).imp fun h e => (ne_of_lt h) (congrArg (packetOrdinal i) e)

/-- No physical singleton bit can be emitted twice. -/
theorem singleVisits_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) : (singleVisits blocks width i a b).Nodup :=
  (singleVisits_sorted blocks width i a b).imp fun h e => (ne_of_lt h) (congrArg (singleOrdinal i) e)

/-- The two orientations taken together emit exactly the singletons of the unordered row. -/
theorem mem_singleVisits_append (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    z ∈ singleVisits blocks width i a b ++ singleVisits blocks width i b a ↔
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b := by
  rw [List.mem_append,mem_singleVisits,mem_singleVisits]
  exact Sym2.eq_iff.symm

/-- On a strict row the two orientations visit disjoint slots, so concatenating
both lists retains uniqueness. -/
theorem singleVisits_append_nodup (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    (singleVisits blocks width i a b ++ singleVisits blocks width i b a).Nodup := by
  refine List.nodup_append.mpr ⟨singleVisits_nodup ..,singleVisits_nodup ..,?_⟩
  intro z hz y hy e
  subst y
  exact hab (((mem_singleVisits ..).mp hz).1.symm.trans ((mem_singleVisits ..).mp hy).1)

private theorem visitSum {X R : Type*} [Fintype X] [DecidableEq X] [AddCommMonoid R]
    (xs : List X) (row : X → Prop) [DecidablePred row] (nd : xs.Nodup) (mem : ∀ x, x ∈ xs ↔ row x) (f : X → R) :
    (xs.map f).sum = ∑ x : {x // row x}, f x.val := by
  have hs : xs.toFinset = Finset.univ.filter row := by ext x; simp [mem x]
  rw [← List.sum_toFinset f nd,hs,Finset.sum_subtype (p := row) _ (fun _ => by simp) f]

/-- An additive observable on the emitted packet list equals its sum on the physical row subtype. -/
theorem packetVisits_sum {R : Type*} [AddCommMonoid R] (blocks : ℕ) (i : Fin (n+1)) (s : Symbols d)
    (f : Packet n d blocks → R) :
    ((packetVisits blocks i s).map f).sum = ∑ p : {p : Packet n d blocks // p.1.1 i = s}, f p.val :=
  visitSum _ _ (packetVisits_nodup blocks i s) (mem_packetVisits blocks i s) f

/-- An additive observable on the emitted singleton list equals its sum on the ordered physical row subtype. -/
theorem singleVisits_sum {R : Type*} [AddCommMonoid R] (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (f : SingleSlot n d blocks width → R) :
    ((singleVisits blocks width i a b).map f).sum =
      ∑ z : {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b}, f z.val :=
  visitSum _ _ (singleVisits_nodup blocks width i a b) (mem_singleVisits blocks width i a b) f

/-- The three consecutive strict-row streams contribute precisely the physical
row subtotal at every proposed cut coordinate. -/
theorem strictVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (sym : Symbols d) :
    ((packetVisits blocks i sym).map fun p => crossCount b s select (.inl p) j).sum +
      ((singleVisits blocks (h*b) i sym.val.1 sym.val.2).map fun z => crossCount b s select (.inr z) j).sum +
      ((singleVisits blocks (h*b) i sym.val.2 sym.val.1).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) j := by
  rw [← RowAccum.strictRow_subtotal b s select i j sym,packetVisits_sum,singleVisits_sum,singleVisits_sum,
    Nat.add_assoc,Fintype.sum_sum_type]
  congr 1
  · exact (Equiv.sum_comp (packetRowEquiv (blocks := blocks) i sym)
      (fun p => crossCount b s select (.inl p.val) j)).symm
  · exact congrArg₂ (· + ·)
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.1 sym.val.2)
        (fun z => crossCount b s select (.inr z.val) j)).symm
      (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i sym.val.2 sym.val.1)
        (fun z => crossCount b s select (.inr z.val) j)).symm

/-- One ordered singleton stream gives the entire diagonal-row subtotal. -/
theorem diagonalVisits_subtotal {blocks h K : ℕ} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (a : Fin d) :
    ((singleVisits blocks (h*b) i a a).map fun z => crossCount b s select (.inr z) j).sum =
      subtotals itemRow (crossCount b s select) i (Sym2.mk a a) j := by
  rw [← RowAccum.diagonalRow_subtotal b s select i j a,singleVisits_sum]
  exact (Equiv.sum_comp (singleOrderedEquiv blocks (h*b) i a a)
    (fun z => crossCount b s select (.inr z.val) j)).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyRow
section
/-! # Computing a complete ordered singleton row on the native team machine

The public row trial loop hands only accepted ordered pairs to the scalar
interval scanner. Its loop invariant gives the exact accumulated memory
image after every numeric trial, including empty intervals and skipped pairs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM Finset

/-- Complete native cut tally for one orientation of a singleton symbol pair. -/
def row (n : ℕ) : Code := Owned.rowLoop (Owned.singleCandidate n) family

/-- The candidate overhead is paid once per compressed label pair, while the
bit loop is entered only for singleton pairs at the specified orientation. -/
def rowCost {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (bits : ℕ) : ℕ :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 +
    if singleTrialValid i a b t then 5+bits*(13*(n+1)+7) else 1)) + 1

/-- All memory words after the actual native ordered row pass, starting
from any row subtotals. Only the numeric bound on final sums is needed. -/
theorem row_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ)
    (start : Owned.singleReady i a b 0 (.ofWords r m))
    (r5 : (r 5).val = n) (r9 : (r 9).val = base) (r21 : (r 21).val = bits)
    (fit : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w) (dim : n+1 < 2^w)
    (room : base+(n+1) ≤ 2^w) (cap : ∀ j < n+1,
      prefixImage i a b base bits (readings m) (singlePairTrials n d) (base+j) < 2^w) :
    TestRun pub macros (row n) r m (rowCost i a b bits) True fun z =>
      z.mem = prefixImage i a b base bits (readings m) (singlePairTrials n d) ∧
      ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val := by
  let img := prefixImage i a b base bits (readings m)
  let I (k : ℕ) (z : NatState) : Prop := z.reg 18 = k ∧ z.mem = img k ∧
    ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val
  have stable : Owned.stableLow I := by
    intro k z y hz lo mem
    exact ⟨(lo 18 (by decide)).trans hz.1, mem.trans hz.2.1,
      fun j hj h18 h20 => (lo j hj).trans (hz.2.2 j hj h18 h20)⟩
  obtain ⟨sr0,sr1,sr10,sr11,sr12,sr14,sr15,sr18,sr19⟩ := start
  have regs (k : ℕ) (z : NatState) (hz : I k z) : Owned.singleReady i a b k z :=
    ⟨(hz.2.2 0 (by decide) (by decide) (by decide)).trans sr0,
     (hz.2.2 1 (by decide) (by decide) (by decide)).trans sr1,
     (hz.2.2 10 (by decide) (by decide) (by decide)).trans sr10,
     (hz.2.2 11 (by decide) (by decide) (by decide)).trans sr11,
     (hz.2.2 12 (by decide) (by decide) (by decide)).trans sr12,
     (hz.2.2 14 (by decide) (by decide) (by decide)).trans sr14,
     (hz.2.2 15 (by decide) (by decide) (by decide)).trans sr15,
     hz.1,(hz.2.2 19 (by decide) (by decide) (by decide)).trans sr19⟩
  have next (t : Fin (singlePairTrials n d)) (z : NatState) (cursor : z.reg 18 = t.val)
      (mem : z.mem = img (t.val+1))
      (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → j ≠ 20 → z.reg j = (r j).val) :
      I (t.val+1) (Owned.increment 18 z) :=
    ⟨by simp [Owned.increment,cursor], mem,
      fun j hj h18 h20 => (Function.update_of_ne h18 ..).trans (low j hj h18 h20)⟩
  have visit (t : Fin (singlePairTrials n d)) (hv : singleTrialValid i a b t) (u : Bank w) (mm : Memory w)
      (ht : I t.val (.ofWords u mm)) (ha : Owned.singleAt i a b t (.ofWords u mm)) :
      TestRun pub macros family u mm (5+bits*(13*(n+1)+7)) True (Owned.nextAt I 18 t.val) := by
    have eqn := prefix_visit i a b base bits (readings m) t hv
    have hmem : readings mm = img t.val := ht.2.1
    let x := (labels i a b t).1
    let y := (labels i a b t).2
    have good (j : ℕ) (hj : j < n+1) : readings mm (base+j) + bits*Cube.RowAccum.unequalDigit d x y j < 2^w := by
      have hm := (prefix_le i a b base bits (readings m) t.isLt (base+j)).trans_lt (cap j hj)
      rw [eqn] at hm
      simpa only [hmem, img, familyImage,Nat.le_add_right,Nat.add_lt_add_iff_left,hj,and_self,ite_true,
        Nat.add_sub_cancel_left] using hm
    have h := family_run pub macros u mm base n d x y bits
      ((ht.2.2 0 (by decide) (by decide) (by decide)).trans sr0)
      ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1)
      ((ht.2.2 9 (by decide) (by decide) (by decide)).trans r9)
      ((ht.2.2 5 (by decide) (by decide) (by decide)).trans r5)
      ((ht.2.2 10 (by decide) (by decide) (by decide)).trans sr10) ha.1 ha.2
      ((ht.2.2 21 (by decide) (by decide) (by decide)).trans r21) (Nat.zero_lt_of_lt a.isLt) dim room good
    exact h.mono le_rfl Iff.rfl fun z hz => by
      have h18 := (hz.2 18 (by decide) (by decide)).trans ht.1
      refine ⟨(hz.2 1 (by decide) (by decide)).trans ((ht.2.2 1 (by decide) (by decide) (by decide)).trans sr1),
        h18, next t z h18 ?_ fun j hj h18 h20 => (hz.2 j hj h20).trans (ht.2.2 j hj h18 h20)⟩
      rw [hz.1,hmem]
      exact eqn.symm
  have skip (t : Fin (singlePairTrials n d)) (hv : ¬singleTrialValid i a b t) (z : NatState) (hz : I t.val z) :=
    next t z hz.1 (hz.2.1.trans (prefix_skip i a b base bits (readings m) t hv).symm) hz.2.2
  have zero : I 0 (.ofWords r m) := ⟨sr18,by ext k; simp [img,prefixImage,NatState.ofWords],
    fun _ _ _ _ => rfl⟩
  exact (Owned.singleRow_run pub macros i a b family (fun _ => 5+bits*(13*(n+1)+7))
    (fun _ => True) I stable regs fit labelFit visit skip r m zero).mono le_rfl (by simp) fun _ h => h.2

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISASingleTallyPhysical
section
/-! # Preparing one physical orientation and computing its subtotal

The ordered row traversal starts from two specified grouping symbols. Before
a scan the native code loads its radix powers and resets its candidate cursor.
The opposite orientation uses the same row array and swaps the two symbols.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d : ℕ}

/-- Persistent row metadata shared by the scans of both orientations. -/
structure Config (i : Fin (n+1)) (a b : Fin d) (rowBase bits : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  dim : z.reg 5 = n
  tail : z.reg 6 = d^n
  place : z.reg 7 = d^i.val
  row : z.reg 9 = rowBase
  radix : z.reg 10 = d
  left : z.reg 14 = a.val
  right : z.reg 15 = b.val
  count : z.reg 21 = bits

/-- Carry the configuration across a fragment preserving its registers. -/
theorem Config.transfer {i : Fin (n+1)} {a b : Fin d} {base bits : ℕ} {x y : NatState}
    (hx : Config i a b base bits x) (keep : ∀ r : Reg, r.val < 24 → r ≠ 18 → r ≠ 20 → y.reg r = x.reg r) :
    Config i a b base bits y :=
  ⟨(keep 0 (by decide) (by decide) (by decide)).trans hx.zero,
   (keep 1 (by decide) (by decide) (by decide)).trans hx.one,
   (keep 5 (by decide) (by decide) (by decide)).trans hx.dim,
   (keep 6 (by decide) (by decide) (by decide)).trans hx.tail,
   (keep 7 (by decide) (by decide) (by decide)).trans hx.place,
   (keep 9 (by decide) (by decide) (by decide)).trans hx.row,
   (keep 10 (by decide) (by decide) (by decide)).trans hx.radix,
   (keep 14 (by decide) (by decide) (by decide)).trans hx.left,
   (keep 15 (by decide) (by decide) (by decide)).trans hx.right,
   (keep 21 (by decide) (by decide) (by decide)).trans hx.count⟩

/-- Restore the ordered label loop's radix and dimensions and reset its cursor. -/
def reset : Code := .block [.copy 11 6,.copy 12 7,.copy 18 0,.binary .mul 19 11 11]

/-- Swap the endpoint groups before running the second orientation of a strict row. -/
def swap : Code := .block [.copy 50 14,.copy 14 15,.copy 15 50]

/-- The complete ordered orientation starting with the common metadata. -/
def oriented (n : ℕ) : Code := .seq reset (row n)

/-- Mathematical width contributed at a cut by the physical slots in this orientation. -/
def countAt {blocks K h : ℕ} (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a b : Fin d) (j : Fin (n+1)) : ℕ :=
  ∑ k : SingleScan blocks (h*B) i a b, crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual orientation computes precisely the physical singleton subtotal. -/
theorem oriented_run {blocks K h : ℕ} (i : Fin (n+1)) (a b : Fin d) (base B s : ℕ)
    (select : Packet n d blocks → Selector n K h) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (cap : ∀ j : Fin (n+1), readings m (base+j.val)+countAt B s select i a b j < 2^w) :
    BoundedRun pub mac (oriented n) r m (4+rowCost i a b (blocks*(h*B))) fun z =>
      Config i a b base (blocks*(h*B)) z ∧
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val)+countAt B s select i a b j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  let st := NatState.ofWords r m
  have safe : reset.fixedSafe w (readings pub) st := by
    simpa (config := {decide := true}) [reset,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,st,cfg.tail,singlePairTrials] using ctr
  apply (reset.runFixed pub mac r m safe).seq
  intro u mm hu
  have hu' : NatState.ofWords u mm = reset.fixedEval (readings pub) st := hu
  have hm : readings mm = readings m := congrArg NatState.mem hu'
  have c : Config i a b base (blocks*(h*B)) (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    constructor <;> simp (config := {decide := true}) [reset,Code.block,Code.fixedEval,Code.evalNat,st, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]
  have ready : Owned.singleReady i a b 0 (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    simp (config := {decide := true}) [Owned.singleReady,reset,Code.block,Code.fixedEval,Code.evalNat,
      st,addressOp,singlePairTrials, h0,h1,h6,h7,h10,h14,h15]
  have wordfit (j : ℕ) (hj : j < n+1) :
      prefixImage i a b base (blocks*(h*B)) (readings mm) (singlePairTrials n d) (base+j) < 2^w := by
    exact (final_cut i a b base B s (readings mm) select ⟨j,hj⟩).trans_lt (hm ▸ cap ⟨j,hj⟩)
  apply ((row_run pub mac u mm i a b base (blocks*(h*B)) ready c.dim c.row c.count
    ctr labelFit dim room wordfit).complete trivial).mono le_rfl
  intro z hz
  refine ⟨c.transfer hz.2, fun j => ?_, fun x hx => ?_⟩
  · rw [hz.1,hm]
    exact final_cut i a b base B s (readings m) select j
  · rw [hz.1,hm]
    exact final_outside i a b base (blocks*(h*B)) (readings m) (singlePairTrials n d) x hx

/-- The reverse orientation reuses the same subtotal array and all numeric metadata. -/
theorem swap_run (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base bits (.ofWords r m)) :
    BoundedRun pub mac swap r m 3 fun z => Config i b a base bits z ∧ z.mem = readings m := by
  apply (swap.runFixed pub mac r m (by simp [swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
  rintro z rfl
  refine ⟨?_,rfl⟩
  rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
  constructor <;> simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCableAddress
section
/-! # The native ordered label-pair address recovers the actual packet end

The kind bit distinguishes singletons. For a full pair, dividing the cable
ordinal by the block width selects the packet's block, and the remaining
ordinal selects its demand bit. The first label comparison gives the orientation
and the remaining comparisons give the actual antipodal vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open PairDirectory Physical Tally VPVNP.MotifBase

variable {n d blocks width : ℕ}

/-- Little-endian code of a product-alphabet label. -/
def code {a : ℕ} (x : Label a d) : ℕ := (finFunctionFinEquiv x).val

/-- The native digit used at each coordinate is the corresponding label symbol. -/
theorem code_digit {a : ℕ} (x : Label a d) (j : Fin a) : digit d (code x) j.val = (x j).val :=
  VertexIndex.digit_number x j

/-- The kind flag of the native pair directory detects exactly the physical full pairs. -/
theorem code_kind (u v : Label (n+1) d) : kind d (code u) (code v) (n+1) = 1 ↔ ∀ j, u j ≠ v j := by
  rw [kind_one_iff]
  constructor
  · intro h j he
    exact h j j.isLt (by rw [code_digit,code_digit,he])
  · intro h j hj he
    let k : Fin (n+1) := ⟨j,hj⟩
    exact h k (Fin.ext ((code_digit u k).symm.trans (he.trans (code_digit v k))))

private theorem flip_code (u v : Label (n+1) d) (j : Fin (n+1)) :
    flip d (code u) (code v) j.val = (decide (v j < u j)).toNat := by
  rw [PairDirectory.flip,code_digit,code_digit]
  rfl

private theorem boxDigit (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (j : Fin (n+1)) :
    (finProdFinEquiv (((fullPairEquiv _ _) ⟨(u,v),full⟩).1 j).val).val =
      pairDigit d (code u) (code v) j.val := by
  rw [pairDigit,code_digit,code_digit]
  rcases lt_or_gt_of_ne (full j) with lt | gt
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_left lt,min_eq_left (show (u j).val ≤ (v j).val from lt.le),max_eq_right (show (u j).val ≤ (v j).val from lt.le)]
    ring
  · change ((if h : u j < v j then _ else _) : Symbols d).val.2.val +
        d*((if h : u j < v j then _ else _) : Symbols d).val.1.val = _
    rw [dite_eq_right gt.not_gt,min_eq_right (show (v j).val ≤ (u j).val from gt.le),max_eq_left (show (v j).val ≤ (u j).val from gt.le)]
    ring

/-- The block-zero field of a directory row plus the block number is the
stable global packet ordinal used by the team ownership scan. -/
theorem packet_rank (u v : Label (n+1) d) (full : ∀ j, u j ≠ v j) (block : Fin blocks) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    Physical.Owned.packetIndex ((parts.1,parts.2 0),block) =
      firstPacketIndex d (code u) (code v) (n+1) blocks + block.val := by
  intro parts
  unfold Physical.Owned.packetIndex firstPacketIndex
  have rank : (finFunctionFinEquiv (fun j => finProdFinEquiv (parts.1 j).val)).val =
      cubeRank d (code u) (code v) (n+1) := by
    rw [finFunctionFinEquiv_apply,cubeRank,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (· * (d*d)^j.val) (boxDigit u v full j)
  have orient : (parts.2 0).toNat = orientation d (code u) (code v) (n+1) := by
    simp only [orientation,Nat.succ_ne_zero,ite_false]
    exact (flip_code u v 0).symm
  change (_*2 + (parts.2 0).toNat)*blocks+block.val = _
  rw [rank,orient]

/-- The numeric vertex field is the corner supplied to the concrete antipodal table. -/
theorem vertex_rank (u v : Label (n+1) d) :
    (vertexOrder n (fun j => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val =
      vertexNo d (code u) (code v) (n+1) := by
  change (finFunctionFinEquiv (fun j : Fin n => finTwoEquiv.symm (decide (v j.succ < u j.succ)))).val = _
  rw [finFunctionFinEquiv_apply,vertexNo,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  simp only [Fin.val_zero,ite_eq_left,zero_add,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fin.val_succ,flip_code]
  have hb (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  rw [hb]

/-- Exact split at a full pair, including source orientation, the ordinal quotient,
the corner, and the within-block bit. -/
theorem split_full (u v : Label (n+1) d) (j : Fin (blocks*width)) (full : ∀ k, u k ≠ v k) :
    let parts := fullPairEquiv _ _ ⟨(u,v),full⟩
    splitSlot n d blocks width ((u,v),j) =
      .inl (((parts.1,parts.2 0),(finProdFinEquiv.symm j).1),
        (fun i => finTwoEquiv.symm (parts.2 i.succ)),(finProdFinEquiv.symm j).2) := by
  intro parts
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_pos (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) full]
  rfl

/-- At a repeated symbol the native slot is the same singleton bit at both ends. -/
theorem split_single (u v : Label (n+1) d) (j : Fin (blocks*width)) (single : ¬∀ k, u k ≠ v k) :
    splitSlot n d blocks width ((u,v),j) = .inr (⟨(u,v),single⟩,j) := by
  simp only [splitSlot,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    Equiv.sumCompl_symm_apply_of_neg (a := (u,v)) (p := fun q : Label (n+1) d × Label (n+1) d => ∀ k, q.1 k ≠ q.2 k) single]
  rfl

/-- Address read by a native cell-copy instruction or a padding-bit guard. -/
def address (d axes blocks width packetBank bankWidth selectors singleBank u v ordinal : ℕ) (dst : Bool) : ℕ :=
  if kind d u v axes = 1 then
    packetBank+(firstPacketIndex d u v axes blocks + ordinal/width)*bankWidth+
      (selectors+(2*vertexNo d u v axes + dst.toNat)*width+ordinal%width)
  else singleBank+(u*d^axes+v)*(blocks*width)+ordinal

/-- The emitted arithmetic address equals the reservation of the genuine singleton or packet demand end. -/
theorem address_eq_split {h b K s : ℕ} (packetBank singleBank : ℕ) (dst : Bool)
    (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
    address d (n+1) blocks (h*b) packetBank (bankWidth n b h K s) (selectorWidth n K h)
      singleBank (code u) (code v) j.val dst =
      match splitSlot n d blocks (h*b) ((u,v),j) with
      | .inl (p,a,k) => packetBank+Physical.Owned.packetIndex p*bankWidth n b h K s+
          demandOffset n b h K (a,dst) k
      | .inr single => singleBank+(code single.1.val.1*d^(n+1)+code single.1.val.2)*(blocks*(h*b))+single.2.val := by
  by_cases full : ∀ k, u k ≠ v k
  · rw [split_full u v j full,address,ite_eq_left ((code_kind u v).mpr full)]
    simp only [packet_rank,demandOffset,endOrder_val]
    change _ = packetBank+(firstPacketIndex d (code u) (code v) (n+1) blocks+j.val/(h*b))*_+
      (selectorWidth n K h+(dst.toNat+2*(vertexOrder n (fun i => finTwoEquiv.symm (decide (v i.succ < u i.succ)))).val)*(h*b)+j.val%(h*b))
    rw [vertex_rank]
    ring
  · rw [split_single u v j full,address,ite_eq_right (fun e => full ((code_kind u v).mp e))]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterHostPins
section
/-! # Owned packet banks and the original padded host ends

A team needs only the bits at its own endpoint labels. The directed interval
table marks the beginning of the unused suffix of each ordered label pair.
Consequently checking those suffix words in the actual owner banks gives the
two zero factors of the physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostAddress

open Crossing Physical NativeIntervals Tally VPVNP.MotifBase

variable {n d blocks b h K s : ℕ} {Team : Type*}

/-- Physical owner of the original endpoint, at the chosen grouping coordinate. -/
def endOwner (i : Fin (n+1)) (team : Fin d → Team) (dst : Bool)
    (u : Label (n+1) d × Label (n+1) d) : Team := team (if dst then u.2 i else u.1 i)

/-- The actual words supplied by the singleton and owned packet scatters at both endpoint labels. -/
structure EndBanks (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ)
    (mem : Team → ℕ → ℕ) (single : SingleSlot n d blocks (h*b) → Bool)
    (ends : Packet n d blocks → Ends n → Fin (h*b) → Bool) (K s : ℕ) : Prop where
  /-- A retained singleton is available to each of its endpoint owners. -/
  singleton : ∀ (q : SingleSlot n d blocks (h*b)) (side : Bool),
    let t := endOwner i team side q.1.val
    mem t (singles t + (code q.1.val.1*d^(n+1)+code q.1.val.2)*(blocks*(h*b))+q.2.val) = (single q).toNat
  /-- A packet's demand bit is available in the group owning its attached cube vertex. -/
  demand : ∀ (p : Packet n d blocks) (v : Vertex n) (side : Bool) (j : Fin (h*b)),
    let t := team (vertexLabel p (if side then stop v else start v) i)
    mem t (pack t + Owned.packetIndex p*bankWidth n b h K s + demandOffset n b h K (v,side) j) =
      (ends p (v,side) j).toNat

/-- The public three-field directory and native arithmetic access the actual source bit of an original endpoint. -/
theorem EndBanks.read {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i team pack singles mem single ends K s)
    (u v : Label (n+1) d) (ord : Fin (blocks*(h*b))) (side : Bool) :
    let t := endOwner i team side (u,v)
    mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
      (singles t) (code u) (code v) ord.val side) =
      (readEnd single ends side ((u,v),ord)).toNat := by
  intro t
  rw [address_eq_split,readEnd]
  cases hs : splitSlot n d blocks (h*b) ((u,v),ord) with
  | inr q =>
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have hp : (u,v) = q.1.val := congrArg Prod.fst back
    simpa only [t,hp] using banks.singleton q side
  | inl z =>
    obtain ⟨p,v',j⟩ := z
    have back := congrArg (splitSlot n d blocks (h*b)).symm hs
    rw [Equiv.symm_apply_apply] at back
    have labels := (congrArg Prod.fst back).trans (inverseSlot_labels p v' j)
    change (u,v) = _ at labels
    have own : t = team (vertexLabel p (if side then stop v' else start v') i) := by
      change endOwner i team side (u,v) = _
      rw [labels]
      cases side <;> rfl
    rw [own]
    exact banks.demand p v' side j

/-- The native zero tests for all teams, on the actual shared-memory table of directed live widths. -/
def TailTests (i : Fin (n+1)) (team : Fin d → Team) (pack singles : Team → ℕ) (K s h b blocks : ℕ)
    (mem : Team → ℕ → ℕ) (used : ℕ → ℕ) : Prop :=
  ∀ t (u v : Label (n+1) d) (side : Bool), endOwner i team side (u,v) = t →
    ∀ j : Fin (blocks*(h*b)), used (code u*d^(n+1)+code v) ≤ j.val →
      mem t (address d (n+1) blocks (h*b) (pack t) (bankWidth n b h K s) (selectorWidth n K h)
        (singles t) (code u) (code v) j.val side) = 0

/-- Physical zero tests are exactly the host's two pins for every unoccupied padded slot.
The width readout is the result of the verified native interval pass. -/
theorem tailTests_iff {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin l.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = l.alphabet}
    (rows : PhysicalRows N cell l before ord row cells label (productCode n d l.alphabet hz))
    (image : l.Image before l.count dir) (cap)
    {i : Fin (n+1)} {team : Fin d → Team} {pack singles : Team → ℕ}
    {mem : Team → ℕ → ℕ} {single : SingleSlot n d blocks (h*b) → Bool}
    {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool} (banks : EndBanks i team pack singles mem single ends K s) :
    TailTests i team pack singles K s h b blocks mem (fun k => dir (l.widths+k)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false := by
  have missing (u v : Label (n+1) d) (j : Fin (blocks*(h*b))) :
      ((u,v),j) ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap) ↔
        dir (l.widths + (code u*d^(n+1)+code v)) ≤ j.val := by
    rw [mem_range_packedSlot_iff,not_lt,← rows.image_load image (u,v)]
    have he : pairCode (productCode n d l.alphabet hz) (u,v) = code u*d^(n+1)+code v := by
      change (finFunctionFinEquiv u).val*l.alphabet+(finFunctionFinEquiv v).val = _
      rw [← hz]
      rfl
    rw [he]
  constructor
  · intro tests q hq
    obtain ⟨⟨u,v⟩,j⟩ := q
    have both (side : Bool) : readEnd single ends side ((u,v),j) = false := by
      have hz := (banks.read u v j side).symm.trans (tests _ u v side rfl j ((missing u v j).mp hq))
      simpa using hz
    exact ⟨both false,both true⟩
  · intro pins t u v side own j hj
    subst t
    rw [banks.read]
    obtain ⟨src,dst⟩ := pins ((u,v),j) ((missing u v j).mpr hj)
    cases side <;> simp [src,dst]

end Cube.HostAddress

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingLayout
section
/-! # Runtime header and arithmetic layout for the physical padding check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM HostScatter

/-- Public quantities cached once, prior to traversing the directed label pairs. -/
structure Layout where
  /-- Address of the public RAM frame. -/
  frame : ℕ
  /-- Number of symbols at the selected product axis. -/
  groups : ℕ
  /-- Number of whole product labels. -/
  labels : ℕ
  /-- Positional radix power at the selected axis. -/
  place : ℕ
  /-- Base of the symbol-to-team owner table. -/
  owners : ℕ
  /-- Base of the actual occupied-width table for directed bins. -/
  widths : ℕ
  /-- Base of the three-word kind, packet and vertex directory. -/
  triples : ℕ
  /-- Base of the resident singleton bit bank. -/
  singles : ℕ
  /-- Base of the resident packet bit banks. -/
  packets : ℕ
  /-- Number of packet-sized blocks allocated per bin. -/
  blocks : ℕ
  /-- Width of one reserved block. -/
  bc : ℕ
  /-- Distance between successive packet banks. -/
  bankWidth : ℕ
  /-- Selector prefix before the first demand lane. -/
  selectorWidth : ℕ
  /-- Numeric identifier of the executing team. -/
  team : ℕ

/-- Cache contents decoded from the published frame and declaration. -/
def Layout.fromFrame (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let H := m (frame+63)
  ⟨frame,m (frame+59),m (frame+56),m (m (frame+62)+m (H+5)),m (frame+77),m (frame+57),m (frame+91),
    m (frame+88),m (H+8),m (H+7),m (frame+61),m (frame+93),m (frame+94),m frame⟩

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.labels*l.labels

/-- Size of the reserved directed bin. -/
def Layout.stride (l : Layout) := l.blocks*l.bc

/-- Input and output owner read the source and target digits respectively. -/
def Layout.label (l : Layout) (key : ℕ) (side : Bool) := if side then key%l.labels else key/l.labels

/-- Physical address of the group-owner lookup. -/
def Layout.ownerAt (l : Layout) (key : ℕ) (side : Bool) := l.owners+(l.label key side/l.place)%l.groups

/-- Physical group assignment of the selected endpoint. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) := m (l.ownerAt key side)

/-- The cached physical host address routine is applied from the occupied width to
the end of this bin. Its destination is unused by this read-only verification. -/
def Layout.fields (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) : BitFields :=
  let used := m (l.widths+key)
  let metadata := l.triples+3*key
  ⟨l.stride-used,key,used,m metadata,m (metadata+1),m (metadata+2),side.toNat,0,
    l.singles,l.packets,l.blocks,l.bc,l.bankWidth,l.selectorWidth⟩

/-- Shared native register cache that survives both endpoint checks and cursor updates. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=3 ∧ z.reg 4=l.groups ∧ z.reg 5=l.count ∧
  z.reg 6=l.place ∧ z.reg 7=l.labels ∧ z.reg 8=l.owners ∧ z.reg 9=l.widths ∧ z.reg 11=l.triples ∧
  z.reg 12=l.singles ∧ z.reg 24=l.packets ∧ z.reg 25=l.blocks ∧ z.reg 26=l.bc ∧ z.reg 27=l.bankWidth ∧
  z.reg 28=l.selectorWidth ∧ z.reg 29=l.team

/-- Word bounds on the genuinely executed directory arithmetic and physical bit reads. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  groups : 0 < l.groups
  place : 0 < l.place
  labels : 0 < l.labels
  count : l.count < 2^w
  stride : l.stride < 2^w
  owner : ∀ key < l.count, ∀ side, l.ownerAt key side < 2^w
  widthAddress : ∀ key < l.count, l.widths+key < 2^w
  tripleAddress : ∀ key < l.count, l.triples+3*key+2 < 2^w
  used : ∀ key < l.count, m (l.widths+key) ≤ l.stride
  bits : ∀ key < l.count, ∀ side, l.owner m key side = l.team → (l.fields m key side).Fits w

/-- All owned endpoints pass the actual zero tests on every unused physical slot. -/
def Layout.Valid (l : Layout) (m : ℕ → ℕ) : Prop :=
  ∀ key < l.count, ∀ side, l.owner m key side = l.team →
    ∀ j < (l.fields m key side).width, m ((l.fields m key side).source j) = 0

/-- Number of physical padding slots actually assigned to this team and endpoint. -/
def Layout.assigned (l : Layout) (m : ℕ → ℕ) (key : ℕ) (side : Bool) :=
  if l.owner m key side = l.team then (l.fields m key side).width else 0

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingTail
section
/-! # The native suffix checks test every physical padding pin

The runtime cursor enumerates all pairs of product labels. Its two owner lookups
recover the two endpoints' group owners. At each owner the resident kind, first
packet, and vertex fields give the same singleton or demand-bit address as the
physical host contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open HostAddress VPVNP.MotifBase Tally

variable {Team : Type*} {n d blocks b h K s : ℕ}

/-- Three actual directory words used at every product-label pair. -/
def TripleWords (n d blocks table : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Label (n+1) d,
    let a := table+3*(code u*d^(n+1)+code v)
    mem a = PairDirectory.kind d (code u) (code v) (n+1) ∧
      mem (a+1) = PairDirectory.firstPacketIndex d (code u) (code v) (n+1) blocks ∧
      mem (a+2) = PairDirectory.vertexNo d (code u) (code v) (n+1)

/-- Read the three fields directly from the verified image of the native directory pass. -/
theorem tripleWords_of_image {dir : PairDirectory.Layout} {orig mem : ℕ → ℕ}
    (image : PairDirectory.Image dir orig dir.count mem) (axes : dir.axes = n+1) :
    TripleWords n dir.d dir.blocks dir.table mem := by
  intro u v
  have z : dir.Z = dir.d^(n+1) := by simp [PairDirectory.Layout.Z,axes]
  have lt (x : Label (n+1) dir.d) : code x < dir.Z := z ▸ (finFunctionFinEquiv x).isLt
  simpa only [z,axes] using image.lookup (code u) (code v) (lt u) (lt v)

/-- Identification of a team's actual padding cache and memory tables with the
physical grouping, banks and occupied-width array. -/
structure TailHeader (i : Fin (n+1)) (group : Fin d → Team) (number : Team ↪ ℕ)
    (t : Team) (l : Layout) (mem used : ℕ → ℕ) (blocks b h K s : ℕ) : Prop where
  /-- Product alphabet size, radix, and selected coordinate place. -/
  alphabet : l.labels = d^(n+1) ∧ l.groups = d ∧ l.place = d^i.val
  /-- Native bin and packet bank shape. -/
  banks : l.blocks = blocks ∧ l.bc = h*b ∧ l.bankWidth = bankWidth n b h K s ∧
    l.selectorWidth = selectorWidth n K h
  /-- The physical site number stored in the public cache. -/
  site : l.team = number t
  /-- The owner table stores the physical team for every symbol of this coordinate. -/
  owners : ∀ g : Fin d, mem (l.owners+g.val) = number (group g)
  /-- The occupied-width words are those of the actual directed interval table. -/
  widths : ∀ key < l.count, mem (l.widths+key) = used key
  /-- Kind, first packet and vertex read from the actual native pair directory. -/
  triples : TripleWords n d blocks l.triples mem

theorem key_lt (u v : Label (n+1) d) :
    code u*d^(n+1)+code v < d^(n+1)*d^(n+1) := by
  have hu := Nat.mul_le_mul_right (d^(n+1)) (finFunctionFinEquiv u).isLt
  rw [Nat.succ_mul] at hu
  exact (Nat.add_lt_add_left (finFunctionFinEquiv v).isLt _).trans_le hu

private theorem key_parts (u v : Label (n+1) d) :
    (code u*d^(n+1)+code v)/d^(n+1) = code u ∧ (code u*d^(n+1)+code v)%d^(n+1) = code v := by
  have hv : code v < d^(n+1) := (finFunctionFinEquiv v).isLt
  rw [Nat.mul_comm (code u),Nat.mul_add_div (Nat.zero_lt_of_lt hv),Nat.div_eq_of_lt hv,
    Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hv]
  exact ⟨rfl,rfl⟩

theorem key_surj {k : ℕ} (hk : k < d^(n+1)*d^(n+1)) :
    ∃ u v : Label (n+1) d, code u*d^(n+1)+code v = k := by
  have pos : 0 < d^(n+1) := by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at hk
  let u : Fin (d^(n+1)) := ⟨k/d^(n+1),(Nat.div_lt_iff_lt_mul pos).2 hk⟩
  let v : Fin (d^(n+1)) := ⟨k%d^(n+1),Nat.mod_lt _ pos⟩
  refine ⟨finFunctionFinEquiv.symm u,finFunctionFinEquiv.symm v,?_⟩
  simp only [HostAddress.code,Equiv.apply_symm_apply,u,v]
  exact Nat.div_add_mod' ..

private theorem kind_cases (d u v axes : ℕ) :
    PairDirectory.kind d u v axes = 0 ∨ PairDirectory.kind d u v axes = 1 := by
  induction axes with
  | zero => exact Or.inr rfl
  | succ a ih => rw [PairDirectory.kind]; split <;> simp_all

variable {i : Fin (n+1)} {group : Fin d → Team} {number : Team ↪ ℕ}
  {t : Team} {l : Layout} {mem used : ℕ → ℕ}

/-- The integer digit read in register 33 belongs to the same owner as the native
endpoint of the original label pair. -/
theorem TailHeader.owner_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) :
    l.owner mem (code u*d^(n+1)+code v) side = number (endOwner i group side (u,v)) := by
  obtain ⟨hd,hg,hp⟩ := header.alphabet
  obtain ⟨hu,hv⟩ := key_parts u v
  cases side <;> simp only [Layout.owner,Layout.ownerAt,Layout.label,endOwner,Bool.false_eq_true,
    ↓reduceIte,hd,hg,hp,hu,hv]
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit u i)).trans (header.owners (u i))
  · exact (congrArg (fun k => mem (l.owners+k)) (code_digit v i)).trans (header.owners (v i))

/-- At the computed suffix index, the native cache reads the same bit address as the
singleton or antipodal packet of the physical host. -/
theorem TailHeader.source_eq (header : TailHeader i group number t l mem used blocks b h K s)
    (u v : Label (n+1) d) (side : Bool) (j : ℕ) :
    (l.fields mem (code u*d^(n+1)+code v) side).source j =
      address d (n+1) blocks (h*b) l.packets (bankWidth n b h K s) (selectorWidth n K h)
        l.singles (code u) (code v) (used (code u*d^(n+1)+code v)+j) side := by
  obtain ⟨hk,hf,hv⟩ := header.triples u v
  have lt := key_lt u v
  have hw := header.widths _ (show _ < l.count by simpa [Layout.count,header.alphabet.1] using lt)
  obtain ⟨hb,hbc,hbw,hs⟩ := header.banks
  rcases kind_cases d (code u) (code v) (n+1) with kind | kind <;>
    simp [Layout.fields,HostScatter.BitFields.source,address,hw,hk,hf,hv,hb,hbc,hbw,hs,kind]
  simp only [Nat.add_assoc]

/-- Across every actual team, passing the numeric directory scans is equivalent to
checking both owners of every unoccupied ordinal in the original product-label bins. -/
theorem valid_iff_tailTests {layout : Team → Layout} {memory : Team → ℕ → ℕ}
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t) used blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔ TailTests i group (fun t => (layout t).packets)
      (fun t => (layout t).singles) K s h b blocks memory used := by
  have width (t : Team) (k : ℕ) (hk : k < (layout t).count) (side : Bool) :
      ((layout t).fields (memory t) k side).width = blocks*(h*b)-used k := by
    simp [Layout.fields,Layout.stride,(headers t).banks.1,(headers t).banks.2.1,(headers t).widths k hk]
  constructor
  · intro tests t u v side own j hj
    let k := code u*d^(n+1)+code v
    change used k ≤ j.val at hj
    have hk : k < (layout t).count := by simpa [k,Layout.count,(headers t).alphabet.1] using key_lt u v
    have owner := ((headers t).owner_eq u v side).trans ((congrArg number own).trans (headers t).site.symm)
    have run := tests t k hk side owner (j.val-used k) (by rw [width t k hk side]; have := j.isLt; omega)
    rw [(headers t).source_eq u v side] at run
    simpa only [← show k = code u*d^(n+1)+code v from rfl,Nat.add_sub_of_le hj] using run
  · intro tests t k hk side owner j hj
    have bound : k < d^(n+1)*d^(n+1) := by simpa [Layout.count,(headers t).alphabet.1] using hk
    obtain ⟨u,v,rfl⟩ := key_surj bound
    rw [(headers t).source_eq u v side]
    refine tests t u v side ?_ ⟨_,?_⟩ ?_
    · apply number.injective
      exact ((headers t).owner_eq u v side).symm.trans (owner.trans (headers t).site)
    · rw [width _ _ hk side] at hj
      omega
    · exact Nat.le_add_right ..

open Crossing Physical NativeIntervals

/-- With the true directed interval image and scattered endpoint banks, the native
checks are precisely both zero pins outside the embedded live cable intervals. -/
theorem valid_iff_pins {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {interval : NativeIntervals.Layout}
    {before dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin m ↪o Fin interval.count}
    {cells : Cell ↪ ℕ} {label : Cell → Label (n+1) d} {hz : d^(n+1) = interval.alphabet}
    (rows : PhysicalRows N cell interval before ord row cells label (productCode n d interval.alphabet hz))
    (image : interval.Image before interval.count dir) (cap)
    {layout : Team → Padding.Layout} {memory : Team → ℕ → ℕ}
    {single : SingleSlot n d blocks (h*b) → Bool} {ends : Packet n d blocks → Ends n → Fin (h*b) → Bool}
    (banks : EndBanks i group (fun t => (layout t).packets) (fun t => (layout t).singles) memory single ends K s)
    (headers : ∀ t, TailHeader i group number t (layout t) (memory t)
      (fun k => dir (interval.widths+k)) blocks b h K s) :
    (∀ t, (layout t).Valid (memory t)) ↔
      ∀ q ∉ Set.range (packedSlotEmbedding N cell ord label blocks (h*b) cap),
        readEnd single ends false q = false ∧ readEnd single ends true q = false :=
  (valid_iff_tailTests headers).trans (tailTests_iff rows image cap banks)

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingStage
section
/-! # Loading the endpoint owner and the directed-bin padding interval

The lookup decodes the source or target digit of the ordered-pair index. The cache
then loads the width and three consecutive metadata words and uses the occupied
width as the first padding ordinal.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM HostScatter

/-- Select the label of this end and look up the group owner for the native axis. -/
def ownerStep (side : Bool) : Code := .block [
  .binary (if side then .mod else .div) 33 13 7, .binary .div 33 33 6,
  .binary .mod 33 33 4, .binary .add 33 8 33, .load 33 33]

/-- Fill the native bit-checker registers with the unused suffix of one bin. -/
def cacheStep (side : Bool) : Code := .block [
  .binary .add 34 9 13, .load 17 34, .binary .mul 15 25 26, .binary .sub 15 15 17, .copy 16 13,
  .binary .mul 34 3 13, .binary .add 34 11 34, .load 18 34, .binary .add 34 34 1, .load 19 34,
  .binary .add 34 34 1, .load 20 34, .copy 21 (if side then 1 else 0), .copy 22 0]

/-- Actual owner lookup from the chosen axis digit, preserving the public cache, directory
index and all memory words. -/
theorem run_ownerStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (ownerStep side) s m (ownerStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ z.reg 33 = l.owner (readings m) key side ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have ha := fit.owner key hk side
  have safe : (ownerStep side).fixedSafe w (readings pub) z := by
    cases side <;> simpa (config := {decide := true})
      [ownerStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,addressOp,idx,r4,r6,r7,r8,fit.groups,fit.labels,fit.place,Layout.ownerAt,Layout.label] using ha
  apply ((ownerStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((ownerStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [ownerStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.owner,Layout.ownerAt,
      Layout.label,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,idx,z] <;> simp [NatState.ofWords]

set_option maxHeartbeats 1200000 in
/-- Actual register contents for the entire directed-bin suffix. Its width is the
bin capacity minus the occupied width read from the live width array. -/
theorem run_cacheStep {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) {key : ℕ} (hk : key < l.count) (side : Bool) (s : Bank w) (m : Memory w)
    (fit : l.Fits w (readings m)) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = key) :
    BoundedRun pub mac (cacheStep side) s m (cacheStep side).slots
      (fun z => l.Ready z ∧ z.reg 13 = key ∧ (l.fields (readings m) key side).Ready z ∧ z.mem = readings m) := by
  let z := NatState.ofWords s m
  change l.Ready z at ready
  change z.reg 13 = key at idx
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29⟩ := ready
  have triple := fit.tripleAddress key hk
  have used : z.mem (l.widths+key) ≤ l.blocks*l.bc := fit.used key hk
  have stride : l.blocks*l.bc < 2^w := fit.stride
  have safe : (cacheStep side).fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [cacheStep,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,idx,r1,r3,r9,r11,r25,r26,
      fit.widthAddress key hk,stride,used]
    omega
  apply ((cacheStep side).runFixed pub mac s m safe).mono le_rfl
  rintro _ rfl
  change l.Ready ((cacheStep side).fixedEval (readings pub) z) ∧ _
  cases side <;> simp (config := {decide := true})
    [cacheStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,Layout.Ready,Layout.fields,Layout.stride,
      BitFields.Ready,BitFields.read,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r11,r12,r24,r25,r26,r27,r28,r29,
      idx,z] <;> simp [NatState.ofWords]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingSetup
section
/-! # Loading the padding verifier from the genuine RAM frame and powers table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM


/-- Load all fixed bases, the exponent at the selected axis, and the number of
ordered label pairs. The caller supplies only the original shared frame address. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2, .constant 3 3,
  readFrame 4 62 63 59, readFrame 7 62 63 56, .binary .mul 5 7 7,
  readFrame 8 62 63 77, readFrame 9 62 63 57, readFrame 11 62 63 91,
  readFrame 12 62 63 88, readFrame 6 62 63 62, readFrame 27 62 63 63,
  SharedRows.indirect 34 5, .binary .add 6 6 34, .load 6 6,
  SharedRows.indirect 24 8, SharedRows.indirect 25 7,
  readFrame 26 62 63 61, readFrame 27 62 63 93, readFrame 28 62 63 94, readFrame 29 62 63 0]

/-- Actual frame, declaration and selected powers-table addresses are representable. -/
structure HeaderFits (w frame : ℕ) (mem : ℕ → ℕ) : Prop where
  frameEnd : frame+94 < 2^w
  declarationEnd : mem (frame+63)+8 < 2^w
  selectedPower : mem (frame+62)+mem (mem (frame+63)+5) < 2^w
  pairs : mem (frame+56)*mem (frame+56) < 2^w

set_option maxHeartbeats 800000 in
/-- The genuine startup instructions populate the register cache from the supplied
memory image, leaving all its words intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : ℕ) (atFrame : readings pub 0=frame)
    (room : HeaderFits w frame (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z =>
      (Layout.fromFrame frame (readings m)).Ready z ∧ z.mem=readings m) := by
  obtain ⟨endFrame,header,power,pairs⟩ := room
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 94) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [atFrame]; omega)
  have hw : w ≠ 0 := by rintro rfl; norm_num at endFrame
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,readFrame_fixedEval,SharedRows.indirect,NatState.ofWords,atFrame,addressOpFits,addressOp,hw,fs]
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [Layout.Ready,Layout.fromFrame,Layout.count,setup,Code.block,Code.fixedEval,
    Code.evalNat,readFrame_fixedEval,SharedRows.indirect_eval,NatState.ofWords,atFrame,addressOp]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0308x1
section


-- SOURCE OAI.Computability.BorderVNP.CubeGroupNativeCheckedRun
section
/-! # Clocked accepting execution of the native group allocation and capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA TeamScales Filter VPVNP.BurstRAM

/-- The word and frame premises of the actual three passes: histogram, greedy
assignment, and the guard over the resulting team totals. -/
structure CheckedFrame (l : Layout) (t : TeamNative.Layout) (orig : ℕ → ℕ) (wordWidth X : ℕ) : Prop where
  /-- The histogram reads its real frame and does representable arithmetic. -/
  fields : l.Fields orig
  setup : l.SetupRoom wordWidth
  fits : l.Fits wordWidth orig
  /-- Allocation and frame read by the greedy traversal. -/
  allocated : t.Allocated wordWidth
  frameFit : l.frame+77 < 2^wordWidth
  frame : t.Frame l.frame orig
  groups : t.groups = l.groups
  weights : t.weights = l.weights
  keepAssign : ∀ f ∈ ([1,74,75,76,77] : List ℕ), ∀ i < l.groups, l.frame+f ≠ l.weights+i
  /-- Native budget fields and limit calculations fit before scanning the totals. -/
  budgetFields : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fields l.frame orig
  budgetFits : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth
  keepBudget : ∀ f ∈ ([1,31,76] : List ℕ),
    (∀ i < l.groups, l.frame+f ≠ l.weights+i) ∧
    (∀ j : Fin (t.r+1), l.frame+f ≠ t.totals+j.val) ∧
    (∀ i < l.groups, l.frame+f ≠ t.owners+i)

/-- The rational total bound implies word-safety of the aggregate histogram.
The guard's own scalar product must be representable before its division. -/
theorem histogram_sum_fits {l : Layout} {t : TeamNative.Layout} {orig : ℕ → ℕ} {wordWidth X : ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (image : PhysicalImage l orig blocks b K h D label recv w)
    (total : (∑ s, jointCost blocks b K h D label recv w s) ≤ ((X*(t.r+1) : ℕ) : ℚ)/1024)
    (fit : (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Fits l.frame wordWidth) :
    ∑ i ∈ Finset.range l.groups, l.weight orig i < 2^wordWidth := by
  let cap : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  let mass := ∑ i ∈ Finset.range l.groups, l.weight orig i
  have eq : TeamNative.unscale mass = ∑ s, jointCost blocks b K h D label recv w s := by
    simp only [mass,← Fin.sum_univ_eq_sum_range,TeamNative.unscale,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    change TeamNative.unscale (l.weight orig s.val) = _
    rw [image.weight_eq,TeamNative.unscale_scaledWeight]
    rfl
  have bounded : mass ≤ cap.totalLimit := (cap.le_totalLimit mass).mpr (by
    rw [eq]
    simpa only [cap,Nat.cast_mul] using total)
  exact bounded.trans_lt ((Nat.div_le_self ..).trans_lt fit.allScaled)

/-- End-to-end positive execution, with all writes and the cost of the final
memory-preserving test. -/
theorem checked_run_of_capacity {wordWidth : ℕ} (pub : Arg → Word wordWidth)
    (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
    (l : Layout) (t : TeamNative.Layout) (X : ℕ) (base : readings pub 0 = l.frame)
    (setup : CheckedFrame l t (readings m) wordWidth X)
    (sumFits : ∑ i ∈ Finset.range l.groups, l.weight (readings m) i < 2^wordWidth)
    (capacity : ∀ next, ScheduleResult l t (readings m) next →
      (⟨t.r+1,X,t.totals⟩ : TeamBudget.Layout).Passes next) :
    BoundedRun pub mac checkedSchedule regs m
      (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
      (fun z => ScheduleResult l t (readings m) z.mem) := by
  let budget : TeamBudget.Layout := ⟨t.r+1,X,t.totals⟩
  have first := run_schedule pub mac l t regs m base setup.fields setup.setup setup.fits setup.allocated
    setup.frameFit setup.frame setup.groups setup.weights setup.keepAssign sumFits
  have test := checked_test pub mac l t regs m X first budget rfl
    (base ▸ setup.budgetFields) (base ▸ setup.budgetFits) (base ▸ setup.keepBudget)
  obtain ⟨_,_,mt,_,_,result⟩ := first
  exact test.complete ((result.passes_iff X).mp (capacity (readings mt) result))

universe u v

/-- Fix a genuine cube format. On each passing declaration at every sufficiently
large processor length, the actual public group schedule executes and accepts.
The threshold precedes the choice of team size, delivery type, layout and state. -/
theorem PacketFormat.eventually_checked_run {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r wordWidth : ℕ) (l : Layout) (t : TeamNative.Layout) (blocks : ℕ)
      (pub : Arg → Word wordWidth) (mac : TeamOpcode.Macros wordWidth 8) (regs : Bank wordWidth) (m : Memory wordWidth)
      (A : Type v) [Fintype A] (D : LengthDeclaration n l.groups) (select : Packet n l.groups blocks → Selector n p.K p.h)
      (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (t.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(t.r+1) : ℕ) (p.h*p.b) (l.groups^(n+1)) →
      readings pub 0 = l.frame → CheckedFrame l t (readings m) wordWidth (exterior ξ r k) →
      PhysicalImage l (readings m) blocks p.b p.K p.h D label recv w → passesLengths p.b p.s select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(t.r+1) : ℕ) : ℝ)/((l.groups^(n+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(t.r+1)*r*literal α k →
      BoundedRun pub mac checkedSchedule regs m
        (ticks l+TeamNative.assignmentTicks t + (TeamBudget.setup.slots+(t.r+1)*(TeamBudget.row.slots+1)+1))
        (fun z => ScheduleResult l t (readings m) z.mem) := by
  have gap : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ hgap,
    eventually_group_charge_room hα hξ (n+1) (p.h*p.b) p.expansion p.blockPositive gap] with k cap room
  intro r wordWidth l t blocks pub mac regs m A _ D select label recv w hr hR groups blockCount base frame
    image pass balanced volume
  obtain ⟨small,_,pad,data⟩ := room r (t.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small pad
  rw [← blockCount] at pad
  have total := sum_jointCost_le_volume (label := label) (recv := recv) p.s select pass
    (exterior ξ r k*(t.r+1)) frame.fits.positive η hη.le fixed p.width p.selector
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) pad (data _ volume)
  apply checked_run_of_capacity pub mac regs m l t (exterior ξ r k) base frame
    (histogram_sum_fits image total frame.budgetFits)
  exact fun next result => cap r l t blocks (readings m) next A D select label recv w hr hR groups blockCount
    result image pass balanced volume

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeBudget
section
/-! # The finite evaluator's capacity guard for its selected cube

The cube used by the field evaluator supplies the physical cut inequality for
every passing selector assignment. That inequality controls the actual team
weights written by its own verified grouping schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.FixedCube

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

universe u v

variable {F : Type u} [Field F] (cube : FixedCube F)

/-- The dimension encoded as a power of two has exactly the scale used by the
physical minimum-cut and group-weight estimates. -/
theorem scale_sqrt : 100*(2/Real.sqrt (cube.pred+1)+cube.tolerance) < 1/10^6 := by
  have dim : (cube.pred : ℝ)+1=(2 : ℝ)^cube.power := by exact_mod_cast cube.dimension
  rw [dim,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
    show -(1/(2:ℝ)) = -1/2 by ring]
  exact cube.scale

/-- At every sufficiently large length the actual native capacity guard passes
on the physical schedule of this same fixed cube and its true declaration. -/
theorem eventually_budget_passes {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3)
    (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : Layout) (teams : TeamNative.Layout) (blocks : ℕ)
      (orig mem : ℕ → ℕ) (A : Type v) [Fintype A] (D : LengthDeclaration cube.pred l.groups)
      (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (w : A → ℕ),
      1 ≤ r → (teams.r+1 : ℝ) ≤ (k : ℝ)^(2*α) → l.groups = alphabet α k →
      blocks = blocksFor (exterior ξ r k*(teams.r+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      ScheduleResult l teams orig mem → PhysicalImage l orig blocks cube.b cube.copies cube.h D label recv w →
      passesLengths cube.b cube.width select D →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits w => recv j.1) u) label ≤
        4*((exterior ξ r k*(teams.r+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ a, w a) ≤ 3*(teams.r+1)*r*literal α k →
      (⟨teams.r+1,exterior ξ r k,teams.totals⟩ : TeamBudget.Layout).Passes mem := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (teams.r+1) hr (by omega) (by exact_mod_cast hR)
  rw [← groups] at small localCap pad
  rw [← blockCount] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have mult : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  exact result.passes_of_physical image _ (result.team_le_exterior_of_cut image cube.width select pass
    (exterior ξ r k) M (Nat.succ_pos _) hd cube.tolerance cube.scale_sqrt
    ((Nat.le_succ _).trans mult) (cube.cost _ _ hd select) balanced
    (by simpa only [Nat.cast_add,Nat.cast_one] using small) localCap pad (dataCap _ data))

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteIncidentLoad
section
/-! # Charging the complete physical exterior incidence to the native team limit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical RoutingISA Finset Filter VPVNP.BurstRAM

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
variable {a blocks b K h : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}

/-- Every shared width and every delivery into a group's cell is charged in full
to the actual team holding that group. The raw-wire contribution of the schedule
can only increase its stored load. -/
theorem charge_le_stored (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) :
    1000000*(∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤
      assigned (teams.totals+team.val) := by
  rw [Finset.mul_sum,TeamRowClock.stored_team_eq sched team]
  apply Finset.sum_le_sum
  intro x _
  simp only [owners,Fin.val_inj,sched.weights x.val x.isLt,image.weight_eq,GroupWeights.incidentWidth_eq_strict]
  by_cases e : group x = team <;> simp [e,TeamNative.scaledWeight]

/-- A passing native per-team limit bounds the sum of real incident shared and
incoming widths in ordinary (unscaled) bits, with the advertised integer rounding. -/
theorem charge_le_teamLimit (sched : GroupWeights.ScheduleResult l teams orig assigned)
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (group : Fin l.groups → Fin (teams.r+1)) (owners : ∀ x : Fin l.groups, assigned (teams.owners+x.val) = (group x).val)
    (team : Fin (teams.r+1)) (X : ℕ) (cap : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256) :
    (∑ x : Fin l.groups, if group x = team then
      SharedRows.incident blocks K h decl x + incomingWidth label recv width decl.1 x else 0) ≤ X/256 := by
  have charged := charge_le_stored sched image group owners team
  have lim := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).mpr cap
  change assigned (teams.totals+team.val) ≤ 1000000*X/256 at lim
  omega

/-- A public ordering of the emitted data records preserves their full incoming
symbol sum, even when a delivery is split across processor boundaries. -/
theorem incoming_compact {A : Type*} [Fintype A] {n d : ℕ} {C : Type*}
    (data : List Packing.Directory.Row) (order : Fin data.length ≃ A) (label : C → Label (n+1) d)
    (recv : A → C) (width : A → ℕ) (sizes : ∀ j : Fin data.length, data[j.val].width = width (order j))
    (i : Fin (n+1)) (s : Fin d) :
    (∑ j : Fin data.length, if label (recv (order j)) i = s then data[j.val].width else 0) =
      incomingWidth label recv width i s := by
  simp_rw [sizes]
  exact order.sum_comp (fun x => if label (recv x) i = s then width x else 0)

/-- Capacity estimate for one length at the manuscript's rounded literal and link scales. -/
def FitsLinksAt (α ξ : ℝ) (n : ℕ) : Prop :=
    ∀ (tab : TableLayout) (row : ℕ → TableRow),
      (∀ i < tab.count, (row i).first < tab.teams ∧ (row i).second < tab.teams) →
      ∀ (hR : 2 < tab.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (tab.teams : ℝ) ≤ (n : ℝ)^(2*α) → (f.header : ℝ) ≤ f.processors*(n : ℝ)^(24/25 : ℝ) →
      f.link = TeamScales.link ξ tab.teams n →
      (∀ u : Fin tab.teams, (∑ i ∈ range tab.count, (row i).exteriorWidth u) ≤
        3*(f.processors*TeamScales.literal α n)+TeamScales.exterior ξ f.processors n/256) →
      ∀ u v, f.header + Routing.legLoad hR (tab.widthMatrix row) u v +
        Routing.legLoad hR (tab.widthMatrix row) v u ≤ f.capacity

/-- The paper's literal scale absorbs all three outgoing source fields of a team.
Together with the checked receiving/shared load this gives the actual two-hop
capacity on every unordered team block, uniformly after a single threshold. -/
theorem eventually_leg_capacity_of_incidence {α ξ : ℝ} (hξ : 0 ≤ ξ) (literalGap : ξ < α/3) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, FitsLinksAt α ξ n := by
  filter_upwards [TeamScales.eventually_literals_le literalGap 768,eventually_table_leg_capacity hξ gap] with n source leg
  intro tab row labels hR f hp ht hh hl bounds
  apply leg tab row labels hR f hp ht hh hl
  intro u
  have bound := bounds u
  have sent := source f.processors
  rw [Nat.mul_assoc] at sent
  omega

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteHeaderCapacity
section
/-! # Capacity of the complete emitted common header

The native prefix consists of the branch bit, the reserved profile bits, the
upper-triangle cube declaration and the team subtotal fields. The actual
reader packet bounds its word width and the subtotal tail. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical TeamScales TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Filter

private theorem unordered_le_square (d : ℕ) : Fintype.card (Sym2 (Fin d)) ≤ d^2 := by
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
    Fintype.card_le_of_surjective (Sym2.mk (α := Fin d)).uncurry Sym2.mk_surjective

/-- Count the actual binary positions of the compact declaration using the
word width admitted by its native decoder. -/
theorem declaration_length_le_word (a d cap w : ℕ) (fit : cap < 2^w) :
    DeclarationBits.length a d cap ≤ Nat.clog 2 (a+1) + d^2*(a+1)*w := by
  have digit := Nat.clog_le_of_le_pow (show cap+1 ≤ 2^w from fit)
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_right _ (unordered_le_square d)) digit) _

/-- The exact common header used by evaluation, with an optional fixed zero tail. -/
def emittedHeader {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool) (raw : Broadcast a d cap)
    (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) : List Bool :=
  JointHeader.padded (evaluation (List.ofFn profile ++ DeclarationBits.spelling raw) tally claims) extra

/-- All term-dependent bit values have the same declared physical width. -/
theorem emittedHeader_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) (extra : ℕ) :
    (emittedHeader profile raw tally claims extra).length =
      reserve + DeclarationBits.length a d cap + (1+teams*dim*tally+extra) := by
  simp only [emittedHeader,JointHeader.padded,List.length_append,List.length_replicate,evaluation_length,List.length_ofFn,DeclarationBits.spelling_length]
  omega

/-- The actual reference packet's bit allocation and subtotal-prefix estimate
also bound the machine word width, because the packet carries all extended
frame words. -/
theorem header_room_of_packet {w pin teams dim tally r rest : ℕ} (packet : ReferencePacket w pin)
    (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) :
    w ≤ r ∧ 1+teams*dim*tally ≤ r := by
  have hw : w ≤ packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right w (by omega)).trans (Nat.le_add_right _ _)
  rw [← Nat.mul_assoc] at room
  omega

/-- At each permitted length, the combined emitted bits fit the actual real
header budget for the links; the profile can use its full stated reservation. -/
def HeaderFitsAt (α : ℝ) (a n : ℕ) : Prop :=
  ∀ {r reserve teams dim tally extra w cap : ℕ}, 1 ≤ r →
    ((reserve+extra:ℕ):ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) → cap < 2^w → w ≤ r → 1+teams*dim*tally ≤ r →
    ∀ (profile : Fin reserve → Bool) (raw : Broadcast a (alphabet α n) cap) (claims : Fin teams → Fin dim → ℕ),
      ((emittedHeader profile raw tally claims extra).length:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ)

/-- A single threshold accommodates every admitted profile, cube declaration
and subtotal choice. The alphabet is the one the native label scan uses. -/
theorem eventually_emitted_headers (a : ℕ) {α : ℝ} (pos : 0 < α) (small : 8*α ≤ 19/20) :
    ∀ᶠ n : ℕ in atTop, HeaderFitsAt α a n := by
  let C := Nat.clog 2 (a+1)+(a+1)+2
  filter_upwards [eventually_labelCount_power pos 1 2,
    TeamScales.eventually_rpow_gap (by norm_num : (19/20:ℝ) < 24/25) C,eventually_ge_atTop 1]
    with n labels gap hn
  intro r reserve teams dim tally extra w cap hr profileFit capFit word subtotal profile raw claims
  let M := (n:ℝ)^(19/20:ℝ)
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Mone : 1 ≤ M := Real.one_le_rpow nn (by norm_num)
  have room : 1 ≤ (r:ℝ)*M := one_le_mul_of_one_le_of_one_le rr Mone
  have sq : ((alphabet α n:ℕ):ℝ)^2 ≤ M := by
    have h : ((alphabet α n:ℕ):ℝ)^2 ≤ (n:ℝ)^(8*α) := by
      simpa only [labelCount,pow_one,Nat.cast_one,Nat.cast_ofNat,mul_one,show 4*α*2=8*α by ring] using labels
    exact h.trans (Real.rpow_le_rpow_of_exponent_le nn small)
  have declared := declaration_length_le_word a (alphabet α n) cap w capFit
  have decl : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      (Nat.clog 2 (a+1):ℝ) + ((alphabet α n:ℕ):ℝ)^2*((a+1:ℕ):ℝ)*(w:ℝ) := by exact_mod_cast declared
  have cut : (DeclarationBits.length a (alphabet α n) cap:ℝ) ≤
      ((Nat.clog 2 (a+1):ℝ)+((a+1:ℕ):ℝ))*((r:ℝ)*M) := by
    have ww : (w:ℝ) ≤ r := by exact_mod_cast word
    calc
      _ ≤ _ := decl
      _ ≤ (Nat.clog 2 (a+1):ℝ)*((r:ℝ)*M) + M*((a+1:ℕ):ℝ)*r := by
        gcongr
        exact le_mul_of_one_le_right (by positivity) room
      _ = _ := by ring
  have tail : ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ)*M :=
    (show ((1+teams*dim*tally:ℕ):ℝ) ≤ (r:ℝ) by exact_mod_cast subtotal).trans
      (le_mul_of_one_le_right (by positivity) Mone)
  rw [emittedHeader_length]
  push_cast only [Nat.cast_add] at profileFit cut tail ⊢
  have sum : (reserve:ℝ) + (DeclarationBits.length a (alphabet α n) cap:ℝ) +
      ((1:ℝ)+(teams*dim*tally:ℕ)+extra) ≤ (C:ℝ)*(r*M) := by
    dsimp only [C]; push_cast
    dsimp only [M] at *
    push_cast at *
    nlinarith only [profileFit,cut,tail]
  calc
    _ ≤ (C:ℝ)*(r*M) := by simpa only [Nat.cast_one,Nat.cast_mul] using sum
    _ = (r:ℝ)*(C*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gap (by positivity)

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterAssignment
section
/-! # Assigning each physical packet bit to exactly one common list or private owner

Shared positions are indexed by the unordered pair of coordinate symbols, including
when both symbols have the same team owner. Local positions are indexed by the
owning team, retaining the complete physical identity of each bit within that team.
Unused slots of the rectangular packet banks have no bit index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Crossing Physical VPVNP.MotifBase
open scoped Classical

variable {n d blocks b h K s D : ℕ} {Team : Type*}

/-- One actual payload bit after fixing the selector tuple. Supply lanes use the
selector-dependent width, so unoccupied slots of the physical bank add no choices. -/
abbrev BitIndex (b s : ℕ) (u : Packet n d blocks → Selector n K h) :=
  SingleSlot n d blocks (h*b) ⊕ (Packet n d blocks × Ends n × Fin (h*b)) ⊕
    (Σ p : Packet n d blocks, Σ e : Edge (n+1), Fin (payload (onEdge s) (u p).2 e))

/-- A shared unordered symbol row or an executing private team. -/
abbrev Region (d : ℕ) (Team : Type*) := Sym2 (Fin d) ⊕ Team

/-- Select the abstract vertex at the appropriate end of an antipodal demand wire. -/
def endVertex (e : Ends n) : Vertex (n+1) := if e.2 then stop e.1 else start e.1

/-- Each bit has one routing destination. A crossing supply or singleton uses one common
list even if both endpoint groups belong to the same team. -/
def route {u : Packet n d blocks → Selector n K h} (i : Fin (n+1)) (owner : Fin d → Team) :
    BitIndex b s u → Region d Team
  | .inl z => if z.1.val.1 i = z.1.val.2 i then .inr (owner (z.1.val.1 i))
    else .inl (itemRow i (.inr z))
  | .inr (.inl (p,e,_)) => .inr (owner (vertexLabel p (endVertex e) i))
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then .inl (itemRow i (.inl p : Item n d blocks (h*b)))
    else .inr (owner (vertexLabel p e.1 i))

/-- Payload supplied by each common row and private owner, with its exact finite physical indices. -/
abbrev Choices (b s : ℕ) (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :=
  (r : Region d Team) → {k : BitIndex b s u // route i owner k = r} → Bool

/-- The payload lookup always uses the unique owner of this physical bit. -/
def lookup {u : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {owner : Fin d → Team}
    (choices : Choices b s u i owner) (k : BitIndex b s u) : Bool :=
  choices (route i owner k) ⟨k,rfl⟩

/-- Distribute and recombine the finite bits without duplicating an assignment, also
when distinct group symbols or different packets have the same owner. -/
def bitEquiv (u : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (owner : Fin d → Team) :
    (BitIndex b s u → Bool) ≃ Choices b s u i owner where
  toFun f _ k := f k.val
  invFun := lookup
  left_inv _ := rfl
  right_inv f := by
    funext r ⟨k,hk⟩
    subst r
    rfl

/-- At a fixed selector tuple, flatten the singleton, demand and supply assignments
of a physical path into the disjoint sum of their true indices. -/
def payloadEquiv (u : Packet n d blocks → Selector n K h) :
    ((SingleSlot n d blocks (h*b) → Bool) × (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
      (∀ p, (packetNetwork D b s (u p)).Assignment)) ≃ (BitIndex b s u → Bool) where
  toFun bits k := match k with
    | .inl z => bits.1 z
    | .inr (.inl (p,e,j)) => bits.2.1 p e j
    | .inr (.inr ⟨p,e,j⟩) => bits.2.2 p e j
  invFun f := (fun z => f (.inl z),fun p e j => f (.inr (.inl (p,e,j))),fun p e j => f (.inr (.inr ⟨p,e,j⟩)))
  left_inv _ := rfl
  right_inv f := by
    funext k
    rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩) <;> rfl

variable {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- The same choices as an entire physical path, with one selector per packet and one
payload bit at its routed common list or private team. The chosen coordinate depends
on the selectors, and the internal cell assignments are carried through unchanged. -/
abbrev DistributedPath (n d blocks b h K s : ℕ) (owner : Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) owner)

/-- The same physical choices when the declaration and greedy group owners are
recomputed separately for each selector tuple. -/
abbrev AdaptiveDistributedPath (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :=
  (∀ c, N.InsideAssignment cell c) ×
    ((u : Packet n d blocks → Selector n K h) × Choices b s u (chosen b s u) (owners u))

/-- Bijection used in the global sum over passing computations. There is one choice of
all routed and local payloads for each selector tuple and physical path, and conversely. -/
def adaptivePathEquiv (n d blocks b h K s : ℕ)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team) :
    Path N cell n d blocks b h K s ≃ AdaptiveDistributedPath N cell n d blocks b h K s owners where
  toFun a :=
    let u := a.2.2.2.1
    let f := (payloadEquiv (D := D) (b := b) (s := s) u) (a.2.1,a.2.2.1,a.2.2.2.2)
    (a.1,⟨u,bitEquiv u (chosen b s u) (owners u) f⟩)
  invFun a :=
    let u := a.2.1
    let z := (payloadEquiv (D := D) u).symm (lookup a.2.2)
    (a.1,z.1,z.2.1,⟨u,z.2.2⟩)
  left_inv a := rfl
  right_inv a := by
    rcases a with ⟨inside,u,bits⟩
    let W := payloadEquiv (D := D) (b := b) (s := s) u
    let R := bitEquiv (b := b) (s := s) u (chosen b s u) (owners u)
    change ((inside,⟨u,R (W (W.symm (R.symm bits)))⟩) : AdaptiveDistributedPath N cell n d blocks b h K s owners) = _
    rw [W.apply_symm_apply,R.apply_symm_apply]

/-- Specialization to a fixed grouping of symbols into physical teams. -/
def pathEquiv (n d blocks b h K s : ℕ) (owner : Fin d → Team) :
    Path N cell n d blocks b h K s ≃ DistributedPath N cell n d blocks b h K s owner :=
  adaptivePathEquiv N cell n d blocks b h K s (fun _ => owner)

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterAssignmentViews
section
/-! # Reading routed choices in the native singleton and packet banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Physical Physical.VertexIndex Tally VPVNP.BurstRAM VPVNP.MotifBase


variable {n d blocks b h K s : ℕ} {Team : Type*} {u : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The owner-side demand lookup reads the unique private bit assigned to that end. -/
def demands (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n) (j : Fin (h*b)) : Bool :=
  lookup bits (.inr (.inl (p,e,j)))

/-- The supply lookup reads the single common bit for a cut edge and the unique
private bit of its tail's team for each other edge. -/
def supplies (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (u p).2 e)) : Bool := lookup bits (.inr (.inr ⟨p,e,j⟩))

/-- The actual word on a locally selected side is a complete input to the vertex-table lookup. -/
theorem owned_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w)
    (bits : Choices b s u i owner) (p : Packet n d blocks) (high : Bool) (v : Vertex (n+1))
    (owned : vertexLabel p v i = groupSymbol p i high) :
    let sel := image (selectorPositions (u p)) base m
    let out := image (bodyPositions (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p))
      (base + selectorWidth n K h) sel
    VertexAt out base (u p) v (demands bits p) (supplies bits p) :=
  image_vertexAt hw base m (u p) i _ v ((vertex_iff ..).mp owned) _ _

/-- The singletons of a diagonal group consume private choices. Every strict row consumes
one shared bit, including when the two groups are assigned to the same executing team. -/
theorem singleton_view (bits : Choices b s u i owner) (k : SingleSlot n d blocks (h*b)) :
    let same := decide (k.1.val.1 i = k.1.val.2 i)
    let bit := lookup bits (.inl k)
    (singlePositions same [bit]).map Position.digit =
      [if same then Digit.privateBit bit else Digit.crossing] ∧
    route (b := b) (s := s) (u := u) i owner (.inl k) =
      if same then Sum.inr (owner (k.1.val.1 i)) else Sum.inl (itemRow i (.inr k)) := by
  by_cases eq : k.1.val.1 i = k.1.val.2 i <;> simp [singlePositions,route,eq,Position.digit]

/-- Two copies of the chosen-axis supply access the very same bit on their two physical sides. -/
theorem crossing_views (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (cut : e.2 = i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.crossing (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inl (itemRow (width := h*b) i (.inl p)) := by
  simp only [ownedPosition,route,dite_eq_left j.isLt,cut,ite_true, and_self]

/-- A demand lane occurs on the group symbol of its physical end. -/
theorem demand_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n)
    (j : Fin (h*b)) (high : Bool) (owned : vertexLabel p (endVertex e) i = groupSymbol p i high) :
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inl (e,j)) =
        Position.localBit (demands bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inl (p,e,j))) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,← show endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
    eq,ite_true,route,owned,and_self]

/-- An internal supply lane occurs on the group symbol of its tail. -/
theorem internal_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (internal : e.2 ≠ i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool)
    (owned : vertexLabel p e.1 i = groupSymbol p i high) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.localBit (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,route,dite_eq_left j.isLt,ite_eq_right internal,eq,ite_true,owned,and_self]

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysView
section
/-! # Directed group views owning the private bits of a selected packet row

The two views of an increasing pair have distinct first symbols. A private
demand end or a non-cut supply belongs to the view at its own vertex. A
same-symbol singleton belongs to the repeated-symbol view. These addresses
are defined before mapping symbols to teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex

variable {n d blocks b h K s : ℕ} {select : Packet n d blocks → Selector n K h}

/-- Directed endpoint view of a strict unordered symbol pair. -/
def symbolView (pair : Symbols d) (high : Bool) : Fin d × Fin d :=
  if high then (pair.val.2,pair.val.1) else pair.val

/-- The packet and side of a genuine private packet bit. A cut bit is carried
on the common stream and therefore has no private packet view. -/
def packetBitView (i : Fin (n+1)) : Assignment.BitIndex b s select → Option (Packet n d blocks × Bool)
  | .inl _ => none
  | .inr (.inl (p,e,_)) => some (p,cornerBits p (Assignment.endVertex e) i)
  | .inr (.inr ⟨p,e,_⟩) => if e.2 = i then none else some (p,cornerBits p e.1 i)

/-- Directed scan address of any private key, including diagonal singleton slots. -/
def privateView (i : Fin (n+1)) (k : Assignment.BitIndex b s select) : Option (Fin d × Fin d) :=
  match k with
  | .inl z => if z.1.val.1 i = z.1.val.2 i then some (z.1.val.1 i,z.1.val.2 i) else none
  | .inr _ => (packetBitView i k).map (fun ph => symbolView (ph.1.1.1 i) ph.2)

private theorem symbolView_first (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 = (if high then pair.val.2 else pair.val.1) := by cases high <;> rfl

private theorem symbolView_ne (pair : Symbols d) (high : Bool) :
    (symbolView pair high).1 ≠ (symbolView pair high).2 := by
  cases high <;> first | exact pair.property.ne | exact pair.property.ne'

/-- The numerical order of the two symbols determines both the strict pair and its side. -/
theorem symbolView_inj {a c : Symbols d} {x y : Bool} (eq : symbolView a x = symbolView c y) :
    a = c ∧ x = y := by
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  have ha := a.property
  have hc := c.property
  cases x <;> cases y <;> simp only [symbolView,Bool.false_eq_true,ite_false,ite_true] at hf hs ⊢
  · exact ⟨Subtype.ext (Prod.ext hf hs),trivial⟩
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · rw [hf,hs] at ha; exact (hc.not_gt ha).elim
  · exact ⟨Subtype.ext (Prod.ext hs hf),trivial⟩

/-- The first symbol of the unique directed view has exactly the team prescribed
by the physical assignment. Shared keys satisfy neither side of this equivalence. -/
theorem route_private_iff_view {T : Type*} (i : Fin (n+1)) (owner : Fin d → T)
    (k : Assignment.BitIndex b s select) (team : T) :
    Assignment.route i owner k = .inr team ↔ ∃ v, privateView i k = some v ∧ owner v.1 = team := by
  rcases k with z | (⟨p,e,j⟩|⟨p,e,j⟩)
  · by_cases hz : z.1.val.1 i = z.1.val.2 i <;> simp [Assignment.route,privateView,hz]
  · simp [Assignment.route,privateView,packetBitView,symbolView_first,vertexLabel]
  · by_cases cut : e.2 = i <;> simp [Assignment.route,privateView,packetBitView,cut,symbolView_first,vertexLabel]

/-- Exactly the diagonal singletons can occur in the view of a repeated symbol. -/
theorem privateView_diagonal (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (a : Fin d) :
    privateView i k = some (a,a) ↔
      ∃ z : SingleSlot n d blocks (h*b), k = .inl z ∧ z.1.val.1 i = a ∧ z.1.val.2 i = a := by
  cases k with
  | inl z =>
    by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [privateView,eq]
    · simp [privateView,eq]
      intro ha hb
      exact eq (ha.trans hb.symm)
  | inr other =>
    simp only [privateView,Sum.inr_ne_inl,false_and,exists_false,iff_false]
    cases he : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      intro e
      exact symbolView_ne (ph.1.1.1 i) ph.2 ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)

/-- A key of a strict view has that row's packet and the advertised endpoint side. -/
theorem privateView_strict (i : Fin (n+1)) (k : Assignment.BitIndex b s select) (pair : Symbols d) (high : Bool) :
    privateView i k = some (symbolView pair high) ↔
      ∃ p : Packet n d blocks, p.1.1 i = pair ∧ packetBitView i k = some (p,high) := by
  cases k with
  | inl z =>
    simp [privateView,packetBitView]
    intro equal he
    have left := congrArg Prod.fst he
    have right := congrArg Prod.snd he
    exact symbolView_ne pair high (left.symm.trans (equal.trans right))
  | inr other =>
    simp only [privateView]
    cases e : packetBitView i (.inr other) with
    | none => simp
    | some ph =>
      simp only [Option.map_some,Option.some.injEq]
      constructor
      · intro eq
        obtain ⟨hp,hh⟩ := symbolView_inj eq
        exact ⟨ph.1,hp,Prod.ext rfl hh⟩
      · rintro ⟨p,hrow,hp⟩
        rw [hp]
        exact congrArg (fun sym => symbolView sym high) hrow

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysPacket
section
/-! # The private keys of an owned packet in native body order

Each owned antipodal endpoint supplies its demand lanes. An active supply
lane belongs to the tail side only when its edge avoids the chosen cut.
The slot order is the order of the finite native demand and supply rectangles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.VertexIndex Tally VPVNP.MotifBase

open scoped Classical

variable {n d blocks h K : ℕ}

/-- Decode the private key of a physical body slot, skipping unused lanes,
crossing supplies and slots assigned to the opposite symbol group. -/
def packetPrivateKey (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : BodySlot n b h s → Option (Assignment.BitIndex b s select)
  | .inl (e,j) =>
    if cornerBits p (Assignment.endVertex e) i = high then some (.inr (.inl (p,e,j))) else none
  | .inr (e,j) =>
    if hj : j.val < payload (onEdge s) (select p).2 e then
      if e.2 ≠ i ∧ cornerBits p e.1 i = high then some (.inr (.inr ⟨p,e,⟨j.val,hj⟩⟩)) else none
    else none

/-- Ordered keys for one high or low packet view in the actual physical body traversal. -/
def packetPrivateKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (p : Packet n d blocks) (high : Bool) : List (Assignment.BitIndex b s select) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j =>
    packetPrivateKey b s select i p high ((bodyOrder n b h s).symm j)

private def keySlot {b s : ℕ} {select : Packet n d blocks → Selector n K h} :
    Assignment.BitIndex b s select → Option (BodySlot n b h s)
  | .inl _ => none
  | .inr (.inl (_,e,j)) => some (.inl (e,j))
  | .inr (.inr ⟨p,e,j⟩) => some (.inr (e,⟨j.val,j.isLt.trans_le (supplyWidth_le (select p) e s)⟩))

private theorem successful {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {p : Packet n d blocks} {high : Bool} {x : BodySlot n b h s} {k : Assignment.BitIndex b s select}
    (hk : packetPrivateKey b s select i p high x = some k) :
    packetBitView i k = some (p,high) ∧ keySlot k = some x := by
  rcases x with ⟨e,j⟩ | ⟨e,j⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side],rfl⟩
  · simp only [packetPrivateKey] at hk
    split_ifs at hk with live side
    · obtain rfl := Option.some.inj hk
      exact ⟨by simp [packetBitView,side.1,side.2],rfl⟩

/-- The private list contains precisely the active packet bits assigned to this oriented view. -/
theorem packetPrivateKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) (k : Assignment.BitIndex b s select) :
    k ∈ packetPrivateKeys b s select i p high ↔ packetBitView i k = some (p,high) := by
  constructor
  · intro hk
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp hk
    exact (successful eq).1
  · intro hv
    have emit (x : BodySlot n b h s) (hx : packetPrivateKey b s select i p high x = some k) :
        k ∈ packetPrivateKeys b s select i p high := by
      exact List.mem_filterMap.mpr ⟨bodyOrder n b h s x,List.mem_finRange _,by rw [Equiv.symm_apply_apply,hx]⟩
    rcases k with z | (⟨p',e,j⟩ | ⟨p',e,j⟩)
    · cases hv
    · obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
      apply emit (.inl (e,j))
      simp only [packetPrivateKey,ite_eq_left side]
    · by_cases cut : e.2 = i
      · simp [packetBitView,cut] at hv
      · rw [packetBitView,ite_eq_right cut] at hv
        obtain ⟨rfl,side⟩ := Prod.mk.inj (Option.some.inj hv)
        let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (select p') e s)⟩
        apply emit (.inr (e,lane))
        simp only [packetPrivateKey,lane,dite_eq_left j.isLt,ite_eq_left (And.intro cut side)]

/-- Every private key occurs once, since it recovers its own physical body address. -/
theorem packetPrivateKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j l lt k hk k' hk' eq
  subst k'
  exact lt.ne ((bodyOrder n b h s).symm.injective
    (Option.some.inj ((successful hk).2.symm.trans (successful hk').2)))

/-- Positions in the native private tape are in bijection with the bits of this packet and side. -/
noncomputable def packetPrivateKeysEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    Fin (packetPrivateKeys b s select i p high).length ≃
      {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} :=
  (List.Nodup.getEquiv _ (packetPrivateKeys_nodup ..)).trans
    (Equiv.subtypeEquivProp (funext fun k => propext (packetPrivateKeys_mem b s select i p high k)))

/-- The actual private tape length counts exactly its assigned physical bits. -/
theorem packetPrivateKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) :
    (packetPrivateKeys b s select i p high).length =
      Fintype.card {k : Assignment.BitIndex b s select // packetBitView i k = some (p,high)} := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (packetPrivateKeysEquiv b s select i p high)

private theorem corner_eq (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    finTwoEquiv (v i) = ownerBit i p.1.2 high ↔ cornerBits p v i = high := by
  by_cases zero : i = 0
  · subst i
    cases hor : p.1.2 <;> cases hbit : finTwoEquiv (v 0) <;> cases high <;> simp [cornerBits,ownerBit,hor,hbit]
  · simp [cornerBits,ownerBit,zero]

/-- The native body consumes exactly the prescribed bits looked up in private key order. -/
theorem packetPrivateKeys_choices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (p : Packet n d blocks) (high : Bool) {owner : Fin d → Team}
    (bits : Assignment.Choices b s select i owner) :
    ((bodyPositions (select p) i (ownerBit i p.1.2 high) (Assignment.demands bits p)
      (Assignment.supplies bits p)).map Position.digit).flatMap Digit.choices =
      (packetPrivateKeys b s select i p high).map (Assignment.lookup bits) := by
  rw [bodyPositions,List.ofFn_eq_map,List.map_map,List.flatMap_map,packetPrivateKeys,
    List.map_filterMap,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro l _
  dsimp only [Function.comp_apply]
  cases hx : (bodyOrder n b h s).symm l with
  | inl z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,← show Assignment.endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
      corner_eq,packetPrivateKey]
    split_ifs <;> rfl
  | inr z =>
    rcases z with ⟨e,j⟩
    simp only [ownedPosition,packetPrivateKey,corner_eq]
    split_ifs <;> simp_all [Position.digit,Digit.choices,Assignment.supplies]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0320x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionPlacedImage
section
/-! # Actual destination and source columns at one team's return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Exclusive upper bound on the initialized processor tapes, substituted input
words and the live scheduling arrays needed during every data transfer. -/
def TableLayout.readExtent (tab : TableLayout) (pins : Pins.Layout) : ℕ :=
  max (tab.ordinals+tab.count) (max (pins.processors*pins.stride) (pins.ibase+pins.count))

/-- The three read regions fit below their common exclusive end. -/
theorem TableLayout.readExtent_bounds (tab : TableLayout) (p : Pins.Layout) :
    tab.ordinals+tab.count ≤ tab.readExtent p ∧ p.processors*p.stride ≤ tab.readExtent p ∧
    p.ibase+p.count ≤ tab.readExtent p := by unfold readExtent; omega

end RoutingISA

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- Source team and physical source origin in each scheduled seven-column record. -/
structure SourceColumns (rows : ℕ → Range w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (pins : Pins.Layout) : Prop where
  /-- The source team is read from the packed demand. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamA.val = (d.directory pp lp)[i.val].team
  /-- Literal or substituted data at the actual processor-relative address. -/
  source : ∀ i : Fin (d.directory pp lp).length, (rows i).source.val = (d.directory pp lp)[i.val].sourceBase pins

/-- Source columns from the scheduled image of the true seven-word data compiler. -/
theorem SourceColumns.of_writers {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w)
    (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (emit : DataWriter.Layout) (pub : Arg → Word w) (m : Memory w) (g : Cube.SharedRows.Layout)
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (output : g.records = emit.output)
    (sched : l.records = emit.output) (count : g.dataCount = emit.count)
    (data : (d.directory pp lp).length = emit.count) (full : emit.count ≤ l.count)
    (sep : (pub 0).val+13 < emit.output ∨ emit.output+emit.count*7 ≤ (pub 0).val+13)
    (raw : ∀ i : Fin (d.directory pp lp).length,
      DataWriter.demandAt (readings m) (emit.input+i.val*7) = (d.directory pp lp)[i.val])
    (fitted : ∀ i : Fin (d.directory pp lp).length,
      ∀ x ∈ DataWriter.record emit (readings m) (d.directory pp lp)[i.val], x < 2^w) :
    SourceColumns (tableRange l after) d pp lp emit.pins := by
  have fields (i : Fin (d.directory pp lp).length) := DataWriter.range_fields image al
    (i.isLt.trans_le (data.trans_le full)) emit m (d.directory pp lp)[i.val] (fun j => by
      rw [sched]; exact DataWriter.retained_record emit pub m shared frame output count sep (data ▸ i.isLt) (raw i) (fitted i) j)
  exact ⟨fun i => (fields i).2.1,fun i => (fields i).2.2.2.2.1⟩

/-- Field and writer facts at a real return of the complete data-plus-shared table. -/
structure PlacedImage (h : TeamHistory w) (d : Layout) (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → ℕ)
    (origin stride : ℕ) (pins : Pins.Layout) (cutoff : ℕ := origin) : Prop where
  /-- Actual consumer and tag columns. -/
  columns : DataColumns h.rows d pp lp owner origin stride
  /-- Actual sending team and source address. -/
  sources : SourceColumns h.rows d pp lp pins
  /-- The data prefix lies within the native loop count. -/
  count : (d.directory pp lp).length ≤ h.count
  /-- The start of the destination arena is a fitted address boundary. -/
  fits : cutoff ≤ 2^w
  /-- The consumer's absolute slot has its last writer at this data row. -/
  write : ∀ (i : Fin (d.directory pp lp).length) (j : Fin (d.directory pp lp)[i.val].width),
    LastWrite h.rows (h.rows i).teamB h.count i.val
      (if (h.rows i).teamA = (h.rows i).teamB then .dataHere else .receiveB) j.val
      (d.deliveredAt pp lp origin stride ⟨i,j⟩)
  /-- All processor and substituted inputs below the receiver arena survive. -/
  low : ∀ k < h.count, ∀ a < cutoff, (h.rows k).protectsCell h.team a

/-- The verified cell placement and actual native pair-row fields provide the
writer and preservation facts simultaneously for all consumers. -/
theorem PlacedImage.of_disjoint_layout {cutoff : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks ∨ g.banks+g.stride*g.groups^2 ≤ origin)
    (dataRoom : origin+cells*stride ≤ 2^w) (cut : cutoff ≤ min origin g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins cutoff := by
  refine ⟨cols,sources,by omega,by have := cut.trans (min_le_left ..); omega,?_,?_⟩
  · intro i j
    rw [returned]
    exact placed_data_lastWrite_disjoint placement bound origin stride room hw cols shared count disjoint dataRoom capacity i j
  · intro k hk a ha
    exact placed_protects_below_banks placement bound origin stride room hw cols shared count dataRoom capacity
      (returned ▸ hk) h.team (ha.trans_le cut)

/-- Data-first specialization with protection up to the first receiving cell. -/
theorem PlacedImage.of_layout {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {cells : ℕ} {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (placement : BankPlacement d pp lp A cell id width) (bound : d.DestinationBounds)
    (origin stride : ℕ) (room : ∀ c, DataSlabs.size cell width c ≤ stride)
    (hw : 0 < w) {owner : ℕ → ℕ} (cols : DataColumns h.rows d pp lp owner origin stride)
    {pins : Pins.Layout} (sources : SourceColumns h.rows d pp lp pins)
    {g : Cube.SharedRows.Layout} (shared : g.LastWriteFields h.rows)
    (count : (d.directory pp lp).length = g.dataCount)
    (returned : h.count = g.dataCount+g.groups.choose 2)
    (disjoint : origin+cells*stride ≤ g.banks) (capacity : g.banks+g.stride*g.groups^2 ≤ 2^w) :
    PlacedImage h d pp lp owner origin stride pins :=
  of_disjoint_layout placement bound origin stride room hw cols sources shared count returned (Or.inl disjoint)
    (by omega) (le_min le_rfl (by omega)) capacity

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPlacedBanks
section
/-! # Reconstructing physical endpoint banks inside returning directory scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory

variable {w : ℕ} {h : TeamHistory w} {d : Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → ℕ}
variable {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- Read the unchanged lower memory at the actual prefix of this native return. -/
theorem PlacedImage.before_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i ≤ h.count) {a : ℕ} (ha : a < cutoff) :
    h.before i a = h.initial a :=
  tableMemory_protected h.rows h.team h.pub h.initial h.bits i a fun k hk => f.low k (hk.trans_le hi) a ha

/-- Earlier offsets of the selected current range also retain every lower address. -/
theorem PlacedImage.bit_low (f : PlacedImage h d pp lp owner origin stride pins cutoff)
    {i : ℕ} (hi : i < h.count) {mode : Role} (sel : (h.rows i).selected h.team = some (some mode))
    {j : ℕ} (hj : j ≤ (h.rows i).width.val) {a : ℕ} (ha : a < cutoff) :
    bitMemory h.rows h.team h.pub h.initial h.bits i mode j a = h.initial a := by
  unfold bitMemory
  rw [rangeMemory_eq_of_outside]
  · exact f.before_low hi.le ha
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).1
    omega
  · intro r hr
    have hb := (f.low i hi a ha mode sel r hr).2
    omega

end RoutingISA.Transmission

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission

variable {R r t d link inner n w header : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {pin : Fin d → Bool}
variable {ext : Exterior R r link → Bool} {width : Fin (R+1) → Fin (R+1) → ℕ}
variable {u : Fin (R+1)}

/-- A real initialized processor tape and scheduled routing table remain valid after
a memory change confined to the banks above their fitted address intervals. -/
def TransferBank.atLowMemory (a : TransferBank G pin ext width w header u) (m : Memory w)
    (origin : ℕ) (low : ∀ i < origin, m i = a.mem i)
    (input : (G.processorFields u pin ext a.ibase a.hbase a.starbase).header.length ≤ origin)
    (table : scheduleCeiling (readings a.pub) (readings a.mem) (R+1) ≤ origin) :
    TransferBank G pin ext width w header u :=
  { a with
    mem := m
    physical := fun i hi => (low i (hi.trans_le input)).trans (a.physical i hi)
    schedule := a.schedule.of_keeps fun i hi => congrArg Fin.val (low i ((scheduleRead_lt_ceiling hi).trans_le table)) }

/-- The public arguments and memory of a physical bank at the start of a returning
history, together with the two scalar address bounds needed to move it to any bit. -/
structure HistoryBank (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (width : Fin (R+1) → Fin (R+1) → ℕ)
    (header : ℕ) (u : Fin (R+1)) (h : TeamHistory w) (origin : ℕ) where
  /-- The true input and scheduling snapshot at transmission entry. -/
  initial : TransferBank G pin ext width w header u
  /-- Native public argument values match the recorded return. -/
  args : initial.pub = h.pub
  /-- The bank refers to the actual starting RAM. -/
  memory : initial.mem = h.initial
  /-- The complete processor tape precedes the writable receiver arena. -/
  input : (G.processorFields u pin ext initial.ibase initial.hbase initial.starbase).header.length ≤ origin
  /-- Routing-table and frame cells all precede the receiver arena. -/
  table : scheduleCeiling (readings initial.pub) (readings initial.mem) (R+1) ≤ origin

variable {H : TeamHistory w} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → ℕ} {origin stride cutoff : ℕ} {pins : Pins.Layout}

/-- The executing team number agrees with its initialized routing frame. -/
theorem HistoryBank.team (a : HistoryBank G pin ext width header u H origin) : H.team.val = u.val := by
  have frame := a.initial.schedule.frame.1
  rw [a.args,a.memory] at frame
  simpa [TeamHistory.team,directoryFrame,frameField,Wiring.transferFrame,readings] using frame

/-- Reconstruct a valid physical bank at the sending team's actual prefix memory. -/
def HistoryBank.before (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i ≤ H.count) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (H.before i) cutoff (fun _ ha => (f.before_low hi ha).trans (congrFun a.memory.symm _))
    a.input a.table

/-- Reconstruct the receiving team's actual bank after the first offsets of its row.
The physical processor input and scheduled peer offsets survive at this instant. -/
def HistoryBank.bit (a : HistoryBank G pin ext width header u H cutoff)
    (f : PlacedImage H D pp lp owner origin stride pins cutoff) {i : ℕ} (hi : i < H.count)
    {mode : Role} (sel : (H.rows i).selected H.team = some (some mode)) {j : ℕ} (hj : j ≤ (H.rows i).width.val) :
    TransferBank G pin ext width w header u :=
  a.initial.atLowMemory (bitMemory H.rows H.team H.pub H.initial H.bits i mode j) cutoff
    (fun _ ha => (f.bit_low hi sel hj ha).trans (congrFun a.memory.symm _)) a.input a.table

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end
end
