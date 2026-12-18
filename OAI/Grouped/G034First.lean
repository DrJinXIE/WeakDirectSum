module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G016
public import OAI.Grouped.G010
public import OAI.Compact.P031
public import OAI.Grouped.G030
public import OAI.Grouped.G032
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Compact.P051
public import OAI.Grouped.G023
public import OAI.Grouped.G026
public import OAI.Grouped.G021
public import OAI.Grouped.G009
public import OAI.Grouped.G006
public import OAI.Grouped.G014
public import OAI.Grouped.G029
public import OAI.Compact.P025
public import OAI.Grouped.G017
public import OAI.Grouped.G001
public import OAI.Grouped.G008
public import OAI.Grouped.G011
public import Mathlib.Data.List.Chain
public import OAI.Grouped.G018
public import OAI.Compact.P015
public import OAI.Grouped.G024
public import OAI.Fused.B0022
public import OAI.Grouped.G004
public import Mathlib.Data.List.FinRange
public import OAI.Grouped.G015
public import OAI.Grouped.G033
public import OAI.Fused.B0312
public import OAI.Fused.B0293x0
public import OAI.Grouped.G022
public import OAI.Grouped.G012
public import OAI.Compact.P064
public import OAI.Fused.B0021

@[expose] public section

-- CLEAN MODULE OAI.Compact.P057
section


-- ORIGINAL MODULE OAI.Fused.B0280x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowPrepare
section
/-! # Preparing an ordered pair for the native team traversal

The outer cursor already encodes both symbols in base `d`. Its linear index
also addresses the endpoint view emitted by the shared-row pass. The second
stream starts after the selector prefix in a strict row. A diagonal row has
an empty prefix and starts both cursors at the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowPrepare

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame and secondary declaration fields needed by the team traversal. -/
structure Layout where
  /-- Base address of the public team frame. -/
  frame : ℕ
  /-- Base address of the declaration header, from frame field 63. -/
  header : ℕ
  /-- Alphabet size used to encode ordered symbol pairs. -/
  d : ℕ
  /-- Chosen coordinate of the cube. -/
  axis : ℕ
  /-- Number of selector bits preceding the crossing bits of a strict row. -/
  selectors : ℕ
  /-- Base address of the group-to-team owner table. -/
  ownerBase : ℕ
  /-- Base address of the ordered endpoint views. -/
  viewBase : ℕ
  /-- Spacing in words between consecutive endpoint views. -/
  stride : ℕ
  /-- Identifier of the team executing this traversal. -/
  teamID : ℕ

/-- The endpoint-view layout of the actual shared-row pass, for a given physical team. -/
def Layout.ofShared (l : SharedRows.Layout) (team : ℕ) : Layout :=
  ⟨l.frame,l.header,l.groups,l.axis,l.selectors,l.owners,l.banks,l.stride,team⟩

/-- The view addressed by a linear outer-loop cursor. -/
def Layout.view (l : Layout) (q : ℕ) := l.viewBase + l.stride*q

/-- The start of the crossing suffix, allowing the empty diagonal prefix. -/
def Layout.crossing (l : Layout) (q : ℕ) :=
  l.view q + if q/l.d = q%l.d then 0 else l.selectors

/-- The linear cursor addresses the same ordered buffer as the emitted descriptor. -/
theorem Layout.ofShared_view (l : SharedRows.Layout) (team q : ℕ) :
    (ofShared l team).view q = l.view (q/l.groups) (q%l.groups) := by
  simp [ofShared,view,SharedRows.Layout.view,Nat.div_add_mod']

/-- Actual memory values in the public and secondary frames. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  team : m (l.frame+0) = l.teamID
  symbols : m (l.frame+59) = l.d
  declaration : m (l.frame+63) = l.header
  owners : m (l.frame+77) = l.ownerBase
  views : m (l.frame+85) = l.viewBase
  spacing : m (l.frame+86) = l.stride
  axis : m (l.header+5) = l.axis
  selectors : m (l.header+6) = l.selectors

/-- Recover the row-prepare frame from the descriptor frame and the public team word. -/
theorem Layout.Fields.ofShared {l : SharedRows.Layout} {team : ℕ} {m : ℕ → ℕ}
    (h : l.Fields m) (ht : m l.frame = team) : (Layout.ofShared l team).Fields m :=
  ⟨ht,h.shape.1,h.declaration,h.owners,h.views.1,h.views.2,h.header.2.1,h.header.2.2⟩

/-- Word bounds for the linear cursor, owner lookup, and the two stream cursors. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  frameFit : l.frame+86 < 2^w
  headerFit : l.header+6 < 2^w
  square : l.d*l.d < 2^w
  owners : l.ownerBase+l.d ≤ 2^w
  endFit : ∀ q < l.d*l.d, l.crossing q < 2^w

/-- The public descriptor allocation supplies the frame, owner, and square bounds.
The suffix cursor itself has to be representable as a word. -/
theorem Layout.Fits.ofShared {l : SharedRows.Layout} {w team : ℕ} {m : ℕ → ℕ}
    (h : l.Fits w m) (hend : ∀ q < l.groups*l.groups,
      (Layout.ofShared l team).crossing q < 2^w) : (Layout.ofShared l team).Fits w :=
  ⟨h.headers.1,h.headers.2,by simpa only [Layout.ofShared,pow_two] using h.square,h.ownersFit,hend⟩

/-- The descriptor allocation suffices even if the end of the bank is exactly
the word modulus. A strict row occurs before the last ordered pair, whose two
symbols coincide. For a zero stride the actual frame word represents the base. -/
theorem Layout.Fits.ofSharedFrame {l : SharedRows.Layout} {team w : ℕ} (m : Memory w)
    (h : l.Fits w (readings m)) (fields : l.Fields (readings m)) :
    (Layout.ofShared l team).Fits w := by
  apply Layout.Fits.ofShared h
  intro q hq
  have positive : 0 < l.groups := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hq
    simp at hq
  have a : q/l.groups < l.groups := (Nat.div_lt_iff_lt_mul positive).2 hq
  have b : q%l.groups < l.groups := Nat.mod_lt _ positive
  have bounds := h.viewsFit
  rw [pow_two] at bounds
  have baseFit : l.banks < 2^w := fields.views.1 ▸ (m (l.frame+85)).isLt
  change l.banks+l.stride*q+(if q/l.groups = q%l.groups then 0 else l.selectors) < 2^w
  by_cases eqn : q/l.groups = q%l.groups
  · simp only [eqn,ite_true,Nat.add_zero]
    by_cases zero : l.stride = 0
    · simpa [zero] using baseFit
    · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_ne_zero zero)) _).trans_le bounds
  · simp only [eqn,ite_false]
    have recode : q/l.groups*l.groups+q%l.groups = q := Nat.div_add_mod' q l.groups
    have spare : q+1 < l.groups*l.groups ∧ l.selectors ≤ l.stride := by
      rcases lt_or_gt_of_ne eqn with lt | gt
      · have below : q/l.groups+2 ≤ l.groups := by omega
        have pm := Nat.mul_le_mul_right l.groups below
        rw [Nat.add_mul,two_mul] at pm
        have width := h.widthFit _ b _ lt
        omega
      · have pm := Nat.mul_le_mul_right l.groups a
        change (q/l.groups+1)*l.groups ≤ l.groups*l.groups at pm
        rw [Nat.succ_mul] at pm
        have width := h.widthFit _ a _ gt
        omega
    by_cases zero : l.stride = 0
    · have noPrefix : l.selectors = 0 := by omega
      simpa [zero,noPrefix] using baseFit
    · have room := Nat.mul_lt_mul_of_pos_left spare.1 (Nat.pos_of_ne_zero zero)
      rw [Nat.mul_succ] at room
      omega

/-- Start the outer loop at zero and read the alphabet size before forming its square. -/
def setup : Code := .block [.constant 22 0, readFrame 23 62 63 59, .binary .mul 23 23 23]

def loadFields : Code := .block [
  .constant 0 0,.constant 1 1,readFrame 47 62 63 0,readFrame 10 62 63 59,
  readFrame 27 62 63 63,readFrame 50 62 63 77,readFrame 31 62 63 85,readFrame 32 62 63 86,
  SharedRows.indirect 4 5,SharedRows.indirect 34 6]

def decode : Code := .block [
  .binary .div 48 22 10,.binary .mod 49 22 10,.copy 3 48,.binary .add 46 50 48,.load 46 46,
  .binary .mul 36 32 22,.binary .add 36 31 36]

def orderAndShift : Code := .block [
  .ifLt 48 49 (.block [.copy 14 48,.copy 15 49]) (.block [.copy 14 49,.copy 15 48]),
  .ifEq 48 49 (.copy 37 36) (.binary .add 37 36 34)]

/-- Load public fields, decode the owned endpoint first, and open its two streams. -/
def prepare : Code := .seq loadFields (.seq decode orderAndShift)

/-- Setup preserves the vertex table cursor. -/
theorem setup_keeps : setup.keeps 7 = true := by decide

/-- Preparing any ordered pair preserves the vertex table cursor. -/
theorem prepare_keeps : prepare.keeps 7 = true := by decide

/-- Complete register image needed to dispatch and process this ordered pair. -/
structure ReadyRow (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  localGroup : z.reg 3 = q/l.d
  axis : z.reg 4 = l.axis
  smaller : z.reg 14 = min (q/l.d) (q%l.d)
  larger : z.reg 15 = max (q/l.d) (q%l.d)
  selectorCursor : z.reg 36 = l.view q
  crossingCursor : z.reg 37 = l.crossing q
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  team : z.reg 47 = l.teamID
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Loaded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  axis : z.reg 4 = l.axis
  symbols : z.reg 10 = l.d
  views : z.reg 31 = l.viewBase
  stride : z.reg 32 = l.stride
  selectors : z.reg 34 = l.selectors
  team : z.reg 47 = l.teamID
  owners : z.reg 50 = l.ownerBase
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Decoded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop
    extends Loaded l m q z where
  localGroup : z.reg 3 = q/l.d
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  selectorCursor : z.reg 36 = l.view q

private theorem frame_safe {l : Layout} {w : ℕ} {pub : Arg → Word w} (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 86) :
    (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
  readFrame_fixedSafe d f _ _ _ (by rw [hf]; have := fit.frameFit; omega)

/-- The square loop bound is calculated from the public alphabet field. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots
      (fun z => z.reg 22 = 0 ∧ z.reg 23 = l.d*l.d ∧ z.mem = readings m) := by
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hf,h.symbols]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,addressOpFits,NatState.ofWords,hf,h.symbols,
      frame_safe fit hf _ _ _ (by decide : (59 : Word 8).val ≤ 86), fit.square]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (SharedRows.indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

private theorem indirect_safe {l : Layout} {w : ℕ} (fit : l.Fits w) (dst : Reg) (f : Word 8)
    (p : Arg → ℕ) (z : NatState) (h : f.val ≤ 6) (hz : z.reg 27 = l.header) :
    (SharedRows.indirect dst f).fixedSafe w p z := by
  have room := fit.headerFit
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hz]
  omega

set_option maxHeartbeats 1600000 in
private theorem run_load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m))
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros loadFields s m loadFields.slots (Loaded l (readings m) q) := by
  have ht : readings m l.frame = l.teamID := h.team
  have fs := frame_safe fit hf
  have is5 := fun z => indirect_safe fit 4 5 (readings pub) z (by decide)
  have is6 := fun z => indirect_safe fit 34 6 (readings pub) z (by decide)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        indirect_eval,Code.evalNat,NatState.ofWords,hf,ht,h.symbols,h.declaration,h.owners,h.views,
        h.spacing,h.axis,h.selectors,cur,bound]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,hf,h.declaration,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 86),fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),is5,is6]
    have := fit.frameFit
    by_contra he
    subst w
    simp at this

private theorem run_decode {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Loaded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros decode s m decode.slots (Decoded l m₀ q) := by
  have hd : 0 < l.d := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hq
    simp at hq
  have small : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
  have ha : l.ownerBase+q/l.d < 2^w := (Nat.add_lt_add_left small _).trans_le fit.owners
  have hb : l.view q < 2^w := (Nat.le_add_right ..).trans_lt (fit.endFit q hq)
  have hc : l.stride*q < 2^w := (Nat.le_add_left ..).trans_lt hb
  change l.viewBase + l.stride*q < 2^w at hb
  let z := NatState.ofWords s m
  have safe : decode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [decode,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,h.symbols,h.cursor,h.owners,
      h.stride,h.views,hd,ha,hb,hc,z]
  apply (decode.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
      h.zero,h.one,h.axis,h.symbols,h.views,h.stride,h.selectors,h.team,h.owners,h.cursor,h.bound,h.mem]
  all_goals simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.view,h.symbols,h.cursor,h.stride,h.views,h.owners,h.mem]

private theorem run_order {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Decoded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros orderAndShift s m orderAndShift.slots (ReadyRow l m₀ q) := by
  have endFit := fit.endFit q hq
  change l.view q + (if q/l.d = q%l.d then 0 else l.selectors) < 2^w at endFit
  by_cases hs : q/l.d < q%l.d <;> by_cases he : q/l.d = q%l.d
  all_goals
    have safe : orderAndShift.fixedSafe w (readings pub) (.ofWords s m) := by
      simp [he] at endFit
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,h.left,h.right,h.selectorCursor,h.selectors,hs,he,endFit]
    apply (orderAndShift.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        Layout.crossing,h.left,h.right,h.zero,h.one,h.localGroup,h.axis,h.selectorCursor,h.selectors,
        h.owner,h.team,h.cursor,h.bound,h.mem,hs,he,min_def,max_def] <;> omega

/-- The fixed native prepare program computes the ordered role, owner,
canonical row and both stream cursors from this physical frame. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) (hq : q < l.d*l.d)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros prepare s m prepare.slots (ReadyRow l (readings m) q) :=
  (run_load pub macros l s m q fit hf h cur bound).seq fun t mt hload =>
    (run_decode pub macros l t mt q fit hq (readings m) hload).seq fun u mu hdecode =>
      run_order pub macros l u mu q fit hq (readings m) hdecode

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowDispatch
section
/-! # Dispatch of the two physical row programs on one team

Each ordered pair (s,t) addresses the endpoint view at group s. The first guard
reads the actual group-owner table. The second chooses the repeated-symbol or
strict-pair program. Both owned sides of a co-located strict pair are visited,
with their own directed input views and their respective local vertices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Enter only this team's endpoint, with the diagonal case selected by its two symbols. -/
def select (strict diagonal : Code) : Code :=
  .ifEq 46 47 (.ifEq 48 49 diagonal strict) .nop

/-- Advance the reserved row ordinal without depending on any callback scratch value. -/
def advance : Code := .seq (.constant 59 1) (.binary .add 22 22 59)

/-- Physical row preparation, owner selection and the cursor advance. -/
def body (strict diagonal : Code) : Code :=
  TeamRowPrepare.prepare.seq ((select strict diagonal).seq advance)

/-- Complete ordered-symbol scan at one team. -/
def scan (strict diagonal : Code) : Code :=
  TeamRowPrepare.setup.seq (.whileLt 22 23 (body strict diagonal))

/-- Chronological private bits from this team's roles alone. -/
def choices (l : TeamRowPrepare.Layout) (owner : ℕ → ℕ) (bits : ℕ → List Bool) :=
  (List.range (l.d*l.d)).flatMap fun q => if owner (q/l.d) = l.teamID then bits q else []

/-- Constant classification work at every ordered pair, with local work charged only
to the group that the physical owner table assigns to this team. -/
def ticks (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) :=
  TeamRowPrepare.setup.slots + (∑ q ∈ Finset.range (l.d*l.d),
    (TeamRowPrepare.prepare.slots+5 + if owner (q/l.d) = l.teamID then cost q else 0)) + 1

/-- An unsigned setup or preparation also preserves the vertex-directory cursor
whenever the assembled code never assigns register 7. -/
private theorem prepare_trace {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {n : ℕ} {P : NatState → Prop}
    (run : BoundedRun pub mac c s m n P) (unsigned : c.unsigned = true) (h7 : c.keeps 7 = true) :
    TraceRun pub mac c s m [] n (fun t mt => P (.ofWords t mt) ∧ t 7 = s 7) := by
  obtain ⟨es,t,mt,r,tr,cap,h⟩ := traceRun_unsigned run unsigned
  exact ⟨_,_,_,r,tr,cap,h,r.keepsReg h7⟩

private theorem run_advance {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i N : ℕ) (hi : i < N) (hc : readings s 22 = i)
    (hN : readings s 23 = N) :
    TraceRun pub mac advance s m [] 2 (fun t mt =>
      readings t 22 = i+1 ∧ readings t 23 = N ∧ t 7 = s 7 ∧ mt = m) := by
  have fit : i+1 < 2^w := Nat.lt_of_le_of_lt hi (hN ▸ (show readings s 23 < _ from (s 23).isLt))
  have one : 1 < 2^w := by omega
  have saf : advance.fixedSafe w (readings pub) (.ofWords s m) := by
    simp [advance,Code.fixedSafe,Code.fixedEval,Code.evalNat,Code.safeReadOnly,addressOpFits,NatState.ofWords,hc]
    exact ⟨fun he => by subst w; simp at one,fit⟩
  obtain ⟨es,t,mt,r,tr,cap,eqn,h7⟩ := prepare_trace (advance.runFixed pub mac s m saf) (by decide) (by decide)
  have rg := congrArg NatState.reg eqn
  refine ⟨_,_,_,r,tr,cap,?_,?_,h7,?_⟩
  · have e := congrFun rg 22
    simpa (config := {decide := true}) [advance,Code.fixedEval,Code.evalNat,NatState.ofWords,addressOp,hc] using e
  · exact (congrArg Fin.val (r.keepsReg (k := 23) (by decide))).trans hN
  · funext a
    exact Fin.ext (congrFun (congrArg NatState.mem eqn) a)

/-- A returning role body has advanced the semantic row prefix and retained the
two outer loop registers. The vertex cursor and all memory words are part of
the semantic prefix state. -/
def Next {w : ℕ} (l : TeamRowPrepare.Layout) (I : ℕ → Word w → Memory w → Prop)
    (q : ℕ) (t : Bank w) (mt : Memory w) :=
  I (q+1) (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = l.d*l.d

private theorem select_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (q : ℕ) (s : Bank w) (m : Memory w)
    (ready : TeamRowPrepare.ReadyRow l (readings m) q (.ofWords s m))
    (own : readings m (l.ownerBase+q/l.d) = owner (q/l.d))
    (skip : owner (q/l.d) ≠ l.teamID → I (q+1) (s 7) m)
    (diag : owner (q/l.d) = l.teamID → q/l.d = q%l.d →
      TraceRun pub mac diagonal s m (bits q) (cost q) (Next l I q))
    (both : owner (q/l.d) = l.teamID → q/l.d ≠ q%l.d →
      TraceRun pub mac strict s m (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (select strict diagonal) s m
      (if owner (q/l.d) = l.teamID then bits q else [])
      (2 + if owner (q/l.d) = l.teamID then cost q else 0) (Next l I q) := by
  have hteam : s 46 = s 47 ↔ owner (q/l.d) = l.teamID := by
    rw [← Fin.val_inj,show (s 46).val = _ from ready.owner,own,show (s 47).val = _ from ready.team]
  have hpair : s 48 = s 49 ↔ q/l.d = q%l.d := by
    rw [← Fin.val_inj,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]
  by_cases ho : owner (q/l.d) = l.teamID
  · rw [ite_eq_left ho,ite_eq_left ho]
    have chosen : TraceRun pub mac (if s 48 = s 49 then diagonal else strict)
        s m (bits q) (cost q) (Next l I q) := by
      by_cases he : q/l.d = q%l.d
      · rw [ite_eq_left (hpair.mpr he)]
        exact diag ho he
      · rw [ite_eq_right (hpair.not.mpr he)]
        exact both ho he
    have inner := TraceRun.branch chosen
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m (bits q) (1+cost q) (Next l I q) := by simpa [hteam.mpr ho] using inner
    exact outer.branch.mono (by omega) (fun _ _ h => h)
  · rw [ite_eq_right ho,ite_eq_right ho]
    have r : Runs pub mac .nop s m [RoutingISA.tick w] s m := Runs.localStep m rfl rfl
    have outer : TraceRun pub mac (if s 46 = s 47 then Code.ifEq 48 49 diagonal strict else .nop)
        s m [] 1 (Next l I q) := by
      rw [ite_eq_right (hteam.not.mpr ho)]
      exact ⟨_,_,_,r,by simp [DiagonalResidueRAM.TraceOK,RoutingISA.tick],le_rfl,
        skip ho,ready.cursor,ready.bound⟩
    exact outer.branch

/-- The full ordered physical scan concatenates the private bits of exactly the
team's owned row roles. Its final memory and vertex cursor satisfy the last
prefix of the supplied row invariant. -/
theorem scan_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner cost : ℕ → ℕ) (bits : ℕ → List Bool)
    (I : ℕ → Word w → Memory w → Prop) (s : Bank w) (m : Memory w)
    (fit : l.Fits w) (hf : readings pub 0 = l.frame) (start : I 0 (s 7) m)
    (inventory : ∀ q u mu, I q u mu → l.Fields (readings mu) ∧
      ∀ g < l.d, readings mu (l.ownerBase+g) = owner g)
    (skip : ∀ q < l.d*l.d, owner (q/l.d) ≠ l.teamID → ∀ u mu, I q u mu → I (q+1) u mu)
    (visit : ∀ q < l.d*l.d, owner (q/l.d) = l.teamID → ∀ u mu, I q (u 7) mu →
      TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu) →
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q)) :
    TraceRun pub mac (scan strict diagonal) s m (choices l owner bits) (ticks l owner cost)
      (fun t mt => I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let N := l.d*l.d
  let B q := if owner (q/l.d) = l.teamID then bits q else []
  let C q := if owner (q/l.d) = l.teamID then cost q else 0
  let J (q : ℕ) (t : Bank w) (mt : Memory w) :=
    I q (t 7) mt ∧ readings t 22 = q ∧ readings t 23 = N
  have regs (q : ℕ) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      readings t 22 = q ∧ readings t 23 = N := h.2
  have step (q : ℕ) (hq : q < N) (t : Bank w) (mt : Memory w) (h : J q t mt) :
      TraceRun pub mac (body strict diagonal) t mt (B q)
        (TeamRowPrepare.prepare.slots + (2+C q+2)) (J (q+1)) := by
    obtain ⟨fields,owners⟩ := inventory q (t 7) mt h.1
    have hd : 0 < l.d := by
      change q < l.d*l.d at hq
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hq
      omega
    have gfit : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
    have prep := prepare_trace
      (TeamRowPrepare.run_prepare pub mac l t mt q fit hf fields hq h.2.1 h.2.2)
      (by decide) TeamRowPrepare.prepare_keeps
    have next (u : Bank w) (mu : Memory w) (rd : TeamRowPrepare.ReadyRow l (readings mt) q (.ofWords u mu))
        (r7 : u 7 = t 7) :
        TraceRun pub mac ((select strict diagonal).seq advance) u mu ((B q)++[])
          (2+C q+2) (J (q+1)) := by
      obtain rfl : mu = mt := funext fun a => Fin.ext (congrFun rd.mem a)
      have inv : I q (u 7) mu := r7 ▸ h.1
      have sel := select_run pub mac strict diagonal l owner cost bits I q u mu rd
        (owners _ gfit) (fun ho => skip q hq ho (u 7) mu inv)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
        (fun ho he => by simpa [he] using visit q hq ho u mu inv rd)
      apply sel.seq
      intro v mv hv
      apply (run_advance pub mac v mv q N hq hv.2.1 hv.2.2).mono le_rfl
      rintro a ma ⟨ha,hb,h7,rfl⟩
      exact ⟨h7 ▸ hv.1,ha,hb⟩
    have run := prep.seq (fun u mu hpre => next u mu hpre.1 hpre.2)
    simpa only [body,List.nil_append,List.append_nil] using run
  have init := prepare_trace (TeamRowPrepare.run_setup pub mac l s m fit hf (inventory _ _ _ start).1)
    (by decide) TeamRowPrepare.setup_keeps
  have tail (u : Bank w) (mu : Memory w) (h22 : readings u 22 = 0) (h23 : readings u 23 = N)
      (hm : readings mu = readings m) (h7 : u 7 = s 7) :=
    trace_counted 22 23 (body strict diagonal) N (fun q => TeamRowPrepare.prepare.slots+(2+C q+2))
      B J regs step 0 (Nat.zero_le _) u mu (show J 0 u mu by
        have he : mu = m := funext fun a => Fin.ext (congrFun hm a)
        exact ⟨he ▸ h7 ▸ start,h22,h23⟩)
  have run := init.seq (fun u mu h => tail u mu h.1.1 h.1.2.1 h.1.2.2 h.2)
  have tickEq : ∀ q, TeamRowPrepare.prepare.slots+(2+C q+2)+1 =
      TeamRowPrepare.prepare.slots+5+C q := by intro q; omega
  simp only [tickEq] at run
  simpa only [choices,ticks,scan,N,J,List.nil_append,Nat.sub_zero,← List.range_eq_range',
    Nat.Ico_zero_eq_range,C,B,Nat.add_assoc] using run

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowFold
section
/-! # Chronological memory and vertex-directory image of the owned row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.Owned VPVNP.BurstRAM

/-- The two mutable outputs threaded through the group roles. -/
structure ViewState (w : ℕ) where
  /-- Word address of the next free vertex triple. -/
  out : ℕ
  /-- The entire physical RAM image, including shared views, private stores and declarations. -/
  mem : Memory w

/-- The public symbols corresponding to a native square-table ordinal. -/
def pairAt (d : ℕ) (q : Fin (d*d)) : Fin d × Fin d := finProdFinEquiv.symm q

/-- The successive physical row images in the exact order used by the native loop. -/
def fold {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w) :
    ℕ → ViewState w
  | 0 => start
  | q+1 =>
    let before := fold l owner step start q
    if h : q < l.d*l.d then
      let p := pairAt l.d ⟨q,h⟩
      if owner p.1 = l.teamID then step p.1 p.2 before else before
    else before

/-- One in-range row either updates the two outputs by its actual role or
retains them at the next ordinal. -/
theorem fold_succ {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) :
    fold l owner step start (q+1) =
      let p := pairAt l.d ⟨q,hq⟩
      let prev := fold l owner step start q
      if owner p.1 = l.teamID then step p.1 p.2 prev else prev := by
  simp only [fold,hq,dite_true]

/-- At an owned endpoint the role's exact memory transformer is applied once. -/
theorem fold_role {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 = l.teamID) :
    fold l owner step start (q+1) =
      step (pairAt l.d ⟨q,hq⟩).1 (pairAt l.d ⟨q,hq⟩).2 (fold l owner step start q) := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_left own]

/-- A row whose first group belongs to another team leaves both outputs in place. -/
theorem fold_skip {w : ℕ} (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (step : Fin l.d → Fin l.d → ViewState w → ViewState w) (start : ViewState w)
    (q : ℕ) (hq : q < l.d*l.d) (own : owner (pairAt l.d ⟨q,hq⟩).1 ≠ l.teamID) :
    fold l owner step start (q+1) = fold l owner step start q := by
  rw [fold_succ _ _ _ _ _ hq, ite_eq_right own]

/-- Numeric array lookup on in-range group indices; the default is never read
by the physical iterator. -/
def wordOwner {d : ℕ} (owner : Fin d → ℕ) (i : ℕ) := if h : i < d then owner ⟨i,h⟩ else 0

/-- Instantiate the native scan with the chronological row transformers. Each
owned row supplies its concrete emitted trace and resulting memory and pointer.
The final native state is the full ordered fold, including its unchanged input
words and all earlier row stores. -/
theorem scan_fold {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (strict diagonal : Code) (l : TeamRowPrepare.Layout) (owner : Fin l.d → ℕ)
    (cost : ℕ → ℕ) (bits : ℕ → List Bool) (step : Fin l.d → Fin l.d → ViewState w → ViewState w)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (hf : readings pub 0 = l.frame)
    (inventory : ∀ q, let z := fold l owner step ⟨readings s 7,m⟩ q
      l.Fields (readings z.mem) ∧ ∀ g : Fin l.d, readings z.mem (l.ownerBase+g.val) = owner g)
    (role : ∀ q : Fin (l.d*l.d), let p := pairAt l.d q
      let prev := fold l owner step ⟨readings s 7,m⟩ q.val
      let next := step p.1 p.2 prev
      owner p.1 = l.teamID → ∀ u : Bank w, readings u 7 = prev.out →
        TeamRowPrepare.ReadyRow l (readings prev.mem) q.val (.ofWords u prev.mem) →
        TraceRun pub mac (if p.1 = p.2 then diagonal else strict) u prev.mem (bits q.val) (cost q.val)
          (fun t mt => readings t 7 = next.out ∧ mt = next.mem ∧
            readings t 22 = q.val ∧ readings t 23 = l.d*l.d)) :
    let last := fold l owner step ⟨readings s 7,m⟩ (l.d*l.d)
    TraceRun pub mac (scan strict diagonal) s m (choices l (wordOwner owner) bits)
      (ticks l (wordOwner owner) cost) (fun t mt =>
        readings t 7 = last.out ∧ mt = last.mem ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d) := by
  let initial : ViewState w := ⟨readings s 7,m⟩
  let I (q : ℕ) (u : Word w) (mu : Memory w) :=
    u.val = (fold l owner step initial q).out ∧ mu = (fold l owner step initial q).mem
  have pubWords (q : ℕ) (u : Word w) (mu : Memory w) (ih : I q u mu) :
      l.Fields (readings mu) ∧ ∀ g < l.d, readings mu (l.ownerBase+g) = wordOwner owner g := by
    rw [ih.2]
    refine ⟨(inventory q).1,fun g hg => ?_⟩
    simpa only [wordOwner,hg,dite_true] using (inventory q).2 ⟨g,hg⟩
  have ownAt (q : ℕ) (hq : q < l.d*l.d) :
      wordOwner owner (q/l.d) = owner (pairAt l.d ⟨q,hq⟩).1 := by
    have hd : q/l.d < l.d := (pairAt l.d ⟨q,hq⟩).1.isLt
    simp only [wordOwner,hd,dite_true]
    rfl
  have skip (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) ≠ l.teamID)
      (u : Word w) (mu : Memory w) (ih : I q u mu) : I (q+1) u mu := by
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_skip _ _ _ _ _ hq (ownAt q hq ▸ ho)]
    exact ih
  have visit (q : ℕ) (hq : q < l.d*l.d) (ho : wordOwner owner (q/l.d) = l.teamID)
      (u : Bank w) (mu : Memory w) (ih : I q (u 7) mu)
      (ready : TeamRowPrepare.ReadyRow l (readings mu) q (.ofWords u mu)) :
      TraceRun pub mac (if q/l.d = q%l.d then diagonal else strict) u mu (bits q) (cost q) (Next l I q) := by
    let p := pairAt l.d ⟨q,hq⟩
    have owned : owner p.1 = l.teamID := ownAt q hq ▸ ho
    have eqn : (q/l.d = q%l.d) ↔ p.1 = p.2 := by
      change p.1.val = p.2.val ↔ p.1 = p.2
      exact Fin.val_inj
    have hm := ih.2
    subst mu
    have hcode : (if q/l.d = q%l.d then diagonal else strict) =
        (if p.1 = p.2 then diagonal else strict) := by
      by_cases he : p.1 = p.2
      · simp [he,eqn.mpr he]
      · simp [he,eqn.not.mpr he]
    rw [hcode]
    apply (role ⟨q,hq⟩ owned u ih.1 ready).mono le_rfl
    rintro t mt ⟨ptr,mem,cur,bound⟩
    refine ⟨?_,cur,bound⟩
    change _ = (fold l owner step initial (q+1)).out ∧ _ = (fold l owner step initial (q+1)).mem
    rw [fold_role _ _ _ _ _ hq owned]
    exact ⟨ptr,mem⟩
  have run := scan_run pub mac strict diagonal l (wordOwner owner) cost bits I s m fit hf
    ⟨rfl,rfl⟩ pubWords skip visit
  exact run.mono le_rfl fun _ _ h => ⟨h.1.1,h.1.2,h.2⟩

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowInverse
section
/-! # Inverting the ordered symbol-row dispatch

A returned execution gives one inner history per ordered pair, in increasing
cursor order. An unowned pair has empty inner history. Every entry records the
prepared state, the branch that ran, and the state passed to the next row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CellDispatch VPVNP.BurstRAM DiagonalResidueRAM TeamRowPrepare

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Inner execution selected by the owner table and the two decoded symbols. -/
inductive Visit (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (strict diagonal : Code) (q : ℕ) (s : Bank w) (m : Memory w) :
    List (TeamRAM.Event w) → Bank w → Memory w → Prop where
  | skip (miss : readings m (l.ownerBase+q/l.d) ≠ l.teamID) : Visit pub mac l strict diagonal q s m [] s m
  | offDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (different : q/l.d ≠ q%l.d) (run : Runs pub mac strict s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt
  | onDiagonal {es t mt} (owned : readings m (l.ownerBase+q/l.d) = l.teamID)
      (equal : q/l.d = q%l.d) (run : Runs pub mac diagonal s m es t mt) :
      Visit pub mac l strict diagonal q s m es t mt

/-- Exact sequence of physical rows, indexed by its intermediate states and trace.
The two dispatch ticks are the owner and diagonal tests for an owned row, or
the owner test and fall-through instruction for an unowned row. -/
inductive ReturnedRows (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : Layout) (strict diagonal : Code) :
    ℕ → Bank w → Memory w → List (List (TeamRAM.Event w)) → List (TeamRAM.Event w) →
    Bank w → Memory w → Prop where
  | done {s m} (cursor : readings s 22 = l.d*l.d) (bound : readings s 23 = l.d*l.d) :
      ReturnedRows pub mac l strict diagonal (l.d*l.d) s m [] [tick w] s m
  | row {q s m ps ys a bs b mt c rs gs t mz}
      (inRange : q < l.d*l.d) (prep : Runs pub mac TeamRowPrepare.prepare s m ps a m)
      (ready : ReadyRow l (readings m) q (.ofWords a m))
      (visit : Visit pub mac l strict diagonal q a m ys b mt)
      (bump : Runs pub mac advance b mt bs c mt)
      (tail : ReturnedRows pub mac l strict diagonal (q+1) c mt rs gs t mz) :
      ReturnedRows pub mac l strict diagonal q s m (ys::rs)
        (tick w :: ((ps ++ ((tick w :: tick w :: ys) ++ bs)) ++ gs)) t mz

/-- Number of rows remaining in the chronological history. -/
theorem ReturnedRows.length {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    q + rows.length = l.d*l.d := by
  induction h with
  | done => simp
  | row _ _ _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem unsignedTrace {c : Code} {s m es t mt}
    (run : Runs pub mac c s m es t mt) (hu : c.unsigned = true) : TraceOK es [] es.length := by
  have p := run.unsigned_events hu
  exact ⟨rfl,List.flatMap_eq_nil_iff.mpr (fun e he => (p e he).1),fun e he => (p e he).2⟩

/-- Administrative instructions consume no private words. Only the recovered
inner executions contribute to the chronological choice tape. -/
theorem ReturnedRows.choices {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    es.flatMap TeamRAM.Event.choices = rows.flatMap (List.flatMap TeamRAM.Event.choices) := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp [tick,(unsignedTrace prep (by decide)).2.1,(unsignedTrace bump (by decide)).2.1,ih]

/-- All signs are positive exactly when they are positive on every recovered
inner execution. -/
theorem ReturnedRows.signs_iff {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    (∀ e ∈ es, e.sign = .plus) ↔ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => simp [tick]
  | row _ prep _ _ bump _ ih =>
    simp only [List.mem_cons,List.mem_append,or_imp,forall_and,tick] at *
    grind [unsignedTrace prep (by decide),unsignedTrace bump (by decide),TraceOK]

private theorem ofBounded {c : Code} {s m es t mt budget P} (det : c.deterministic = true)
    (good : BoundedRun pub mac c s m budget P) (run : Runs pub mac c s m es t mt) :
    P (.ofWords t mt) := by
  obtain ⟨_,_,_,first,_,post⟩ := good
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic det run
  exact post

private theorem prepare_decode {l : Layout} {s m es t mt q}
    (fit : l.Fits w) (frame : readings pub 0 = l.frame) (fields : l.Fields (readings m))
    (more : q < l.d*l.d) (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac TeamRowPrepare.prepare s m es t mt) :
    mt = m ∧ ReadyRow l (readings m) q (.ofWords t mt) := by
  have ready := ofBounded (by decide) (run_prepare pub mac l s m q fit frame fields more cur bound) run
  exact ⟨funext fun j => Fin.ext (congrFun ready.mem j),ready⟩

private theorem owner_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    s 46 = s 47 ↔ readings m (l.ownerBase+q/l.d) = l.teamID := by
  rw [Fin.ext_iff,show (s 46).val = _ from ready.owner,show (s 47).val = _ from ready.team]

private theorem symbols_guard {l : Layout} {s : Bank w} {m : Memory w} {q}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) : s 48 = s 49 ↔ q/l.d = q%l.d := by
  rw [Fin.ext_iff,show (s 48).val = _ from ready.left,show (s 49).val = _ from ready.right]

private theorem select_decode {l : Layout} {strict diagonal : Code} {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m))
    (run : Runs pub mac (select strict diagonal) s m es t mt) :
    ∃ ys, es = tick w :: tick w :: ys ∧ Visit pub mac l strict diagonal q s m ys t mt := by
  obtain ⟨fs,rfl,h⟩ := eq_split run
  have owner := owner_guard ready
  have symbols := symbols_guard ready
  by_cases owned : readings m (l.ownerBase+q/l.d) = l.teamID
  · rw [ite_eq_left (owner.mpr owned)] at h
    obtain ⟨ys,rfl,hr⟩ := eq_split h
    by_cases same : q/l.d = q%l.d
    · rw [ite_eq_left (symbols.mpr same)] at hr
      exact ⟨ys,rfl,.onDiagonal owned same hr⟩
    · rw [ite_eq_right (symbols.not.mpr same)] at hr
      exact ⟨ys,rfl,.offDiagonal owned same hr⟩
  · rw [ite_eq_right (owner.not.mpr owned)] at h
    have nop : Runs pub mac .nop s m [tick w] s m := Runs.localStep m rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := nop.unique_of_deterministic rfl h
    exact ⟨[],rfl,.skip owned⟩

private theorem advance_decode {q : ℕ} {s m es t mt} (cur : readings s 22 = q)
    (fit : q+1 < 2^w) (run : Runs pub mac advance s m es t mt) :
    readings t 22 = q+1 ∧ t 23 = s 23 ∧ mt = m := by
  let a : Bank w := Function.update s 59 1
  let b : Bank w := Function.update a 22 (a 22 + a 59)
  have r : Runs pub mac advance s m ([tick w] ++ [tick w]) b m :=
    (Runs.localStep (c := .constant 59 1) m rfl rfl).seq (Runs.localStep (c := .binary .add 22 22 59) m rfl rfl)
  obtain ⟨rfl,rfl,rfl⟩ := r.unique_of_deterministic (by decide) run
  have one : (1 : Word w).val = 1 := word_val w 1 (by omega)
  have cap : (s 22).val + (1 : Word w).val < 2^w := by simpa only [← cur,one,readings] using fit
  have hw : 0 < w := by by_contra! he; have hw := Nat.eq_zero_of_le_zero he; subst w; simp at fit
  simp (config := {decide := true}) [b,a,readings,Fin.val_add_eq_of_add_lt cap,hw,←cur]

/-- A reachable input memory supplies the public frame, and a row's actual
branch preserves reachability. The two protected outer registers are checked
directly on each inserted program. -/
structure ScanFrame (l : Layout) (strict diagonal : Code) (reachable : Memory w → Prop)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) : Prop where
  fields : ∀ m, reachable m → l.Fields (readings m)
  strictCursor : strict.keeps 22 = true
  strictBound : strict.keeps 23 = true
  diagonalCursor : diagonal.keeps 22 = true
  diagonalBound : diagonal.keeps 23 = true
  visit : ∀ {q s m es t mt}, q < l.d*l.d → reachable m →
    ReadyRow l (readings m) q (.ofWords s m) → Visit pub mac l strict diagonal q s m es t mt → reachable mt

private theorem visit_regs {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) {s m q es t mt}
    (ready : ReadyRow l (readings m) q (.ofWords s m)) (visit : Visit pub mac l strict diagonal q s m es t mt) :
    readings t 22 = q ∧ readings t 23 = l.d*l.d := by
  cases visit with
  | skip => exact ⟨ready.cursor,ready.bound⟩
  | offDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.strictCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.strictBound)).trans ready.bound⟩
  | onDiagonal _ _ run =>
    exact ⟨(congrArg Fin.val (run.keepsReg F.diagonalCursor)).trans ready.cursor,
      (congrArg Fin.val (run.keepsReg F.diagonalBound)).trans ready.bound⟩

private theorem loop_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {k q : ℕ} {s m es t mt} (hlen : q+k = l.d*l.d) (hm : I q (s 7) m)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d)
    (run : Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt) :
    ∃ rows, ReturnedRows pub mac l strict diagonal q s m rows es t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  induction k generalizing q s m es with
  | zero =>
    simp only [Nat.add_zero] at hlen
    obtain ⟨rfl,rfl,rfl⟩ := while_last run (by change ¬readings s 22 < readings s 23; omega)
    subst q
    exact ⟨[],.done cur bound,hm,cur,bound⟩
  | succ k ih =>
    have more : q < l.d*l.d := by omega
    obtain ⟨gs,u,mu,fs,rfl,row,tail⟩ := while_next run (by change readings s 22 < readings s 23; omega)
    obtain ⟨ps,a,ma,ys,rfl,prep,finish⟩ := seq_split row
    obtain ⟨rfl,ready⟩ := prepare_decode fit frame (fields hm) more cur bound prep
    obtain ⟨ys,b,mb,bs,rfl,dispatch,bump⟩ := seq_split finish
    obtain ⟨inner,rfl,visit⟩ := select_decode ready dispatch
    obtain ⟨next,cursor,limit⟩ := step more (prep.keepsReg prepare_keeps ▸ hm) ready visit
    obtain ⟨inc,stable,rfl⟩ := advance_decode cursor ((Nat.succ_le_of_lt more).trans_lt fit.square) bump
    obtain ⟨rs,ht,hm',hc,hb⟩ := ih (by omega) (bump.keepsReg (k := 7) (by decide) ▸ next) inc
      ((congrArg Fin.val stable).trans limit) tail
    exact ⟨inner::rs,.row more prep ready visit bump ht,hm',hc,hb⟩

/-- Invert the complete scan while following a prefix invariant on the actual
row ordinal, vertex cursor, and memory. Only the currently visited row needs
to preserve the invariant, and its two outer register values are verified on
that return. -/
theorem scan_decode_indexed {l : Layout} {strict diagonal : Code}
    (I : ℕ → Word w → Memory w → Prop) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (fields : ∀ {q v m}, I q v m → l.Fields (readings m))
    (step : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) → Visit pub mac l strict diagonal q a ma ys b mb → Next l I q b mb)
    {s m es t mt} (hm : I 0 (s 7) m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      I (l.d*l.d) (t 7) mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d := by
  obtain ⟨init,a,ma,rest,rfl,start,loop⟩ := seq_split run
  obtain ⟨cur,bound,mem⟩ := ofBounded (by decide) (run_setup pub mac l s m fit frame (fields hm)) start
  have same : ma = m := funext fun j => Fin.ext (congrFun mem j)
  subst ma
  obtain ⟨rows,hr,hf,hc,hb⟩ := loop_decode_indexed I fit frame fields step (Nat.zero_add _)
    (start.keepsReg setup_keeps ▸ hm) cur bound loop
  exact ⟨init,a,rows,rest,rfl,start,hr,hf,hc,hb⟩

/-- Inversion with a memory-only invariant and protected outer registers. -/
theorem scan_decode {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
      ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt ∧
      reachable mt ∧ readings t 22 = l.d*l.d ∧ readings t 23 = l.d*l.d :=
  scan_decode_indexed (fun _ _ m => reachable m) fit frame (fun h => F.fields _ h)
    (fun hq h ready visit => ⟨F.visit hq h ready visit,visit_regs F ready visit⟩) hm run

theorem Visit.run {l : Layout} {strict diagonal : Code} {q s m es t mt}
    (h : Visit pub mac l strict diagonal q s m es t mt) (ready : ReadyRow l (readings m) q (.ofWords s m)) :
    Runs pub mac (select strict diagonal) s m (tick w :: tick w :: es) t mt := by
  apply Runs.ifEq
  cases h with
  | skip miss =>
    rw [ite_eq_right ((owner_guard ready).not.mpr miss)]
    exact Runs.localStep _ rfl rfl
  | offDiagonal owned different run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_right ((symbols_guard ready).not.mpr different)] using run
  | onDiagonal owned equal run =>
    rw [ite_eq_left ((owner_guard ready).mpr owned)]
    apply Runs.ifEq
    simpa only [ite_eq_left ((symbols_guard ready).mpr equal)] using run

/-- Replay the recovered history, with its exact native events and return state. -/
theorem ReturnedRows.runs {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt) :
    Runs pub mac (.whileLt 22 23 (body strict diagonal)) s m es t mt := by
  induction h with
  | done cur bound =>
    apply Runs.whileDone
    change ¬ readings _ 22 < readings _ 23
    rw [cur,bound]
    exact Nat.lt_irrefl _
  | row inRange prep ready visit bump _ ih =>
    have cur := (congrArg Fin.val (prep.keepsReg (k := 22) (by decide))).symm.trans ready.cursor
    have bound := (congrArg Fin.val (prep.keepsReg (k := 23) (by decide))).symm.trans ready.bound
    refine Runs.whileStep ?_ (prep.seq ((visit.run ready).seq bump)) ih
    change readings _ 22 < readings _ 23
    simpa only [readings,cur,bound] using inRange

/-- Exact event histories of the native team scan are exactly the histories
formed by its fixed setup and the ordered, owner-checked row executions. -/
theorem scan_iff_returnedRows {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    {s m es t mt} (hm : reachable m) :
    Runs pub mac (scan strict diagonal) s m es t mt ↔
      ∃ init a rows rest, es = init ++ rest ∧ Runs pub mac TeamRowPrepare.setup s m init a m ∧
        ReturnedRows pub mac l strict diagonal 0 a m rows rest t mt := by
  constructor
  · intro run
    obtain ⟨init,a,rows,rest,eqn,start,hr,_,_,_⟩ := scan_decode F fit frame hm run
    exact ⟨init,a,rows,rest,eqn,start,hr⟩
  · rintro ⟨_,_,_,_,rfl,start,hr⟩
    exact start.seq hr.runs

/-- A semantic history obtained from the returning roles. Its state boundaries
are the vertex-directory cursor and the entire shared memory, including every
scatter image. -/
inductive DecodedRows (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (count : ℕ) : ℕ → Word w → Memory w → List (List Bool) → Word w → Memory w → Prop where
  | done {v m} : DecodedRows step count count v m [] v m
  | row {q v m bs u mu rows z mz} (decoded : step q v m bs u mu)
      (tail : DecodedRows step count (q+1) u mu rows z mz) :
      DecodedRows step count q v m (bs::rows) z mz

private theorem decode_history {l : Layout} {strict diagonal : Code} {q s m rows es t mt}
    (h : ReturnedRows pub mac l strict diagonal q s m rows es t mt)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {k a ma ys b mb}, k < l.d*l.d → I k (a 7) ma →
      ReadyRow l (readings ma) k (.ofWords a ma) →
      Visit pub mac l strict diagonal k a ma ys b mb →
      step k (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (k+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    (start : I q (s 7) m) :
    DecodedRows step (l.d*l.d) q (s 7) m (rows.map (List.flatMap TeamRAM.Event.choices)) (t 7) mt ∧
      I (l.d*l.d) (t 7) mt ∧ ∀ ys ∈ rows, ∀ e ∈ ys, e.sign = .plus := by
  induction h with
  | done => exact ⟨.done,start,by simp⟩
  | row inRange prep ready visit bump _ ih =>
    have prepared := prep.keepsReg prepare_keeps
    have advanced := bump.keepsReg (k := 7) (by decide)
    obtain ⟨sem,post,sgn⟩ := decode inRange (prepared ▸ start) ready visit
    obtain ⟨rest,done,sgns⟩ := ih (advanced ▸ post)
    refine ⟨.row (prepared ▸ sem) (advanced ▸ rest),done,?_⟩
    simpa only [List.forall_mem_cons] using And.intro sgn sgns

/-- Branch-specific semantic inversions compose along an actual returned scan.
Its recovered private words concatenate in order, all signs are positive, and
the semantic final state retains the returned vertex cursor and complete memory. -/
theorem scan_interpret {l : Layout} {strict diagonal : Code} {reachable : Memory w → Prop}
    (F : ScanFrame l strict diagonal reachable pub mac) (fit : l.Fits w) (frame : readings pub 0 = l.frame)
    (I : ℕ → Word w → Memory w → Prop)
    (step : ℕ → Word w → Memory w → List Bool → Word w → Memory w → Prop)
    (decode : ∀ {q a ma ys b mb}, q < l.d*l.d → I q (a 7) ma →
      ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma ys b mb →
      step q (a 7) ma (ys.flatMap TeamRAM.Event.choices) (b 7) mb ∧ I (q+1) (b 7) mb ∧
        ∀ e ∈ ys, e.sign = .plus)
    {s m es t mt} (hm : reachable m) (hi : I 0 (s 7) m)
    (run : Runs pub mac (scan strict diagonal) s m es t mt) :
    ∃ words : List (List Bool), words.length = l.d*l.d ∧
      DecodedRows step (l.d*l.d) 0 (s 7) m words (t 7) mt ∧
      TraceOK es words.flatten es.length ∧ I (l.d*l.d) (t 7) mt := by
  obtain ⟨init,a,rows,rest,rfl,first,hr,_,_,_⟩ := scan_decode F fit frame hm run
  have keep := first.keepsReg setup_keeps
  obtain ⟨sem,done,sgns⟩ := decode_history hr I step decode (keep ▸ hi)
  have startTrace := unsignedTrace first (by decide)
  have restTrace : TraceOK rest (rows.flatMap (List.flatMap TeamRAM.Event.choices)) rest.length :=
    ⟨rfl,hr.choices,hr.signs_iff.mpr sgns⟩
  refine ⟨_,by simpa using hr.length,keep ▸ sem,?_,done⟩
  simpa only [List.nil_append,List.length_append,← List.flatMap_def] using startTrace.append restTrace

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowCoverage
section
/-! # Coverage of the actual endpoint roles by the distributed row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open Physical

/-- Every ordered view occurs at exactly its actual owner team and ordinal. -/
def visitEquiv {d : ℕ} {Team : Type*} (owner : Fin d → Team) :
    (Σ team : Team, {q : Fin (d*d) // owner (pairAt d q).1 = team}) ≃ Fin d × Fin d where
  toFun a := pairAt d a.2.val
  invFun p := ⟨owner p.1,finProdFinEquiv p,by simp [pairAt]⟩
  left_inv a := by
    obtain ⟨t,⟨q,hq⟩⟩ := a
    subst t
    simp [pairAt]
    exact Subtype.ext (finProdFinEquiv.apply_symm_apply q)
  right_inv p := by simp [pairAt]

/-- A co-owned strict pair still has two different physical endpoint visits. -/
theorem swapped_ordinals_ne {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    finProdFinEquiv (u,v) ≠ finProdFinEquiv (v,u) := by
  intro eqn
  exact huv (congrArg Prod.fst (finProdFinEquiv.injective eqn))

/-- Acceptance of every incident row at every physical team checks all unordered
rows, including repeated symbols. The global minimum check then forces the
unique declaration. -/
theorem rows_and_minimum_iff {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) :
    ((∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
        ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
          subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) ↔ passesLengths b s select D := by
  change (_ ∧ _) ↔ (∀ r j, D.2 r j = subtotals _ _ D.1 r j) ∧ _
  apply and_congr_left
  intro _
  constructor
  · intro checks row
    induction row using Sym2.inductionOn with
    | _ u v =>
      have check := checks (owner u) (finProdFinEquiv (u,v)) (by simp [pairAt])
      simpa [pairAt] using check
  · exact fun all _ q _ => all _

/-- The checked rows and the native minimum pin both the cut index and every
length entry to the values obtained from the recovered packet selectors. -/
theorem rows_force_declaration {n d blocks K h : ℕ} {Team : Type*} (owner : Fin d → Team)
    (b s : ℕ) (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d)
    (rows : ∀ team (q : Fin (d*d)), owner (pairAt d q).1 = team →
      ∀ j, D.2 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j =
        subtotals itemRow (crossCount b s select) D.1 (Sym2.mk (pairAt d q).1 (pairAt d q).2) j)
    (least : D.1 = firstMinimum (fun j => ∑ r, D.2 r j)) :
    D = (chosen b s select,subtotals itemRow (crossCount b s select) (chosen b s select)) :=
  (passesLengths_iff b s select D).mp ((rows_and_minimum_iff owner b s select D).mp ⟨rows,least⟩)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowVisitAt
section
/-! # Locating an actual ordered-pair visit in a returned team traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA VPVNP.BurstRAM TeamRowPrepare

/-- At each ordinal in the remaining interval there is an actual visit, with its
prepared control bank and input memory. A memory property propagated by the genuine
visits still holds at the chosen ordinal. -/
theorem ReturnedRows.visit_at {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {l : Layout} {strict diagonal : Code} {k r m rows es t mt}
    (returned : ReturnedRows pub mac l strict diagonal k r m rows es t mt)
    (resident : ℕ → Word w → Memory w → Prop) (start : resident k (r 7) m)
    (step : ∀ {q a ma gs u mu}, q < l.d*l.d → resident q (a 7) ma → ReadyRow l (readings ma) q (.ofWords a ma) →
      Visit pub mac l strict diagonal q a ma gs u mu → resident (q+1) (u 7) mu)
    (j : ℕ) (lo : k ≤ j) (hi : j < l.d*l.d) :
    ∃ a ma gs u mu, resident j (a 7) ma ∧ ReadyRow l (readings ma) j (.ofWords a ma) ∧
      Visit pub mac l strict diagonal j a ma gs u mu := by
  induction returned with
  | done => omega
  | @row q _ _ _ _ a _ b _ _ _ _ _ _ inRange prep ready visit bump _ ih =>
    have prep7 := prep.keepsReg prepare_keeps
    have bumped := bump.keepsReg (k := 7) (by decide)
    by_cases atHead : j = q
    · subst j
      exact ⟨a,_,_,b,_,prep7 ▸ start,ready,visit⟩
    · exact ih (bumped ▸ step inRange (prep7 ▸ start) ready visit) (by omega)

end Cube.TeamRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0320x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketStreams
section
/-! # The actual per-packet words shared by both incident groups

Private demand ends and within-group edges never enter the crossing suffix.
Changing the owned side, or its private bits, leaves the crossing stream
identical in every position. Prefix slices therefore feed each physical cursor
from one common ordered label-pair list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {n b h K s w : ℕ}

/-- Little-endian selector digits physically copied from a label-pair prefix. -/
def selectorStream (u : Selector n K h) : List Bool :=
  List.ofFn fun j : Fin (selectorWidth n K h) =>
    VPVNP.RAMSerialization.wordBits _ ⟨(selectorOrder n K h u).val,
      (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ j

/-- The two routed streams consumed by the actual selector-prefix copy. -/
theorem selector_streams (u : Selector n K h) :
    (selectorPositions u).filterMap Position.selectorBit = selectorStream u ∧
      (selectorPositions u).filterMap Position.crossBit = [] := by
  have eq : selectorPositions u = (selectorStream u).map Position.selector := by
    simp [selectorStream,selectorPositions,Function.comp_def]
  rw [eq]
  generalize selectorStream u = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => simp [List.filterMap_cons,Position.selectorBit,Position.crossBit,ih]

/-- The prefix has the fixed native selector width. -/
theorem selectorStream_length (u : Selector n K h) : (selectorStream u).length = selectorWidth n K h :=
  List.length_ofFn

/-- Actual packet crossing bits in the common bank order of its two owned views. -/
def crossingStream (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) : List Bool :=
  (bodyPositions (b := b) u i false (fun _ _ => false) z).filterMap Position.crossBit

/-- The copied crossing positions have the same bits in the same order for either owner. -/
theorem body_cross_stream (u : Selector n K h) (i : Fin (n+1)) (bit : Bool)
    (x : Ends n → Fin (h*b) → Bool) (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (bodyPositions u i bit x z).filterMap Position.crossBit = crossingStream b u i z := by
  let slots := List.ofFn fun k => (bodyOrder n b h s).symm k
  have fmt (bit : Bool) (x : Ends n → Fin (h*b) → Bool) :
      bodyPositions u i bit x z = slots.map (ownedPosition u i bit x z) := by
    simp [slots,bodyPositions,Function.comp_def]
  rw [crossingStream,fmt,fmt,List.filterMap_map,List.filterMap_map]
  apply List.filterMap_congr
  intro p _
  cases p with
  | inl q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl
  | inr q => rcases q with ⟨e,j⟩; simp only [Function.comp_def,ownedPosition]; split_ifs <;> rfl

/-- The crossing words in the physical pair bank have exactly the packet's declared directional length. -/
theorem crossingStream_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    (crossingStream b u i z).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) :=
  body_cross_length ..

/-- A contiguous sublist of a delivered stream is available at its actual pointer plus the prefix length. -/
theorem BitsAt.slice {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : BitsAt m base (pre++own++post)) : BitsAt m (base+pre.length) own := by
  intro k
  let j : Fin (pre++own++post).length := ⟨pre.length+k.val,by simp; omega⟩
  have eq := h j
  simp only [Fin.getElem_fin] at eq ⊢
  dsimp only [j] at eq
  have left : pre.length+k.val < (pre++own).length := by simp
  simpa only [Nat.add_assoc,List.getElem_append_left left,List.getElem_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left] using eq

/-- A complete routed stream simultaneously supplies each bit in every constituent interval. -/
theorem BitsAt.append {m : Memory w} {base : ℕ} {xs ys : List Bool}
    (hx : BitsAt m base xs) (hy : BitsAt m (base+xs.length) ys) : BitsAt m base (xs++ys) := by
  intro k
  simp only [Fin.getElem_fin]
  by_cases hk : k.val < xs.length
  · rw [List.getElem_append_left hk]
    exact hx ⟨k.val,hk⟩
  · have hi : k.val-xs.length < ys.length := by have := k.isLt; simp at this; omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hk)]
    have eq := hy ⟨k.val-xs.length,hi⟩
    simpa only [Fin.getElem_fin,Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_gt hk)] using eq

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCrossKeys
section
/-! # Decoding arbitrary raw cut bits in physical packet order

A crossing stream visits every active bit in the chosen direction once. The
physical source order gives an equivalence between its raw positions and
its dependent cut lanes, including selectors with zero width on an edge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.MotifBase

variable {n h K s : ℕ}

/-- One active bit of the chosen cut in a selected packet. -/
abbrev CrossLane (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :=
  Σ v : Vertex (n+1), Fin (payload (onEdge s) u.2 (v,i))

/-- The physical rectangular address of the cut lane. -/
def crossSlot (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) : BodySlot n b h s :=
  .inr ((q.1,i),⟨q.2.val,q.2.isLt.trans_le (supplyWidth_le u (q.1,i) s)⟩)

/-- Decode the finite slot only when it is a selected bit in the chosen direction. -/
def crossKey {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) : BodySlot n b h s → Option (CrossLane u i s)
  | .inl _ => none
  | .inr ((v,k),j) =>
    if k=i then if hj : j.val < payload (onEdge s) u.2 (v,i) then some ⟨v,⟨j.val,hj⟩⟩ else none else none

/-- The explicit slot map is the inverse of the successful key decoder. -/
theorem crossKey_iff {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) (slot : BodySlot n b h s)
    (q : CrossLane u i s) : crossKey u i slot = some q ↔ slot = crossSlot b u i q := by
  constructor
  · cases slot with
    | inl _ => simp [crossKey]
    | inr a =>
      obtain ⟨⟨v,k⟩,j⟩ := a
      simp only [crossKey]
      split_ifs with hk hj
      · intro he
        obtain rfl := Option.some.inj he
        subst k
        rfl
      · simp
      · simp
  · rintro rfl
    cases q with
    | mk v j => simp [crossSlot,crossKey,j.isLt]

/-- The active cut lanes in the precise order in which the native body reads them. -/
def crossKeys (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) : List (CrossLane u i s) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j => crossKey u i ((bodyOrder n b h s).symm j)

/-- Every selected-axis lane occurs in the raw crossing stream. -/
theorem crossKeys_mem (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) :
    q ∈ crossKeys b u i s := by
  refine List.mem_filterMap.mpr ⟨bodyOrder n b h s (crossSlot b u i q),List.mem_finRange _,?_⟩
  exact (crossKey_iff u i _ q).mpr (Equiv.symm_apply_apply ..)

/-- The traversal uses one raw position per cut lane, without duplicates. -/
theorem crossKeys_nodup (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j k hj q hq q' hq' eq
  subst q'
  apply hj.ne
  apply (bodyOrder n b h s).symm.injective
  exact ((crossKey_iff u i _ q).mp hq).trans ((crossKey_iff u i _ q).mp hq').symm

/-- Reading the concrete supply assignment on the cut-lane list gives the exact native crossing stream. -/
theorem crossingStream_eq_keys (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    crossingStream b u i z = (crossKeys b u i s).map (fun q => z (q.1,i) q.2) := by
  rw [crossingStream,bodyPositions,List.ofFn_eq_map,List.filterMap_map,crossKeys,List.map_filterMap]
  apply List.filterMap_congr
  intro j _
  simp only [Function.comp_def]
  cases (bodyOrder n b h s).symm j with
  | inl q =>
    rcases q with ⟨e,k⟩
    simp only [ownedPosition,crossKey]
    split_ifs <;> rfl
  | inr q =>
    rcases q with ⟨⟨v,k⟩,a⟩
    by_cases hk : k=i
    · subst k
      simp only [ownedPosition,crossKey,ite_true]
      split_ifs <;> rfl
    · simp only [ownedPosition,crossKey,hk,ite_false]
      split_ifs <;> rfl

/-- The number of cut keys is exactly the selected payload. -/
theorem crossKeys_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  have h := crossingStream_length (s := s) b u i (fun _ _ => false)
  rw [crossingStream_eq_keys,List.length_map] at h
  exact h

/-- A word of exactly the declared cut length has one and only one assignment
to the active cut bits. Its inverse reads the index of the lane in the native traversal. -/
noncomputable def crossingEquiv (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (CrossLane u i s → Bool) ≃ {xs : List Bool // xs.length = (crossKeys b u i s).length} := by
  classical
  let ks := crossKeys b u i s
  let ord := List.Nodup.getEquivOfForallMemList ks (crossKeys_nodup ..) (crossKeys_mem b u i)
  refine ⟨fun f => ⟨ks.map f,by simp [ks]⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simp [ks,xs.property])
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding in the cut-word equivalence preserves the actual table's crossing order. -/
theorem crossingEquiv_encode (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((crossingEquiv b u i s) fun q => z (q.1,i) q.2).val = crossingStream b u i z :=
  (crossingStream_eq_keys ..).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0322x2
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexCapacity
section
/-! # Exact capacity of the owned vertex directory

The cursor charges only valid packet trials. At the end of the row the
number of charged packets is precisely the physical strict-pair count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Finset

variable {n d blocks : ℕ}

/-- Number of physically selected packets before a local counter. -/
def selectedPrefix (i : Fin (n+1)) (pair : Symbols d) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (packetAtNat (blocks := blocks) i pair j).isSome.toNat

/-- The cursor reflects precisely the emitted triples at every intermediate trial. -/
theorem rowImage_cursor (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (k : ℕ) :
    (rowImage (blocks := blocks) i pair high base stride width out initial k).1 =
      out + selectedPrefix (blocks := blocks) i pair k * (3*2^n) := by
  induction k with
  | zero => simp [rowImage, selectedPrefix]
  | succ k ih =>
    rw [rowImage]
    have hs : selectedPrefix (blocks := blocks) i pair (k+1) =
        selectedPrefix (blocks := blocks) i pair k + (packetAtNat (blocks := blocks) i pair k).isSome.toNat :=
      sum_range_succ ..
    rw [hs]
    cases h : packetAtNat (blocks := blocks) i pair k with
    | none => simpa using ih
    | some p => simp [appendPacket,ih,Nat.add_mul,Nat.add_assoc]

/-- The final number of selected packets equals the explicit physical row cardinality. -/
theorem selectedPrefix_end (i : Fin (n+1)) (pair : Symbols d) :
    selectedPrefix (blocks := blocks) i pair (packetTrials n d blocks) = 2*blocks*(d.choose 2)^n := by
  unfold selectedPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  have part (t : Fin (packetTrials n d blocks)) :
      (packetAtNat (blocks := blocks) i pair t.val).isSome.toNat = if packetTrialValid t then 1 else 0 := by
    by_cases h : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,h]
  simp_rw [part]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  exact (Fintype.card_congr (packetRowEquiv i pair)).trans (card_packets_row i pair)

/-- Any one selected packet and all earlier output records fit inside the
exact row-sized buffer. -/
theorem selectedPrefix_capacity (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val + 1 ≤ 2*blocks*(d.choose 2)^n := by
  rw [← selectedPrefix_end i pair]
  have e : selectedPrefix (blocks := blocks) i pair (t.val+1) =
      selectedPrefix (blocks := blocks) i pair t.val + 1 := by
    unfold selectedPrefix
    rw [sum_range_succ, (selected_fields i pair t h).1]
    rfl
  rw [← e]
  apply sum_le_sum_of_subset_of_nonneg (range_mono t.isLt)
  exact fun _ _ _ => Nat.zero_le _

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexRow
section
/-! # A full native directory of all vertices incident to one packet row

The candidate loop visits one strict unordered symbol row. On a selected
packet it validates the stored selector and appends the vertices at the
team's designated lower or upper group. The proof tracks the shared memory
after every counter, including skipped counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex VPVNP.BurstRAM
open RoutingISA.Owned

variable {n d blocks w : ℕ}

/-- Native vertex directory writer for a team endpoint of one strict row. -/
def vertexRow (n : ℕ) : Code := rowLoop (packetCandidate n) vertexCallback

private def At (orig : Reg → ℕ) (cursor : ℕ) (img : ℕ × (ℕ → ℕ)) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = orig j) ∧
  z.reg 7 = img.1 ∧ z.reg 18 = cursor ∧ z.mem = img.2

private theorem advanceAt {orig : Reg → ℕ} {k : ℕ} {img : ℕ × (ℕ → ℕ)} {z : NatState}
    (h : At orig k img z) : At orig (k+1) img (increment 18 z) := by
  obtain ⟨rest,out,cursor,mem⟩ := h
  refine ⟨fun j hj h7 h18 => (Function.update_of_ne h18 ..).trans (rest j hj h7 h18),?_,?_,mem⟩
  · simpa (config := {decide := true}) [increment] using out
  · simp [increment,cursor]

/-- The native row returns exactly for binary, in-range selectors on all its
physical packets. It outputs the full half-cube directory, preserving the
input bank, and advances by three words per emitted vertex. -/
theorem vertexRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride out width count : ℕ)
    (s : Bank w) (m : Memory w) (ready : packetReady (blocks := blocks) i pair stride base 0 (.ofWords s m))
    (group : readings s 3 = (if high then pair.val.2 else pair.val.1).val)
    (coord : readings s 4 = i.val) (dim : readings s 5 = n) (output : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (hs : 0 < stride) (word : width ≤ w) (widthFit : width ≤ stride)
    (bankRoom : base + (d*d)^(n+1)*2*blocks*stride ≤ out)
    (directoryRoom : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w)
    (loopFit : packetTrials n d blocks < 2^w) (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros (vertexRow n) s m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then 2+emitPacketCost n width else 1))+1)
      (∀ p : Packet n d blocks, p.1.1 i = pair →
        SelectorRead.Valid (readings m) (bankAt base stride p) width count) fun z =>
      z.mem = (rowImage (blocks := blocks) i pair high base stride width out (readings m) (packetTrials n d blocks)).2 ∧
      z.reg 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      z.reg 18 = packetTrials n d blocks ∧
      ∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = readings s j := by
  let N := packetTrials n d blocks
  let img := rowImage (blocks := blocks) i pair high base stride width out (readings m)
  let I k := At (readings s) k (img k)
  let addr (t : Fin N) := base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride
  let good (t : Fin N) := SelectorRead.Valid (readings m) (addr t) width count
  have outFit : out < 2^w := by omega
  have space (t : Fin N) : addr t + width ≤ out := by
    have b := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair t)
    rw [Nat.succ_mul] at b
    dsimp only [addr]
    omega
  have stable : stableLow I := by
    intro k z y ⟨rest,h7,h18,mem⟩ hl hm
    exact ⟨fun j hj a b => (hl j hj).trans (rest j hj a b), (hl 7 (by decide)).trans h7,
      (hl 18 (by decide)).trans h18, hm.trans mem⟩
  rcases ready with ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩
  have regs k z (hi : I k z) : packetReady (blocks := blocks) i pair stride base k z := by
    obtain ⟨keep,_,cursor,_⟩ := hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cursor,?_⟩ <;>
      apply Eq.trans (keep _ (by decide) (by decide) (by decide)) <;> assumption
  have visit (t : Fin N) (h : packetTrialValid t) u mu (hi : I t.val (.ofWords u mu))
      (atPacket : packetAt i pair stride base t (.ofWords u mu)) :
      TestRun pub macros vertexCallback u mu (2+emitPacketCost n width) (good t) (nextAt I 18 t.val) := by
    obtain ⟨rest,outPtr,cursor,mem⟩ := hi
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    obtain ⟨found,row,orient,rank⟩ := selected_fields i pair t h
    change packetAtNat i pair t.val = some p at found
    have haddr : addr t = bankAt base stride p := congrArg (fun q => base+q*stride) rank
    obtain ⟨hb,ho,_⟩ := atPacket
    have frame := (rowImage_frame (blocks := blocks) i pair high base stride width out (readings m) t.val).2
    have agree (j : ℕ) (hj : j < width) : readings mu (addr t+j) = readings m (addr t+j) :=
      (congrFun mem _).trans (frame _ (by have := space t; omega))
    have congruence := selector_read_congr (count := count) agree
    have countFit := Nat.mul_le_mul_right (3*2^n) (selectedPrefix_capacity i pair t h)
    rw [Nat.add_mul,one_mul] at countFit
    have outputFit : (img t.val).1+3*2^n < 2^w := by
      dsimp only [img]
      rw [rowImage_cursor]
      omega
    have g : readings u 3 = (groupSymbol p i high).val := by
      rw [groupSymbol,row]
      exact (rest 3 (by decide) (by decide) (by decide)).trans group
    have upper : readings u 15 = (p.1.1 i).val.2.val := by
      rw [row]
      exact (rest 15 (by decide) (by decide) (by decide)).trans r15
    have run := vertexCallback_run (pub := pub) (macros := macros) p i high u mu upper (ho.trans orient.symm)
      g ((rest 4 (by decide) (by decide) (by decide)).trans coord)
      ((rest 5 (by decide) (by decide) (by decide)).trans dim) hb outPtr
      ((rest 8 (by decide) (by decide) (by decide)).trans bits)
      ((rest 9 (by decide) (by decide) (by decide)).trans choices) word ((space t).trans outFit.le)
      outputFit indices small
    apply run.mono le_rfl congruence.2
    rintro z ⟨newPtr,newMem,keep⟩
    have next : img (t.val+1) = appendPacket i high base stride width (readings m) p (img t.val) := by
      dsimp only [img]
      rw [rowImage,found]
    refine ⟨(keep 1 (by decide) (by decide)).trans ((rest 1 (by decide) (by decide) (by decide)).trans r1),
      (keep 18 (by decide) (by decide)).trans cursor, advanceAt ?_⟩
    refine ⟨fun j hj h7 h18 => (keep j hj h7).trans (rest j hj h7 h18), ?_,
      (keep 18 (by decide) (by decide)).trans cursor, ?_⟩
    · rw [next]; exact newPtr
    · rw [next]
      change z.mem = image _ _ _ _ _ _ _
      change z.mem = image (img t.val).1 (addr t) (SelectorRead.decoded (readings mu) (addr t) width).val
        (2^i.val) (ownerBit i p.1.2 high).toNat (readings mu) (2^n) at newMem
      change readings mu = (img t.val).2 at mem
      rw [congruence.1,mem,haddr] at newMem
      exact newMem
  have skip (t : Fin N) (h : ¬packetTrialValid t) z (hz : I t.val z) :
      I (t.val+1) (increment 18 z) := by
    have same : img (t.val+1) = img t.val := by simp [img,rowImage,packetAtNat,packetTrial,h]
    change At _ _ (img (t.val+1)) _
    rw [same]
    exact advanceAt hz
  have start : I 0 (.ofWords s m) := ⟨fun _ _ _ _ => rfl,output,r18,rfl⟩
  have run := packetRow_run pub macros i pair stride base vertexCallback (fun _ => 2+emitPacketCost n width)
    good I stable regs loopFit hs (fun t => (Nat.le_add_right _ _).trans_lt ((space t).trans_lt outFit)) visit skip s m start
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro chk p hp
      let t := (packetRowEquiv i pair).symm ⟨p,hp⟩
      have he : (packetRowEquiv i pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
      have k := trialPacketIndex_eq i pair t
      rw [he] at k
      simpa only [good,addr,k,bankAt] using chk t.val t.property
    · intro chk t ht
      let p := packetRowEquiv i pair ⟨t,ht⟩
      simpa only [good,addr,trialPacketIndex_eq i pair ⟨t,ht⟩,bankAt,p] using chk p.val p.property
  · rintro z ⟨rest,pointer,cursor,mem⟩
    exact ⟨mem,pointer.trans ((rowImage_cursor i pair high base stride width out (readings m) N).trans
      (congrArg (fun k => out+k*(3*2^n)) (selectedPrefix_end i pair))),cursor,rest⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexReadout
section
/-! # Recovering the physical origin of every emitted vertex record

The compact packet rank counts successful earlier trials. Multiplying it
by the half-cube size and adding the local vertex rank gives the triple's
actual location in the owned directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex Finset

variable {n d blocks : ℕ}

private theorem retain (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) {k l : ℕ} (hkl : k ≤ l) :
    let st := rowImage (blocks := blocks) i pair high base stride width out initial
    (st k).1 ≤ (st l).1 ∧ ∀ a < (st k).1, (st l).2 a = (st k).2 a := by
  induction hkl with
  | refl => exact ⟨le_rfl,fun _ _ => rfl⟩
  | @step l _ ih =>
    dsimp only at ih ⊢
    rw [rowImage]
    cases h : packetAtNat (blocks := blocks) i pair l with
    | none => exact ih
    | some p =>
      refine ⟨Nat.le_add_right_of_le ih.1,fun a ha => ?_⟩
      exact (image_outside _ _ _ _ _ _ _ a (.inl (ha.trans_le ih.1))).trans (ih.2 a ha)

/-- In the completed row, the three words at each dense rank are the bank of
the specified packet, its stored selector, and the canonical index of the
specified vertex at the local grouping symbol. -/
theorem rowImage_at (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride width out : ℕ)
    (initial : ℕ → ℕ) (t : Fin (packetTrials n d blocks)) (h : packetTrialValid t) (j : Fin (2^n)) :
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    let bank := bankAt base stride p
    let sel := (SelectorRead.decoded initial bank width).val
    let a := out+3*(selectedPrefix (blocks := blocks) i pair t.val * 2^n+j.val)
    let M := (rowImage (blocks := blocks) i pair high base stride width out initial (packetTrials n d blocks)).2
    M a = bank ∧ M (a+1) = sel ∧ M (a+2) = (Tally.vertexOrder (n+1) (owned p i high j).val).val := by
  intro p bank sel a M
  let img := rowImage (blocks := blocks) i pair high base stride width out initial
  let v := img t.val
  have here : img (t.val+1) = appendPacket i high base stride width initial p v := by
    dsimp only [img]
    rw [rowImage, (selected_fields i pair t h).1]
  have ca : a = v.1+3*j.val := by
    dsimp only [a,v,img]
    rw [rowImage_cursor]
    ring
  have keep : ∀ a < (img (t.val+1)).1, (img (packetTrials n d blocks)).2 a = (img (t.val+1)).2 a :=
    (retain (blocks := blocks) i pair high base stride width out initial (k := t.val+1) (l := packetTrials n d blocks) t.isLt).2
  have below : a+2 < (img (t.val+1)).1 := by
    rw [here,ca]
    change _ < v.1+3*2^n
    have := j.isLt
    omega
  change (img _).2 a = _ ∧ (img _).2 (a+1) = _ ∧ (img _).2 (a+2) = _
  rw [keep a (by omega),keep (a+1) (by omega),keep (a+2) below,here,ca]
  obtain ⟨x,y,_⟩ := image_at j.isLt v.1 bank sel (2^i.val) (ownerBit i p.1.2 high).toNat v.2
  exact ⟨x,y,image_vertex p i high j v.1 bank sel v.2⟩

theorem prefix_mono (i : Fin (n+1)) (pair : Symbols d) {k l : ℕ} (h : k ≤ l) :
    selectedPrefix (blocks := blocks) i pair k ≤ selectedPrefix (blocks := blocks) i pair l :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => Nat.zero_le _

/-- The counter's emitted prefix ranks enumerate every compact packet slot
exactly once. The inverse exists because the strict row cardinality is exact. -/
noncomputable def densePacketEquiv (i : Fin (n+1)) (pair : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃ Fin (2*blocks*(d.choose 2)^n) := by
  let rank (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) : Fin (2*blocks*(d.choose 2)^n) :=
    ⟨selectedPrefix (blocks := blocks) i pair t.val.val,selectedPrefix_capacity i pair t.val t.property⟩
  refine Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y e
    have strict (u v : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) (h : u.val < v.val) :
        (rank u).val < (rank v).val := by
      have step : selectedPrefix (blocks := blocks) i pair (u.val.val+1) =
          selectedPrefix (blocks := blocks) i pair u.val.val+1 := by
        unfold selectedPrefix
        rw [sum_range_succ, (selected_fields i pair u.val u.property).1]
        rfl
      have le := prefix_mono (blocks := blocks) i pair (k := u.val.val+1) (l := v.val.val) h
      change selectedPrefix (blocks := blocks) i pair u.val.val < _
      rwa [step] at le
    obtain h | h | h := lt_trichotomy x.val y.val
    · exact ((strict x y h).ne (congrArg Fin.val e)).elim
    · exact Subtype.ext h
    · exact ((strict y x h).ne (congrArg Fin.val e.symm)).elim
  · exact (Fintype.card_congr (packetRowEquiv i pair)).trans ((card_packets_row i pair).trans (Fintype.card_fin _).symm)

/-- The equivalence uses the numeric prefix seen by the executable loop. -/
theorem densePacketEquiv_val (i : Fin (n+1)) (pair : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    (densePacketEquiv i pair t).val = selectedPrefix (blocks := blocks) i pair t.val.val := rfl

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisits
section
/-! # The actual packet and vertex ordinals of a native team directory

Strict grouping rows enumerate dense successful packet-trial ranks followed
by the local half-cube vertex rank. The team's square traversal keeps exactly
the directed rows whose first symbol it owns. A co-located pair visits the
two disjoint half-cubes in their corresponding ordered rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Physical.VertexIndex RoutingISA.OwnedVertex
open scoped Classical

variable {n d : ℕ}

/-- Number of successfully decoded packet trials on a strict symbol pair. -/
def packets (n d blocks : ℕ) := 2*blocks*(d.choose 2)^n

/-- Chronological dense packet rank of the executable row, in both directions. -/
noncomputable def packet (axis : Fin (n+1)) (pair : Symbols d) (blocks : ℕ) :
    Fin (packets n d blocks) ≃ {p : Packet n d blocks // p.1.1 axis=pair} :=
  (densePacketEquiv axis pair).symm.trans (packetRowEquiv axis pair)

def vertexPair (axis : Fin (n+1)) (high : Bool) {blocks : ℕ} (p : Packet n d blocks) (j : Fin (2^n)) :=
  (p,(owned p axis high j).val)

noncomputable def atPair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (xy : Fin (packets n d blocks) × Fin (2^n)) :=
  vertexPair axis high (packet axis pair blocks xy.1).val xy.2

/-- The emitted triple at a fixed compact packet/vertex rank. -/
noncomputable def atRank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (i : Fin (packets n d blocks * 2^n)) : Packet n d blocks × Vertex (n+1) :=
  atPair axis pair high blocks (finProdFinEquiv.symm i)

private theorem at_coordinates (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (x : Fin (packets n d blocks)) (u : Fin (2^n)) :
    atRank axis pair high blocks (finProdFinEquiv (x,u)) = vertexPair axis high (packet axis pair blocks x).val u := by
  unfold atRank
  rw [Equiv.symm_apply_apply]
  rfl

/-- The exact fixed-length list appended by the strict native vertex emitter. -/
noncomputable def row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    List (Packet n d blocks × Vertex (n+1)) := List.ofFn (atRank axis pair high blocks)

/-- Recover the genuine local rank from a packet and vertex in this directed row. -/
noncomputable def rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) : Fin (packets n d blocks * 2^n) :=
  finProdFinEquiv ((packet axis pair blocks).symm ⟨p,hp⟩,(owned p axis high).symm ⟨v,hv⟩)

private theorem at_rank (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (p : Packet n d blocks) (v : Vertex (n+1)) (hp : p.1.1 axis = pair)
    (hv : vertexLabel p v axis = groupSymbol p axis high) :
    atRank axis pair high blocks (rank axis pair high blocks p v hp hv) = (p,v) := by
  unfold rank
  rw [at_coordinates,(packet axis pair blocks).apply_symm_apply,vertexPair,(owned p axis high).apply_symm_apply]

/-- This local list contains the true vertex exactly on its packet's grouping
pair and the selected side, regardless of the orientation bit. -/
theorem mem_row (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ row axis pair high blocks ↔ pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis=groupSymbol pv.1 axis high := by
  rw [row,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    let parts := finProdFinEquiv.symm i
    let p := packet axis pair blocks parts.1
    exact ⟨p.property,(owned p.val axis high parts.2).property⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨_,at_rank axis pair high blocks pv.1 pv.2 h₁ h₂⟩

theorem row_nodup (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) (blocks : ℕ) :
    (row axis pair high blocks).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  -- Reindex the source indices by the actual product order used by the loop.
  obtain ⟨i',rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨j',rfl⟩ := finProdFinEquiv.surjective j
  rcases i' with ⟨x,u⟩; rcases j' with ⟨y,v⟩
  rw [at_coordinates,at_coordinates] at hij
  simp only [vertexPair,Prod.mk.injEq] at hij
  obtain ⟨px,pv⟩ := hij
  obtain rfl : x=y := (packet axis pair blocks).injective (Subtype.ext px)
  obtain rfl : u=v := (owned _ axis high).injective (Subtype.ext pv)
  rfl

/-- The unique ordered grouping pair assigned to the given packet vertex. -/
def key (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) : Fin d × Fin d :=
  if cornerBits pv.1 pv.2 axis then (pv.1.1.1 axis).val.swap else (pv.1.1.1 axis).val

theorem key_fst (axis : Fin (n+1)) {blocks : ℕ} (pv : Packet n d blocks × Vertex (n+1)) :
    (key axis pv).1 = vertexLabel pv.1 pv.2 axis := by simp [key,vertexLabel]; split <;> rfl

private theorem key_pair (axis : Fin (n+1)) (pair : Symbols d) (high : Bool) {blocks : ℕ}
    (pv : Packet n d blocks × Vertex (n+1)) :
    key axis pv = (if high then pair.val.swap else pair.val) ↔
      pv.1.1.1 axis=pair ∧ vertexLabel pv.1 pv.2 axis = groupSymbol pv.1 axis high := by
  let z := pv.1.1.1 axis
  change (if cornerBits pv.1 pv.2 axis then z.val.swap else z.val) = (if high then pair.val.swap else pair.val) ↔
    z=pair ∧ (if cornerBits pv.1 pv.2 axis then z.val.2 else z.val.1) = (if high then z.val.2 else z.val.1)
  have zlt := z.property
  have plt := pair.property
  cases hb : cornerBits pv.1 pv.2 axis <;> cases high <;> simp only [Bool.false_eq_true,ite_false,ite_true, and_true]
  · exact Subtype.val_inj
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.1 < z.val.2) = (pair.val.2 < pair.val.1) at bad
      exact (plt.not_gt (bad.mp zlt)).elim
    · exact fun hh => (zlt.ne hh.2).elim
  · constructor
    · intro e
      have bad := congrArg (fun v : Fin d × Fin d => v.1<v.2) e
      change (z.val.2 < z.val.1) = (pair.val.1 < pair.val.2) at bad
      exact (zlt.not_gt (bad.mpr plt)).elim
    · exact fun hh => (zlt.ne hh.2.symm).elim
  · exact Prod.swap_injective.eq_iff.trans Subtype.val_inj

/-- The actual two possible strict emitter roles, with no vertices on a diagonal row. -/
noncomputable def orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) : List (Packet n d blocks × Vertex (n+1)) :=
  if h : lo<hi then row axis ⟨(lo,hi),h⟩ false blocks
  else if h : hi<lo then row axis ⟨(hi,lo),h⟩ true blocks else []

/-- Each emitted vertex has precisely this ordered pair of grouping symbols. -/
theorem mem_orderedRow (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ orderedRow axis blocks lo hi ↔ key axis pv = (lo,hi) := by
  rcases lt_trichotomy lo hi with less | rfl | greater
  · rw [orderedRow,dite_eq_left less,mem_row]
    exact (key_pair axis ⟨(lo,hi),less⟩ false pv).symm
  · simp only [orderedRow,lt_self_iff_false,dite_false,List.not_mem_nil,false_iff]
    intro h
    have diff : (key axis pv).1 ≠ (key axis pv).2 := by
      unfold key; split
      · exact (pv.1.1.1 axis).property.ne.symm
      · exact (pv.1.1.1 axis).property.ne
    exact diff ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  · rw [orderedRow,dite_eq_right greater.not_gt,dite_eq_left greater,mem_row]
    exact (key_pair axis ⟨(hi,lo),greater⟩ true pv).symm

theorem ordered_nodup (axis : Fin (n+1)) (blocks : ℕ) (lo hi : Fin d) :
    (orderedRow axis blocks lo hi).Nodup := by unfold orderedRow; split <;> first | exact row_nodup .. | (split <;> first | exact row_nodup .. | exact List.nodup_nil)

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0322x3
section


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeVisitTeams
section
/-! # The full cube product from actual ordered team vertex lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeVisits

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.VertexIndex
open FiniteDiagonal
open scoped Classical BigOperators


variable {n d : ℕ} {Team : Type*} [DecidableEq Team]

/-- The row appended at a true square-table ordinal when the team owns the first symbol. -/
noncomputable def teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d)) :
    List (Packet n d blocks × Vertex (n+1)) :=
  let v := TeamRows.pairAt d q
  if owner v.1=t then orderedRow axis blocks v.1 v.2 else []

/-- The exact list of vertices written by the team scan in successive directed row order. -/
noncomputable def teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    List (Packet n d blocks × Vertex (n+1)) :=
  (List.finRange (d*d)).flatMap (teamRow axis blocks owner t)

theorem mem_teamRow (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) (q : Fin (d*d))
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamRow axis blocks owner t q ↔ key axis pv=TeamRows.pairAt d q ∧ owner (TeamRows.pairAt d q).1=t := by
  by_cases h : owner (TeamRows.pairAt d q).1=t <;> simp [teamRow,h,mem_orderedRow]

/-- The list is exhaustive on the true grouping-symbol ownership fiber. -/
theorem mem_teamList (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team)
    (pv : Packet n d blocks × Vertex (n+1)) :
    pv ∈ teamList axis blocks owner t ↔ owner (vertexLabel pv.1 pv.2 axis)=t := by
  simp only [teamList,List.mem_flatMap,List.mem_finRange,true_and,mem_teamRow]
  constructor
  · rintro ⟨q,keyEq,who⟩
    rwa [← keyEq,key_fst] at who
  · intro who
    let q := finProdFinEquiv (key axis pv)
    have keyEq : key axis pv=TeamRows.pairAt d q := (finProdFinEquiv.symm_apply_apply (key axis pv)).symm
    exact ⟨q,keyEq,by rwa [← keyEq,key_fst]⟩

/-- A packet vertex cannot reappear in a different directed row or at a different
dense rank in the same row. This includes the co-located case. -/
theorem teamList_nodup (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    (teamList axis blocks owner t).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · by_cases h : owner (TeamRows.pairAt d q).1=t
    · simpa only [teamRow,h,ite_true] using ordered_nodup axis blocks (TeamRows.pairAt d q).1 (TeamRows.pairAt d q).2
    · simp [teamRow,h]
  · intro q r ne
    exact List.disjoint_left.mpr fun pv hq hr => ne (finProdFinEquiv.symm.injective
      (((mem_teamRow ..).mp hq).1.symm.trans ((mem_teamRow ..).mp hr).1))

/-- The emitted ordinal is a bijective numbering of the true owned vertex fiber. -/
noncomputable def teamEquiv (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (t : Team) :
    Fin (teamList axis blocks owner t).length ≃ {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} := by
  let xs := teamList axis blocks owner t
  let f (j : Fin xs.length) : {pv : Packet n d blocks × Vertex (n+1) // owner (vertexLabel pv.1 pv.2 axis)=t} :=
    ⟨xs.get j,(mem_teamList ..).mp (List.get_mem xs j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact (teamList_nodup axis blocks owner t).injective_get (congrArg Subtype.val h)
  · intro pv
    obtain ⟨j,hj⟩ := List.get_of_mem ((mem_teamList axis blocks owner t pv.val).mpr pv.property)
    exact ⟨j,Subtype.ext hj⟩

/-- Product over the genuine distributed directory, preserving every field entry
at the packet and vertex reached by its true native scan ordinal. -/
theorem team_product [Fintype Team] {R : Type*} [CommMonoid R]
    (axis : Fin (n+1)) (blocks : ℕ) (owner : Fin d → Team) (val : Packet n d blocks × Vertex (n+1) → R) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, val ((teamList axis blocks owner t).get j)) =
      ∏ pv : Packet n d blocks × Vertex (n+1), val pv := by
  refine Eq.trans (Finset.prod_congr rfl (fun t _ => (teamEquiv axis blocks owner t).prod_comp (fun pv => val pv.val))) ?_
  exact Fintype.prod_fiberwise (fun pv : Packet n d blocks × Vertex (n+1) => owner (vertexLabel pv.1 pv.2 axis)) val

variable {b h K s D blocks : ℕ} {F Sing : Type*} [CommRing F] [Fintype Team]

/-- The scalar actually stored for each owned visit at a fully assigned post-cube term. -/
def selected (entry : TableEntry n b h K s → F) (a : CubeTerm (Packet n d blocks) Sing n b h K s D)
    (pv : Packet n d blocks × Vertex (n+1)) : F :=
  entry (Tally.packetEntry D b s (a.2.2.1 pv.1) pv.2 (a.2.1 pv.1) (a.2.2.2 pv.1))

/-- On the actual selected cube term, the native team products are exactly all the
selected vertex-table factors. The axis and owner can be the public greedy allocation
computed from this term's selectors. -/
theorem cube_product (axis : Fin (n+1)) (owner : Fin d → Team) (entry : TableEntry n b h K s → F)
    (a : CubeTerm (Packet n d blocks) Sing n b h K s D) :
    (∏ t : Team, ∏ j : Fin (teamList axis blocks owner t).length, selected entry a ((teamList axis blocks owner t).get j)) =
      cubeTermWeight (fun _ => entry) (fun _ _ => 1) a := by
  rw [team_product,Fintype.prod_prod_type]
  simp only [cubeTermWeight,one_mul]
  rfl

end FiniteEvaluator.CubeVisits

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScatterRow
section
/-! # Native selected-packet scatter across a whole strict symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally Finset

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Entry state of the physical strict-row packet loop. -/
structure Entry (r : Bank w) (m : Memory w) : Prop where
  /-- All fields of the ordinary mixed-radix trial iterator. -/
  scan : packetReady (blocks := blocks) D.axis D.pair D.stride D.base 0 (.ofWords r m)
  /-- Local side's grouping symbol. -/
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = D.axis.val
  /-- Number of remaining coordinates. -/
  dim : readings r 5 = n
  /-- Selector bit width. -/
  width : readings r 8 = selectorWidth n K h
  /-- Cardinality of the selector range. -/
  count : readings r 9 = Fintype.card (Selector n K h)
  /-- Next routed selector word. -/
  selector : r 36 = word w D.selector
  /-- Next routed crossing word. -/
  crossing : r 37 = word w D.crossing

/-- Full physical packet-row postcondition at a chronological trial prefix. -/
structure At (r₀ : Bank w) (m₀ : Memory w) (k : ℕ) (r : Bank w) (m : Memory w) : Prop where
  /-- Persistent low words, excluding the live trial cursor. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j
  /-- Trial cursor. -/
  trial : readings r 18 = k
  /-- Routed selector cursor. -/
  selector : r 36 = word w (D.before m₀ k).sel
  /-- Routed crossing cursor. -/
  crossing : r 37 = word w (D.before m₀ k).cross
  /-- Actual complete memory image. -/
  memory : m = (D.before m₀ k).mem

private theorem bump {r₀ r : Bank w} {m₀ m : Memory w} {k : ℕ} (one : readings r 1 = 1)
    (trial : readings r 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j)
    (sel : r 36 = word w (D.before m₀ (k+1)).sel) (cross : r 37 = word w (D.before m₀ (k+1)).cross)
    (hm : m = (D.before m₀ (k+1)).mem) : D.At r₀ m₀ (k+1) (bumpBank r 18) m := by
  have fits : (r 18).val + (r 1).val < 2^w := by
    change readings r 18 + readings r 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update r 18 (r 18 + r 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Actual trial preparation, selector copying and validation, owner dispatch, and private
or routed stores for every selected packet of the row. The only nondeterministic bits are
the assigned local demands and internal supplies, in their native chronological order. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride)
    (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    TraceRun pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀
      (rowChoices packetTrialValid D.choices)
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)
      (D.At r₀ m₀ (packetTrials n d blocks)) := by
  let N := packetTrials n d blocks
  let I := D.At r₀ m₀
  let addr (t : Fin N) := D.base + trialPacketIndex d ((d*d)^D.axis.val) blocks D.pair.val.1.val D.pair.val.2.val t.val * D.stride
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = addr t ∧ readings r 25 = t.val/blocks%2 ∧ readings r 40 = if packetTrialValid t then 1 else 0
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := entry.scan
  have cap : N < 2^w := by change packetTrials n d blocks < _; rw [← r19]; exact (r₀ 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans r19⟩
  have space (t : Fin N) : addr t + D.stride ≤ 2^w := by
    have le := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt (trialPacketIndex_lt D.axis D.pair t))
    rw [Nat.succ_mul] at le
    dsimp only [addr]
    omega
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (packetCandidate n) r m [] (6*n+19) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have prep := packetCandidate_run pub mac r m D.axis D.pair t
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 2 (by decide) (by decide)).trans r2) ((low 10 (by decide) (by decide)).trans r10)
      ((low 11 (by decide) (by decide)).trans r11) ((low 12 (by decide) (by decide)).trans r12)
      ((low 13 (by decide) (by decide)).trans r13) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) ((low 16 (by decide) (by decide)).trans r16)
      ((low 17 (by decide) (by decide)).trans r17) hi.trial positive
      ((Nat.lt_add_of_pos_right positive).trans_le (space t))
    apply (packetCandidate_traced prep).mono le_rfl
    rintro y my ⟨⟨base,ori,_,flag,keep,mem⟩,sel,cross⟩
    exact ⟨⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      sel.trans hi.selector,cross.trans hi.crossing,(funext fun j => Fin.ext (congrFun mem j)).trans hi.memory⟩,base,ori,flag⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ packetTrialValid t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : packetTrialValid t <;> simp [flag,unit,h]
  have visit (t : Fin N) (ok : packetTrialValid t) r m (hp : P t r m) :
      TraceRun pub mac (ownedPacket n b h K s) r m (D.choices t) (ownedPacketCost n b h K s)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,base,ori,_⟩ := hp
    let p := D.packet t ok
    let c := D.cursor p (D.before m₀ t.val)
    obtain ⟨_,row,orient,rank⟩ := OwnedVertex.selected_fields D.axis D.pair t ok
    have eqRow : p.1.1 D.axis = D.pair := row
    have eqBase : addr t = c.dest := congrArg (fun k => D.base+k*D.stride) rank
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have grp : readings r 3 = (groupSymbol p D.axis D.high).val := by
      rw [groupSymbol,eqRow]
      exact (low 3 (by decide) (by decide)).trans entry.group
    have upper : readings r 15 = (p.1.1 D.axis).val.2.val :=
      (low 15 (by decide) (by decide)).trans (r15.trans ((congrArg (fun q : Symbols d => q.val.2.val) eqRow).symm))
    have fields : OwnerInput (K := K) (h := h) p D.axis D.high r :=
      ⟨upper,ori.trans orient.symm,grp,(low 4 (by decide) (by decide)).trans entry.axis,
        (low 5 (by decide) (by decide)).trans entry.dim,(low 8 (by decide) (by decide)).trans entry.width,
        (low 9 (by decide) (by decide)).trans entry.count⟩
    have ready := prepared_congr _ _ _ m
      (fun j hj => (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)) (prepared t ok)
    obtain ⟨pre,after⟩ := ready.split
    have room : c.dest+selectorWidth n K h ≤ 2^w := eqBase ▸ (Nat.add_le_add_left width _).trans (space t)
    obtain ⟨y,es,run,trace,cost,final,keep⟩ := ownedPacket_run (pub := pub) (mac := mac) src p D.axis D.high (D.select p)
      c r m fields hi.selector hi.crossing (base.trans eqBase) fit room pre (D.demand p) (D.supply p) after
    rw [ownedPacket_advance] at final
    refine ⟨es,y,_,run,by simpa only [choices,ok,dite_true,body,p] using trace,cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans r1))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) ((Nat.succ_le_of_lt t.isLt).trans_lt cap)
      (fun j hj hn => (keep j (by omega)).trans (hi.low j hj hn))
    · rw [D.before_visit m₀ t ok]
      exact final.1
    · rw [D.before_visit m₀ t ok]
      exact final.2.1
    · rw [D.before_visit m₀ t ok,selectors_advance,hi.memory]
      rfl
  have skip (t : Fin N) (no : ¬packetTrialValid t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1) hi.trial
      ((Nat.succ_le_of_lt t.isLt).trans_lt cap) hi.low
    · simpa only [D.before_skip m₀ t no] using hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (packetCandidate n) (ownedPacket n b h K s) (6*n+19) packetTrialValid D.choices
    (fun _ => ownedPacketCost n b h K s) I P regs prepare flag visit skip r₀ m₀
    ⟨fun _ _ _ => rfl,r18,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketTape
section
/-! # Realizing a complete chronological choice tape on a fixed packet row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM VPVNP.MotifBase
open DiagonalResidueRAM Tally ChoiceTape

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Replace just the bit assignments while retaining the selected ranks and physical layout. -/
def withWords (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) :=
  { D with demand := x, supply := z }

/-- Both routed input cursors depend only on the public selectors, even if every private bit
is changed. -/
theorem withWords_cursors (x z) (m : Memory w) (k : ℕ) :
    ((D.withWords x z).before m k).sel = (D.before m k).sel ∧
    ((D.withWords x z).before m k).cross = (D.before m k).cross := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [before,before]
    change (match RoutingISA.OwnedVertex.packetAtNat D.axis D.pair k with
      | none => _ | some p => (D.withWords x z).visit p _).sel = _ ∧ _
    split <;> simp_all [visit,withWords,crossLength]

/-- Recovered private fields still meet the initial source conditions as long as every routed
position agrees with its original requirement. -/
theorem prepared_withWords {src : Set ℕ} (m : Memory w) (ready : D.PreparedRow src m) (x z)
    (routed : ∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) :
    (D.withWords x z).PreparedRow src m := by
  intro t ok
  let p := D.packet t ok
  have same : (D.withWords x z).cursor p ((D.withWords x z).before m t.val) = D.cursor p (D.before m t.val) := by
    unfold cursor
    rw [(D.withWords_cursors x z m t.val).1,(D.withWords_cursors x z m t.val).2]
    rfl
  change Prepared src (selectorPositions (D.select p) ++ (D.withWords x z).body p)
    ((D.withWords x z).cursor p ((D.withWords x z).before m t.val)) m
  rw [same]
  exact (ready t ok).of_routed (by simp only [List.map_append,routed,p])

/-- Count the private digit slots of the packet at each actual candidate. -/
def privateWidth (t : Fin (packetTrials n d blocks)) :=
  if ok : packetTrialValid t then
    let p := D.packet t ok
    privateCount (bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high))
  else 0

/-- Bit fields off the visited row or off its owned side retain their original assignments.
In particular, all incoming crossing supplies are preserved. -/
def KeepsExterior (x : Packet n d blocks → Ends n → Fin (h*b) → Bool)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (D.select p).2 e) → Bool) : Prop :=
  ∀ p, (p.1.1 D.axis ≠ D.pair → x p = D.demand p ∧ z p = D.supply p) ∧
    (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
      x p e j = D.demand p e j) ∧
    (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z p e j = D.supply p e j)

/-- Every prescribed tape admits a physical demand/supply assignment whose native row consumes
its entire predicted prefix. Unvisited or non-owned values stay fixed. -/
theorem realize_tape (tape : ℕ → Bool) :
    ∃ x z, D.KeepsExterior x z ∧
      (∀ p, (D.body p).map Position.routed = ((D.withWords x z).body p).map Position.routed) ∧
      rowChoices packetTrialValid (D.withWords x z).choices =
        segment tape 0 (offset D.privateWidth (packetTrials n d blocks)) := by
  classical
  let modes (p : Packet n d blocks) := bodyModes b s (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  let rank (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :=
    ((packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩).val
  let rect (p : Packet n d blocks) := bodyPositions (b := b) (s := s) (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
  have draw (p : Packet n d blocks) :
      ∃ x z, (p.1.1 D.axis ≠ D.pair → x = D.demand p ∧ z = D.supply p) ∧
        (∀ e j, finTwoEquiv ((if e.2 then stop e.1 else start e.1) D.axis) ≠ ownerBit D.axis p.1.2 D.high →
          x e j = D.demand p e j) ∧
        (∀ e j, e.2 = D.axis ∨ finTwoEquiv (e.1 D.axis) ≠ ownerBit D.axis p.1.2 D.high → z e j = D.supply p e j) ∧
        (D.body p).map Position.routed = (rect p x z).map Position.routed ∧
        ∀ hp : p.1.1 D.axis = D.pair, (rect p x z).map Position.digit =
          fill tape (offset D.privateWidth (rank p hp).val) (modes p) := by
    by_cases hp : p.1.1 D.axis = D.pair
    · have read := fill_spec tape (offset D.privateWidth (rank p hp).val) (modes p)
      obtain ⟨x,z,ds,hx,hz,agree⟩ := bodyDigits_recover (D.select p) D.axis (ownerBit D.axis p.1.2 D.high)
        _ read.1 (D.demand p) (D.supply p)
      exact ⟨x,z,fun no => (no hp).elim,hx,hz,agree,fun _ => ds⟩
    · exact ⟨_,_,fun _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl,fun h => (hp h).elim⟩
  choose x z unchanged hx hz routed digits using draw
  refine ⟨x,z,fun p => ⟨unchanged p,hx p,hz p⟩,routed,?_⟩
  apply row_segment
  intro t
  by_cases ok : packetTrialValid t
  · let p := D.packet t ok
    have hp : p.1.1 D.axis = D.pair := (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property
    have inv : rank p hp = t := congrArg Subtype.val ((packetRowEquiv D.axis D.pair).symm_apply_apply ⟨t,ok⟩)
    have hd := digits p hp
    rw [inv] at hd
    rw [ite_eq_left ok,choices,dite_eq_left ok,privateWidth,dite_eq_left ok]
    change ((rect p (x p) (z p)).map Position.digit).flatMap Digit.choices = segment tape _ (privateCount (modes p))
    rw [hd,(fill_spec ..).2]
  · simp [ok,privateWidth,ChoiceTape.segment]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRowSelectors
section
/-! # Reading packet selectors after the packet and singleton scatters

Distinct packets occupy disjoint consecutive banks at their global indices.
The singleton array is a separate reservation. Thus the vertex-directory
pass can validate the actual stored selectors after all three scatter passes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_other (p q : Packet n d blocks) (different : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (selectorWidth n K h)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  let addr := bankAt D.base D.stride p+j.val
  let dst := bankAt D.base D.stride q
  have len : (D.body q).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s ≤ D.stride := by
    simpa [bankWidth,supplyBase,bodyWidth,Nat.add_assoc] using stride
  have out : addr < dst ∨ dst+selectorWidth n K h+bodyWidth n b h s ≤ addr := by
    have ne : packetIndex p ≠ packetIndex q := fun e => different (packetIndex_injective e)
    rcases lt_or_gt_of_ne ne with low | high
    · have step := Nat.mul_le_mul_right D.stride low
      change (packetIndex p+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inl (by have := j.isLt; omega)
    · have step := Nat.mul_le_mul_right D.stride high
      change (packetIndex q+1)*D.stride ≤ _ at step
      rw [Nat.add_mul,one_mul] at step
      dsimp only [addr,dst,bankAt]
      exact Or.inr (by omega)
  change image (D.body q) (dst+selectorWidth n K h) (image (selectorPositions (D.select q)) dst z.mem)
    addr = z.mem addr
  rw [image_outside _ _ _ (by rw [len]; omega)]
  apply image_outside
  have length : (selectorPositions (D.select q)).length = selectorWidth n K h := List.length_ofFn
  rw [length]; omega

/-- The final packet-bank prefix holds each physical selector after all other
packets have written their (disjoint) data rectangles. -/
theorem final_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (D.before m (packetTrials n d blocks)).mem)
      (bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  let base := bankAt D.base D.stride p
  have initial : SelectorRead.Stored (readings (D.before m (t.val.val+1)).mem) base (D.select p) := by
    rw [D.before_visit m t.val t.property,he]
    intro j
    have original := selectorImage_stored (D.before m t.val.val).mem base (D.select p) positive j
    have lower : base+j.val < base+selectorWidth n K h := Nat.add_lt_add_left j.isLt _
    change (image (D.body p) (base+selectorWidth n K h)
      (image (selectorPositions (D.select p)) base (D.before m t.val.val).mem) (base+j.val)).val = _
    rw [image_outside _ _ _ (.inl lower)]
    exact original
  have keep {k : ℕ} (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      SelectorRead.Stored (readings (D.before m k).mem) base (D.select p) := by
    induction lo with
    | refl => exact initial
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have diff : p ≠ D.packet u ok := by
          intro eqn
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ :=
            Subtype.ext (he.trans eqn)
          have ev := congrArg (fun x : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => x.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        intro j
        exact (congrArg Fin.val (D.visit_other p _ diff _ stride j)).trans (ih (by omega) j)
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact keep t.val.isLt le_rfl

end PacketRowData

namespace SingleRowData

variable {n d len w : ℕ} (D : SingleRowData n d len)

/-- Singleton writes leave every earlier-addressed packet word unchanged, at
every intermediate trial as well as at the end of the oriented row. -/
theorem before_below_bank (m : Memory w) (k addr : ℕ) (below : addr < D.bank) :
    (D.before m k).2 addr = m addr := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        exact (image_outside _ _ _ (.inl (below.trans_le (Nat.le_add_right _ _)))).trans ih
      · rw [D.before_skip m t yes]
        exact ih
    · simpa only [before,hk,dite_false] using ih

end SingleRowData

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamScatterRowClock
section
/-! # Team clock for the actual native packet and singleton scatter loops -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset

variable {n d : ℕ}

/-- Exact packet-row tick allowance from `PacketRowData.scatterRow_run`. -/
def packetTicks (n d blocks b h K s : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 +
    if packetTrialValid t then Scatter.ownedPacketCost n b h K s else 1)) + 1

/-- Exact ordered singleton-row tick allowance from `SingleRowData.scatterRow_run`. -/
def singleTicks (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  (∑ t : Fin (singlePairTrials n d), (6*n+20 + if singleTrialValid i u v t then
    Scatter.startSingle.slots+5*(blocks*width)+2 else 1)) + 1

/-- One owned role in an unordered row. A strict row scatters its packet
sides and both orientations of its singleton intervals. -/
def scatterRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then singleTicks blocks (h*b) i u v else
    packetTicks n d blocks b h K s + singleTicks blocks (h*b) i u v + singleTicks blocks (h*b) i v u

/-- Coefficient on the fixed-cost trial preparation in an owned row. -/
def scatterProbe (n : ℕ) := 2*(6*n+22+Scatter.startSingle.slots)+3

/-- Work factor for a raw packet wire or an actual singleton bit. -/
def scatterBit (n b h K s : ℕ) := max (4^n*(6*n+23+Scatter.ownedPacketCost n b h K s)) 5

private theorem packetCount_strict (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    packetCount blocks i sym.val.1 sym.val.2 =
      Fintype.card {p : Packet n d blocks // p.1.1 i = sym} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => packet_itemRow_eq_iff (width := 0) i sym _)

/-- Padded candidate work in a strict packet row is proportional to its physical packet count. -/
theorem packetTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (hne : u ≠ v) :
    packetTicks n d blocks b h K s ≤
      scatterBit n b h K s * packetCount blocks i u v + 1 := by
  let C := 6*n+23+Scatter.ownedPacketCost n b h K s
  have count : packetTrials n d blocks ≤ 4^n * packetCount blocks i u v := by
    rcases lt_or_gt_of_ne hne with huv | hvu
    · let sym : Symbols d := ⟨(u,v),huv⟩
      rw [packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
    · let sym : Symbols d := ⟨(v,u),hvu⟩
      have swap : packetCount blocks i u v = packetCount blocks i v u := by
        unfold packetCount
        rw [show Sym2.mk u v = Sym2.mk v u from Sym2.eq_swap]
      rw [swap,packetCount_strict blocks i sym]
      exact packetTrials_le_four_pow_card i sym
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ : Fin (packetTrials n d blocks), C := sum_le_sum fun t _ => by dsimp [C]; split <;> omega
    _ = packetTrials n d blocks*C := by simp
    _ ≤ (4^n*packetCount blocks i u v)*C := Nat.mul_le_mul_right _ count
    _ = (4^n*C)*packetCount blocks i u v := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_left ..)

private def singleProbe (n : ℕ) := 6*n+22+Scatter.startSingle.slots

/-- Only the valid ordered singleton families consume any per-bit ticks. -/
theorem singleTicks_le_trials (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    singleTicks blocks width i u v ≤ (6*n+22+Scatter.startSingle.slots)*(d^n)^2 +
      5*Fintype.card (SingleScan blocks width i u v) + 1 := by
  let good := singleTrialValid i u v
  have bits : (∑ t : Fin (singlePairTrials n d), if good t then 5*(blocks*width) else 0) =
      5*Fintype.card (SingleScan blocks width i u v) := by
    rw [← sum_filter, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,good]
    ring
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ t : Fin (singlePairTrials n d), (singleProbe n + if good t then 5*(blocks*width) else 0) :=
      sum_le_sum fun t _ => by
        by_cases h : good t <;> simp [singleProbe,show good t = singleTrialValid i u v t from rfl] at h ⊢ <;> simp [h] <;> omega
    _ = singleProbe n * singlePairTrials n d + 5*Fintype.card (SingleScan blocks width i u v) := by
      rw [sum_add_distrib,bits]; simp [Nat.mul_comm]
    _ = _ := by rw [pow_two]; rfl

/-- Concrete row callbacks used by the scatter code satisfy the generic physical-row budget. -/
theorem scatterRoleTicks_le_trials (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^n)^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  let C := scatterBit n b h K s
  let B := singleProbe n
  have zpos : 1 ≤ Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have cb : 5 ≤ C := le_max_right ..
  have pw : 0 < 2^n*(h*b) := Nat.mul_pos (pow_pos (by decide) _) positive
  let count := packetCount blocks i u v
  have wire := Nat.le_mul_of_pos_right count pw
  have cover := Nat.mul_le_mul_left C wire
  have probeEq : scatterProbe n*Z = 2*(B*Z)+3*Z := by dsimp [scatterProbe,B,singleProbe]; ring
  have h1 := singleTicks_le_trials blocks (h*b) i u v
  change singleTicks blocks (h*b) i u v ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i u v)+1 at h1
  by_cases diag : u = v
  · subst v
    have hd : Fintype.card (SingleScan blocks (h*b) i u u) = singleCount blocks (h*b) i u u :=
      Fintype.card_congr (singleDiagRowEquiv blocks (h*b) i u)
    rw [hd] at h1
    have bits := Nat.mul_le_mul_right (singleCount blocks (h*b) i u u) cb
    simp only [scatterRoleTicks,ite_true,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(_*_) + C*_)
    rw [probeEq]
    omega
  · have h2 := singleTicks_le_trials blocks (h*b) i v u
    change singleTicks blocks (h*b) i v u ≤ B*Z+5*Fintype.card (SingleScan blocks (h*b) i v u)+1 at h2
    have hc : Fintype.card (SingleScan blocks (h*b) i u v) + Fintype.card (SingleScan blocks (h*b) i v u) =
        singleCount blocks (h*b) i u v := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (singleStrictRowEquiv blocks (h*b) i u v diag)
    have bits : 5*Fintype.card (SingleScan blocks (h*b) i u v) + 5*Fintype.card (SingleScan blocks (h*b) i v u) ≤
        C*singleCount blocks (h*b) i u v := by
      rw [← Nat.mul_add,hc]
      exact Nat.mul_le_mul_right _ cb
    have pack := packetTicks_le blocks b h K s i u v diag
    change packetTicks n d blocks b h K s ≤ C*count+1 at pack
    simp only [scatterRoleTicks,diag,ite_false,rowRaw,Nat.mul_add]
    change _ ≤ scatterProbe n*Z + (C*(count*_) + C*_)
    rw [probeEq]
    omega

/-- The full-label preparation bound follows from the smaller exact two-tail bound. -/
theorem scatterRoleTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) (positive : 0 < h*b) :
    scatterRoleTicks blocks b h K s i u v ≤
      scatterProbe n*(d^(n+1))^2 + scatterBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (scatterRoleTicks_le_trials blocks b h K s i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The exact owned-role scatter work of a native team is within the paper's local clock. -/
theorem scatterTeamClock_le_exterior {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (X overhead s : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    teamClock (fun u : Fin l.groups => mem (teams.owners+u.val)) team.val overhead (scatterRoleTicks blocks b h K s D.1) ≤
      (overhead+scatterProbe n)*(l.groups^(n+1))^4 + scatterBit n b h K s*(1000000*X/256) :=
  teamClock_le_exterior result image team X overhead _ _ _ (fun u v => scatterRoleTicks_le _ _ _ _ _ _ u v positive) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeRowClock
section
/-! # Whole-team clock for scatter, declared-row tally and vertex emission

All three phases traverse the same physical row. The fixed-format packet
callbacks and the singleton bit tally have bounded costs per scatter trial.
The per-coordinate initialization and equality scan are charged separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Physical.Owned Finset RoutingISA

variable {n d : ℕ}

/-- The allowance of a native packet candidate loop with the indicated callback. -/
def packetScan (n d blocks callback : ℕ) :=
  (∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then callback else 1))+1

private theorem scale_scan {N : ℕ} (a b : Fin N → ℕ) (K : ℕ) (hk : 1 ≤ K)
    (bound : ∀ t, a t ≤ K*b t) : (∑ t, a t)+1 ≤ K*((∑ t, b t)+1) := by
  rw [Nat.mul_add,Finset.mul_sum,Nat.mul_one]
  exact Nat.add_le_add (sum_le_sum fun t _ => bound t) hk

private theorem packetScan_le (n d blocks b h K s callback : ℕ) :
    packetScan n d blocks callback ≤ (callback+1)*packetTicks n d blocks b h K s := by
  apply scale_scan _ _ _ (Nat.le_add_left 1 callback)
  intro t
  split_ifs with hv
  · have pos : 1 ≤ 6*n+22+Scatter.ownedPacketCost n b h K s := by omega
    have le := Nat.mul_le_mul_left callback pos
    rw [Nat.mul_one] at le
    rw [Nat.add_mul callback 1, Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem singleTally_le (blocks width : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    SingleTally.rowCost i u v (blocks*width) ≤ (13*(n+1)+8)*singleTicks blocks width i u v := by
  let k := 13*(n+1)+7
  change _ ≤ (k+1)*_
  apply scale_scan _ _ _ (Nat.le_add_left 1 k)
  intro t
  split_ifs with hv
  · let x := 6*n+20+(Scatter.startSingle.slots+5*(blocks*width)+2)
    have st : 3 ≤ Scatter.startSingle.slots := by decide
    have len : blocks*width ≤ x := by dsimp only [x]; omega
    have base : 6*n+20+5 ≤ x := by dsimp only [x]; omega
    have le := Nat.mul_le_mul_right k len
    rw [Nat.mul_comm x k] at le
    change 6*n+20+(5+blocks*width*k) ≤ (k+1)*x
    rw [Nat.add_mul k 1,Nat.one_mul]
    omega
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Actual local declaration tally. A strict tally has one packet and two ordered
singleton passes, with their initializations and intervening register swap. -/
def tallyTicks (blocks b h K : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  if u = v then 4+SingleTally.rowCost i u v (blocks*(h*b)) else
    packetScan n d blocks (PacketTally.cost n K h) + ((4+SingleTally.rowCost i u v (blocks*(h*b)))+
      (3+(4+SingleTally.rowCost i v u (blocks*(h*b)))))

/-- The numerical allowance agrees with the strict tally in either local role. -/
theorem tallyTicks_strict (blocks b h K : ℕ) (i : Fin (n+1)) (sym : Symbols d) :
    tallyTicks blocks b h K i sym.val.1 sym.val.2 = DeclaredRow.strictCost i sym blocks b K h ∧
    tallyTicks blocks b h K i sym.val.2 sym.val.1 = DeclaredRow.strictCost i sym blocks b K h := by
  constructor <;> simp only [tallyTicks,sym.property.ne,sym.property.ne',ite_false,DeclaredRow.strictCost,packetScan]
  omega

/-- The directory emitter runs only at strict rows and charges its true selector width. -/
def vertexTicks (n d blocks K h : ℕ) (u v : Fin d) :=
  if u = v then 0 else packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h))

/-- Constant relating a packet or singleton declaration tally to its scatter trial. -/
def tallyFactor (n K h : ℕ) := max (PacketTally.cost n K h+1) (13*(n+1)+8)

/-- Fixed-format factor for the half-cube directory writer. -/
def vertexFactor (n K h : ℕ) := 2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)+1

private theorem tallyTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    tallyTicks blocks b h K i u v ≤ tallyFactor n K h*scatterRoleTicks blocks b h K s i u v+11 := by
  let C := tallyFactor n K h
  have hp := (packetScan_le n d blocks b h K s (PacketTally.cost n K h)).trans
    (Nat.mul_le_mul_right _ (show PacketTally.cost n K h+1 ≤ C from le_max_left ..))
  have single (x y : Fin d) := (singleTally_le blocks (h*b) i x y).trans
    (Nat.mul_le_mul_right _ (show 13*(n+1)+8 ≤ C from le_max_right ..))
  have huv := single u v
  have hvu := single v u
  by_cases diag : u = v
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_true] at huv ⊢
    dsimp only [C] at huv
    omega
  · simp only [tallyTicks,scatterRoleTicks,diag,ite_false,Nat.mul_add]
    dsimp only [C] at hp huv hvu
    omega

private theorem vertexTicks_le (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :
    vertexTicks n d blocks K h u v ≤ vertexFactor n K h*scatterRoleTicks blocks b h K s i u v := by
  by_cases diag : u = v
  · simp [vertexTicks,diag]
  · simp only [vertexTicks,scatterRoleTicks,diag,ite_false]
    exact (packetScan_le n d blocks b h K s _).trans (Nat.mul_le_mul_left _ (by omega))

/-- Cost of one local group role, including fixed setup and a clear and comparison
at each coordinate, followed by the three actual selected-row phases. -/
def nativeRoleTicks (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  fixed + (n+1)*each + scatterRoleTicks blocks b h K s i u v +
    tallyTicks blocks b h K i u v + vertexTicks n d blocks K h u v

/-- Combined coefficient for the three fixed-format phases. -/
def phaseFactor (n K h : ℕ) := 1+tallyFactor n K h+vertexFactor n K h

/-- Coefficient on candidate scans and per-coordinate initialization. -/
def nativeProbe (n K h fixed each : ℕ) := fixed+(n+1)*each+11+phaseFactor n K h*scatterProbe n

/-- Coefficient on physical raw wires. -/
def nativeBit (n b h K s : ℕ) := phaseFactor n K h*scatterBit n b h K s

/-- The full checked row has a fixed preparation budget and a charge for exactly its raw inventory. -/
theorem nativeRoleTicks_le_trials (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^n)^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  let Z := (d^n)^2
  have hz : 0 < Z := pow_pos (pow_pos (Nat.zero_lt_of_lt u.isLt) _) _
  have hs := scatterRoleTicks_le_trials blocks b h K s i u v positive
  have ht := tallyTicks_le blocks b h K s i u v
  have hv := vertexTicks_le blocks b h K s i u v
  let k := fixed+(n+1)*each+11
  calc
    _ ≤ k+phaseFactor n K h*scatterRoleTicks blocks b h K s i u v := by
      simp only [nativeRoleTicks,k,phaseFactor,Nat.add_mul,Nat.one_mul]
      omega
    _ ≤ k*Z+phaseFactor n K h*(scatterProbe n*Z+scatterBit n b h K s*rowRaw blocks (h*b) i u v) :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ hz) (Nat.mul_le_mul_left _ hs)
    _ = _ := by dsimp only [nativeProbe,nativeBit,k,Z]; ring

/-- A full-label squared allowance also bounds each checked role. -/
theorem nativeRoleTicks_le (blocks b h K s fixed each : ℕ) (i : Fin (n+1)) (u v : Fin d)
    (positive : 0 < h*b) :
    nativeRoleTicks blocks b h K s fixed each i u v ≤
      nativeProbe n K h fixed each*(d^(n+1))^2 + nativeBit n b h K s*rowRaw blocks (h*b) i u v := by
  have hd : d^n ≤ d^(n+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt u.isLt)
  exact (nativeRoleTicks_le_trials blocks b h K s fixed each i u v positive).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) _)

/-- The numeric quotient and remainder in the native outer counter are exactly
the two coordinates of the finite product used to charge the ordered roles. -/
theorem linear_teamClock (d : ℕ) (owner cost : ℕ → ℕ) (team overhead : ℕ) :
    (∑ q ∈ range (d*d), (overhead + if owner (q/d) = team then cost q else 0)) =
      teamClock (fun u : Fin d => owner u.val) team overhead (fun u v => cost (finProdFinEquiv (u,v)).val) := by
  let f (p : Fin d × Fin d) := overhead + if owner p.1.val = team then cost (finProdFinEquiv p).val else 0
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ p, f p := Fintype.sum_equiv finProdFinEquiv.symm _ f fun q => by
      dsimp only [f]; rw [Equiv.apply_symm_apply]; rfl
    _ = _ := Fintype.sum_prod_type f

/-- Clock for the native linear dispatcher with its actual setup, classifications,
advances and final guard, using the weight cap of the team chosen by the schedule. -/
theorem nativeTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (cost : ℕ → ℕ) (positive : 0 < h*b)
    (role : ∀ u v : Fin l.groups, cost (finProdFinEquiv (u,v)).val ≤
      nativeRoleTicks blocks b h K s fixed each D.1 u v)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u)) cost ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 := by
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) cost team.val
    (TeamRowPrepare.prepare.slots+5)]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact teamClock_le_exterior result image team X _ _ _ _ (fun u v =>
    (role u v).trans (nativeRoleTicks_le blocks b h K s fixed each D.1 u v positive)) cap

/-- Read a physical role allowance at the corresponding linear counter position. -/
def roleAt {d : ℕ} (role : Fin d → Fin d → ℕ) (q : ℕ) :=
  if hq : q < d*d then
    let p := finProdFinEquiv.symm (⟨q,hq⟩ : Fin (d*d))
    role p.1 p.2
  else 0

/-- The actual ordered row key retrieves its role in either orientation. -/
theorem roleAt_pair {d : ℕ} (role : Fin d → Fin d → ℕ) (u v : Fin d) :
    roleAt role (finProdFinEquiv (u,v)).val = role u v := by
  simp only [roleAt,dite_eq_left (finProdFinEquiv (u,v)).isLt,Fin.eta,Equiv.symm_apply_apply]

/-- At the actual role allowance, the only length-dependent terms in the team clock
are the fourth power of the number of labels and the scaled team cap. -/
theorem nativeTeamTicks_at_roles {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s fixed each : ℕ) (positive : 0 < h*b)
    (cap : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (nativeRoleTicks blocks b h K s fixed each D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      TeamRowPrepare.setup.slots + ((TeamRowPrepare.prepare.slots+5+nativeProbe n K h fixed each)*
      (l.groups^(n+1))^4 + nativeBit n b h K s*(1000000*X/256)) + 1 :=
  nativeTeamTicks_le result image team dispatch hd ht X s fixed each _ positive
    (fun u v => (roleAt_pair _ u v).le) cap

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0336
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketReadback
section
/-! # Reading owned vertex words after the chronological packet-row scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.BurstRAM Tally
open RoutingISA.OwnedVertex (bankAt)


namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

/-- A visited packet changes memory only inside its own complete bank. -/
theorem visit_outside (p : Packet n d blocks) (z : State w) (a : ℕ)
    (away : a < bankAt D.base D.stride p ∨ bankAt D.base D.stride p + bankWidth n b h K s ≤ a) :
    (D.visit p z).mem a = z.mem a := by
  let base := bankAt D.base D.stride p
  have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  change a < base ∨ base+bankWidth n b h K s ≤ a at away
  change image _ (base+selectorWidth n K h) (image _ base z.mem) a = _
  rw [image_outside _ _ _ (by rw [len]; omega)]
  exact image_outside _ _ _ (by rw [pre]; omega)

/-- A lane in a different packet bank survives the entire update. -/
theorem visit_other_bank (p q : Packet n d blocks) (ne : p ≠ q) (z : State w)
    (stride : bankWidth n b h K s ≤ D.stride) (j : Fin (bankWidth n b h K s)) :
    (D.visit q z).mem (bankAt D.base D.stride p+j.val) = z.mem (bankAt D.base D.stride p+j.val) := by
  apply D.visit_outside
  have different : packetIndex p ≠ packetIndex q := fun eq => ne (packetIndex_injective eq)
  rcases lt_or_gt_of_ne different with less | more
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt less)
    rw [Nat.succ_mul] at st
    exact Or.inl (by unfold bankAt; have := j.isLt; omega)
  · have st := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt more)
    rw [Nat.succ_mul] at st
    exact Or.inr (by unfold bankAt; omega)

/-- A predicate preserved by every selected update holds after every prefix of the row. -/
theorem before_invariant (m : Memory w) (P : Memory w → Prop) (initial : P m)
    (keep : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ z : State w,
      P z.mem → P (D.visit p z).mem) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    P (D.before m k).mem := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok]
      exact keep _ (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property _ (ih (by omega))
    · rw [D.before_skip m t ok]
      exact ih (by omega)

/-- The bank of a selected packet at the end of its row equals its own chronological update. -/
theorem final_word (m : Memory w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (j : Fin (bankWidth n b h K s)) :
    let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
    let a := bankAt D.base D.stride p+j.val
    (D.before m (packetTrials n d blocks)).mem a = (D.visit p (D.before m t.val.val)).mem a := by
  intro t a
  have he : D.packet t.val t.property = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have done (k : ℕ) (lo : t.val.val+1 ≤ k) (hi : k ≤ packetTrials n d blocks) :
      (D.before m k).mem a = (D.visit p (D.before m t.val.val)).mem a := by
    induction lo with
    | refl => rw [D.before_visit m t.val t.property,he]
    | @step l prev ih =>
      let u : Fin (packetTrials n d blocks) := ⟨l,hi⟩
      by_cases ok : packetTrialValid u
      · rw [D.before_visit m u ok]
        have ne : p ≠ D.packet u ok := by
          intro eq
          have er : packetRowEquiv D.axis D.pair t = packetRowEquiv D.axis D.pair ⟨u,ok⟩ := Subtype.ext (he.trans eq)
          have ev := congrArg (fun k : {t : Fin (packetTrials n d blocks) // packetTrialValid t} => k.val.val)
            ((packetRowEquiv D.axis D.pair).injective er)
          change t.val.val = l at ev
          exact Nat.not_succ_le_self l (ev ▸ prev)
        exact (D.visit_other_bank p _ ne _ stride j).trans (ih (by omega))
      · rw [D.before_skip m u ok]
        exact ih (by omega)
  exact done _ t.val.isLt le_rfl

/-- The full selector, demand, and supply inputs of an owned vertex after the actual row scan. -/
theorem final_vertexAt (m : Memory w) (hw : 0 < w) (stride : bankWidth n b h K s ≤ D.stride)
    (p : Packet n d blocks) (row : p.1.1 D.axis = D.pair) (v : Vertex (n+1))
    (owned : vertexLabel p v D.axis = groupSymbol p D.axis D.high) :
    VertexAt (D.before m (packetTrials n d blocks)).mem (bankAt D.base D.stride p)
      (D.select p) v (D.demand p) (D.supply p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,row⟩
  have atVisit := image_vertexAt hw (bankAt D.base D.stride p) (D.before m t.val.val).mem (D.select p)
    D.axis (ownerBit D.axis p.1.2 D.high) v ((vertex_iff ..).mp owned) (D.demand p) (D.supply p)
  change VertexAt (D.visit p (D.before m t.val.val)).mem _ _ _ _ _ at atVisit
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,bound⟩)).trans (atVisit.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,below⟩)).trans (atVisit.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.final_word m stride p row ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (atVisit.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketPreservation
section
/-! # Retaining already scattered vertices when both endpoint groups share a team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA Physical Physical.Owned Physical.VertexIndex VPVNP.MotifBase VPVNP.BurstRAM DiagonalResidueRAM Tally
open RoutingISA.OwnedVertex (bankAt)

/-- A reserved unused slot has no physical store. Its original word survives the list of opcodes. -/
theorem image_unused {w : ℕ} (ps : List Position) (dst : ℕ) (m : Memory w) (k : Fin ps.length)
    (none : ps[k].value = Option.none) : image ps dst m (dst+k.val) = m (dst+k.val) := by
  induction ps generalizing dst m with
  | nil => exact Fin.elim0 k
  | cons p ps ih =>
    refine Fin.cases ?_ (fun j => ?_) k none
    · intro h
      have e : p.value = Option.none := h
      rw [image,image_outside _ _ _ (Or.inl (by simp)),Position.write,e]
    · intro h
      have preserved := ih (dst+1) (p.write dst m) j h
      have other : p.write dst m (dst+1+j.val) = m (dst+1+j.val) := by
        cases p <;> simp [Position.write,Position.value,Function.update_of_ne (show dst+1+j.val ≠ dst by omega)]
      simpa [image,Nat.add_assoc,Nat.add_comm 1] using preserved.trans other

namespace PacketRowData

variable {n d blocks b h K s w : ℕ} (D : PacketRowData n d blocks b h K s)

private theorem visit_keeps_body (p : Packet n d blocks) (z : State w) (hw : 0 < w)
    (q : BodySlot n b h s) (bit : Bool)
    (ok : (ownedPosition (D.select p) D.axis (ownerBit D.axis p.1.2 D.high) (D.demand p) (D.supply p) q).value ∈
      ([some bit,none] : List (Option Bool)))
    (old : (z.mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat) :
    ((D.visit p z).mem (bankAt D.base D.stride p+selectorWidth n K h+(bodyOrder n b h s q).val)).val = bit.toNat := by
  let base := bankAt D.base D.stride p
  let sel := image (selectorPositions (D.select p)) base z.mem
  let j := bodyOrder n b h s q
  have len : (D.body p).length = bodyWidth n b h s := List.length_ofFn
  let k : Fin (D.body p).length := ⟨j.val, by rw [len]; exact j.isLt⟩
  have state : (D.body p)[k].value ∈ ([some bit,none] : List (Option Bool)) := by
    simpa only [body,bodyPositions,List.getElem_ofFn,Fin.getElem_fin,k,j,Fin.eta,Equiv.symm_apply_apply] using ok
  change (image (D.body p) (base+selectorWidth n K h) sel (base+selectorWidth n K h+k.val)).val = bit.toNat
  simp only [List.mem_cons,List.not_mem_nil,or_false] at state
  obtain assigned | skipped := state
  · rw [image_at _ _ _ k assigned]
    exact Nat.mod_eq_of_lt (bit.toNat_le.trans_lt (one_lt_pow₀ (by decide) hw.ne'))
  · rw [image_unused _ _ _ k skipped]
    have pre : (selectorPositions (D.select p)).length = selectorWidth n K h := List.length_ofFn
    have stay := image_outside (selectorPositions (D.select p)) base z.mem (a := base+selectorWidth n K h+k.val)
      (Or.inr (by rw [pre]; omega))
    exact (congrArg Fin.val stay).trans old

/-- Visiting the same packet from either symbol side preserves every previously correct
vertex lookup. Crossing and selector words are shared, and an unused local slot has no store. -/
theorem visit_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (z : State w)
    (hw : 0 < w)
    (old : VertexAt z.mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) :
    VertexAt (D.visit p z).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  let base := bankAt D.base D.stride p
  constructor
  · intro j
    have body := image_outside (D.body p) (base+selectorWidth n K h) (image (selectorPositions (D.select p)) base z.mem)
      (a := base+j.val) (Or.inl (Nat.add_lt_add_left j.isLt base))
    exact (congrArg Fin.val body).trans ((selectorImage_stored z.mem base (D.select p) (one_lt_pow₀ (by decide) hw.ne')) j)
  · intro e atV j
    rw [← bodyOrder_end (s := s) e j,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inl (e,j))
    · simp only [ownedPosition]; split_ifs <;> simp [Position.value]
    · rw [Nat.add_assoc,bodyOrder_end]
      exact old.demand e atV j
  · intro e atV j
    let k : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (D.select p) e s)⟩
    rw [show j.val = k.val from rfl,← bodyOrder_supply (b := b) e k,← Nat.add_assoc]
    apply D.visit_keeps_body p z hw (.inr (e,k))
    · simp only [ownedPosition,dite_eq_left (show k.val < payload (onEdge s) (D.select p).2 e from j.isLt)]
      split_ifs <;> simp [Position.value,k]
    · rw [Nat.add_assoc,bodyOrder_supply]
      exact old.supply e atV j

/-- Every prefix of a subsequent oriented row preserves a previously correct vertex. -/
theorem before_preserves_vertexAt (p : Packet n d blocks) (v : Vertex (n+1)) (m : Memory w) (hw : 0 < w)
    (stride : bankWidth n b h K s ≤ D.stride)
    (old : VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p))
    (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    VertexAt (D.before m k).mem (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p) := by
  apply D.before_invariant m (fun m => VertexAt m (bankAt D.base D.stride p) (D.select p) v (D.demand p) (D.supply p)) old _ k hk
  intro q _ z previous
  by_cases eq : p = q
  · subst q; exact D.visit_preserves_vertexAt p v z hw previous
  constructor
  · intro j
    have bound : j.val < bankWidth n b h K s := by unfold bankWidth supplyBase; have := j.isLt; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,bound⟩)).trans (previous.selector j)
  · intro e atV j
    have bound := (demandOffset_range (K := K) e j).2
    have below : demandOffset n b h K e j < bankWidth n b h K s := by unfold bankWidth; omega
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,below⟩)).trans (previous.demand e atV j)
  · intro e atV j
    exact (congrArg Fin.val (D.visit_other_bank p q eq z stride ⟨_,(supplyOffset_range (b := b) (D.select p) e j).2⟩)).trans
      (previous.supply e atV j)

end PacketRowData
end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketStage
section
/-! # Packet scatter and vertex stages from the installed side of an owned row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Cube.Physical.Owned Cube.Tally DiagonalResidueRAM VPVNP.BurstRAM Owned OwnedVertex

variable {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
variable (D : PacketRowData n l.d l.blocks b h K s)

/-- Fixed native packet scatter including its register initialization. -/
def packetStage (n b h K s : ℕ) : Code :=
  .seq (OwnedRowSetup.packet n b h K s) (rowLoop (packetCandidate n) (ownedPacket n b h K s))

/-- Cost of initializing and traversing the packet candidates with their actual callback. -/
def packetStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots +
    ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)

/-- Common word-fit conditions for both the packet scatter and the later vertex pass. -/
structure PacketRoom (l : OwnedRowSetup.Layout) (w n b h K s frame : ℕ) : Prop where
  /-- Frame addresses and local mixed-radix operands. -/
  layout : l.Fits w n frame
  /-- Local packet counter bound fits. -/
  trials : packetTrials n l.d l.blocks < 2^w
  /-- Selector and physical vertex ranges fit the actual machine word. -/
  keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w
  /-- The fixed packet bank stride fits the machine word. -/
  stride : bankWidth n b h K s < 2^w
  /-- The packet bank has at least one physical position. -/
  positive : 0 < bankWidth n b h K s
  /-- The exclusive end of the full stable packet bank. -/
  bank : l.bank+(l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s ≤ 2^w

/-- Scalar and memory effects of the real setup, including all inputs subsequently
consumed by the packet scatter and the vertex-directory callback. -/
theorem preparePacketStage (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) :
    TraceRun pub mac (OwnedRowSetup.packet n b h K s) r m [] (OwnedRowSetup.packet n b h K s).slots
      (fun t mt => packetReady (blocks := l.blocks) D.axis D.pair D.stride D.base 0 (.ofWords t mt) ∧
        readings t 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val ∧
        readings t 5 = n ∧ readings t 8 = selectorWidth n K h ∧
        readings t 9 = Fintype.card (Selector n K h) ∧
        (∀ j, OwnedRowSetup.Held j → readings t j = readings r j) ∧ mt = m) := by
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  apply (traceRun_unsigned (OwnedRowSetup.packet_run pub mac r m l D.axis D.pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right)
    (OwnedRowSetup.packet_unsigned n b h K s)).mono le_rfl
  rintro t mt ⟨ready,dim,bits,choices,keep,memory⟩
  refine ⟨stride ▸ base ▸ ready,(keep 3 (by decide)).trans group,dim,bits,choices,keep,?_⟩
  exact funext fun j => Fin.ext (congrFun memory j)

/-- A strict-side packet scatter entered directly from the outer symbol pair.
Only actual selected packets supply private choices or update the bank. -/
theorem packetStage_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (sel : r 36 = word w D.selector) (cross : r 37 = word w D.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s)
    (prepared : D.PreparedRow src m) :
    TraceRun pub mac (packetStage n b h K s) r m (rowChoices packetTrialValid D.choices)
      (packetStageCost n l.d l.blocks b h K s) (fun t mt =>
        let z := D.before m (packetTrials n l.d l.blocks)
        Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem) := by
  let z := D.before m (packetTrials n l.d l.blocks)
  let post (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w z.sel ∧ t 37 = word w z.cross ∧ mt = z.mem
  have first := preparePacketStage l D pub mac r m entry group loaded fit base stride
  have run := first.seq (Q := post) (fun u mu hi => by
    obtain ⟨ready,owner,dim,bits,card,keep,hm⟩ := hi
    subst mu
    have en : D.Entry u m := ⟨ready,owner,(keep 4 (by decide)).trans entry.axis,dim,bits,card,
      (Fin.ext (keep 36 (by decide))).trans sel,(Fin.ext (keep 37 (by decide))).trans cross⟩
    have low : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
    have bank : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ 2^w := by rw [base,stride]; exact fit.bank
    apply (D.scatterRow_run pub mac src u m en prepared (stride ▸ fit.positive) low bank fit.keys).mono le_rfl
    intro t mt result
    exact ⟨keeps_setup_loop keep result.low,result.selector,result.crossing,result.memory⟩)
  simpa only [packetStage,packetStageCost,post,z,List.nil_append] using run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexStage
section
/-! # Writing the owned vertices from the actual packet-bank selector words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Cube.Physical.Owned Cube.Tally VPVNP.BurstRAM Owned OwnedVertex

/-- Initialize the mixed-radix iterator and emit the vertices on this side of the row. -/
def vertexStage (n b h K s : ℕ) : Code := .seq (OwnedRowSetup.packet n b h K s) (vertexRow n)

/-- Tick allowance for preparation, packet selection, and the actual three-word vertex records. -/
def vertexStageCost (n d blocks b h K s : ℕ) : ℕ :=
  (OwnedRowSetup.packet n b h K s).slots + ((∑ t : Fin (packetTrials n d blocks),
    (6*n+22 + if packetTrialValid t then 2+emitPacketCost n (selectorWidth n K h) else 1))+1)

/-- The vertex row has an unsigned trace and keeps both routed stream cursors. -/
theorem vertexRow_frame (n : ℕ) : (vertexRow n).unsigned = true ∧ (vertexRow n).keeps 36 = true ∧
    (vertexRow n).keeps 37 = true := by
  obtain ⟨u,c36,c37⟩ := packetCandidate_frame n
  change ((packetCandidate n).unsigned && true) = true ∧
    ((packetCandidate n).keeps 36 && true) = true ∧ ((packetCandidate n).keeps 37 && true) = true
  simpa only [Bool.and_true] using And.intro u (And.intro c36 c37)

/-- The complete vertex stage is deterministic. In particular the selector already in
addressed memory determines every directory word on any returning path. -/
theorem vertexStage_deterministic (n b h K s : ℕ) : (vertexStage n b h K s).deterministic = true := by
  change ((OwnedRowSetup.packet n b h K s).deterministic && ((packetCandidate n).deterministic && true)) = true
  simp [OwnedRowSetup.packet_deterministic,packetCandidate_deterministic]

/-- Installed selector bits produce the exact dense vertex directory. The row advances only
its output cursor among the outer control registers. Both routed stream cursors survive. -/
theorem vertexStage_run {w n b h K s : ℕ} (l : OwnedRowSetup.Layout)
    (D : PacketRowData n l.d l.blocks b h K s) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (out : ℕ) (entry : Entry D.axis D.pair.val.1 D.pair.val.2 r)
    (group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : PacketRoom l w n b h K s (pub 0).val)
    (base : D.base = l.bank) (stride : D.stride = bankWidth n b h K s) (output : readings r 7 = out)
    (bankRoom : D.base+(l.d*l.d)^(n+1)*2*l.blocks*D.stride ≤ out)
    (directoryRoom : out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) < 2^w)
    (stored : ∀ p : Packet n l.d l.blocks, p.1.1 D.axis = D.pair →
      SelectorRead.Stored (readings m) (bankAt D.base D.stride p) (D.select p)) :
    TraceRun pub mac (vertexStage n b h K s) r m [] (vertexStageCost n l.d l.blocks b h K s) (fun t mt =>
      (∀ j, Control j → j ≠ 7 → t j = r j) ∧ t 36 = r 36 ∧ t 37 = r 37 ∧
      readings t 7 = out+(2*l.blocks*(l.d.choose 2)^n)*(3*2^n) ∧
      readings mt = (rowImage (blocks := l.blocks) D.axis D.pair D.high D.base D.stride
        (selectorWidth n K h) out (readings m) (packetTrials n l.d l.blocks)).2) := by
  have width : selectorWidth n K h ≤ w := Nat.clog_le_of_le_pow ((le_max_left ..).trans fit.keys.le)
  have within : selectorWidth n K h ≤ D.stride := by rw [stride]; unfold bankWidth supplyBase; omega
  have small : 3 < 2^w := by have h := fit.layout.primary; omega
  have valid (p : Packet n l.d l.blocks) (hp : p.1.1 D.axis = D.pair) :
      SelectorRead.Valid (readings m) (bankAt D.base D.stride p) (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
    have word := stored p hp
    refine ⟨fun j hj => ?_,word.rank ▸ (selectorOrder n K h (D.select p)).isLt⟩
    rw [word ⟨j,hj⟩]
    exact Nat.lt_succ_of_le (Bool.toNat_le _)
  change TraceRun pub mac (.seq _ _) r m ([] ++ []) (_ + _) _
  apply (preparePacketStage l D pub mac r m entry group loaded fit base stride).seq
  rintro u mu ⟨ready,owner,dim,bits,choices,keep,hm⟩
  subst mu
  have tested := vertexRow_run pub mac D.axis D.pair D.high D.base D.stride out (selectorWidth n K h)
    (Fintype.card (Selector n K h)) u m ready owner ((keep _ (by decide)).trans entry.axis) dim
    ((keep _ (by decide)).trans output) bits choices (stride ▸ fit.positive) width within bankRoom
    directoryRoom fit.trials ((le_max_right ..).trans fit.keys.le) small
  obtain ⟨unsigned,c36,c37⟩ := vertexRow_frame n
  obtain ⟨es,t,mt,run,ok,cost,image,cursor,_,low⟩ := traceRun_unsigned (tested.complete valid) unsigned
  refine ⟨es,t,mt,run,ok,cost,?_,(run.keepsReg c36).trans (Fin.ext (keep _ (by decide))),
    (run.keepsReg c37).trans (Fin.ext (keep _ (by decide))),cursor,image⟩
  intro j hj h7
  have bounds := (by decide : ∀ j : Reg, Control j → j.val < 24 ∧ j ≠ 18 ∧ OwnedRowSetup.Held j) j hj
  exact Fin.ext ((low j bounds.1 h7 bounds.2.1).trans (keep j bounds.2.2))

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamCheckedRowClock
section
/-! # Fixed-format bound on the native checked row clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA Physical

variable {n d : ℕ}

/-- The strict scatter and vertex passes each prepare the packet frame. Both
singleton orientations load their frame and perform the two three-tick swaps. -/
def strictSetupSlots (n b h K s : ℕ) :=
  2*(OwnedRowSetup.packet n b h K s).slots + 2*OwnedRowSetup.single.slots + 6

/-- Fixed allowance for scatter, directory and local tally setup plus the two final
guards of the clear and comparison loops and the strict tally's final register swap. -/
def roleFixed (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  strictSetupSlots n b h K s + tallySetup.slots + tallyFinish.slots + 5

/-- Four ticks to clear a coordinate, then the actual comparison body and its guard. -/
def coordinateTicks := 4+(CubeLengths.rowBody.slots+1)

/-- Each scanned coordinate costs thirteen ticks across initialization and comparison. -/
theorem coordinateTicks_eq : coordinateTicks = 13 := by decide

/-- The per-role native clock with its separate strict/diagonal setups, all three
candidate loops, zeroing of the local tallies and the final comparison. -/
def checkedRoleTicks (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :=
  (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) +
    tallySetup.slots + (4*(n+1)+1) + tallyFinish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1) +
    (if u = v then 0 else 3) + scatterRoleTicks blocks b h K s i u v + tallyTicks blocks b h K i u v +
    vertexTicks n d blocks K h u v

/-- The strict preparation cost bounds both roles, including the single diagonal orientation. -/
theorem checkedRoleTicks_le (blocks b h K s : ℕ) (tallySetup tallyFinish : Code) (i : Fin (n+1)) (u v : Fin d) :
    checkedRoleTicks blocks b h K s tallySetup tallyFinish i u v ≤
      nativeRoleTicks blocks b h K s (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks i u v := by
  have fixed : (if u = v then OwnedRowSetup.single.slots else strictSetupSlots n b h K s) ≤
      strictSetupSlots n b h K s := by
    split_ifs <;> simp only [strictSetupSlots] <;> omega
  have swap : (if u = v then 0 else 3) ≤ 3 := by split_ifs <;> decide
  simp only [checkedRoleTicks,nativeRoleTicks,roleFixed,coordinateTicks,Nat.mul_add,Nat.mul_comm 4 (n+1)]
  omega

/-- Coefficient in the team clock. Every quantity in it is fixed once the packet
format and tally setup instructions are fixed, independently of the label count and padding. -/
def formatCoefficient (n b h K s : ℕ) (tallySetup tallyFinish : Code) :=
  TeamRowPrepare.setup.slots+1 + TeamRowPrepare.prepare.slots+5 +
    nativeProbe n K h (roleFixed n b h K s tallySetup tallyFinish) coordinateTicks +
    1000000*nativeBit n b h K s

private theorem absorb_clock (setup Q V Z X : ℕ) (positive : 0 < Z) :
    setup+(Q*Z+V*(1000000*X/256))+1 ≤ (setup+1+Q+1000000*V)*(Z+X) := by
  have init := Nat.le_mul_of_pos_right (setup+1) positive
  have raw := Nat.mul_le_mul_left V (Nat.div_le_self (1000000*X) 256)
  have rearrange : (setup+1+Q+1000000*V)*(Z+X) = (setup+1)*Z + Q*Z + V*(1000000*X) +
      ((setup+1)*X+Q*X+(1000000*V)*Z) := by ring
  rw [rearrange]
  omega

/-- For a passing physical schedule, the team clock is at most a format-dependent
multiple of `Z⁴+X₀`. The owner queries, row cost and both capacity comparisons are
those used by the native programs. -/
theorem checkedTeamTicks_le {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (tallySetup tallyFinish : Code)
    (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (checkedRoleTicks blocks b h K s tallySetup tallyFinish D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      formatCoefficient n b h K s tallySetup tallyFinish*((l.groups^(n+1))^4+X) := by
  let F := roleFixed n b h K s tallySetup tallyFinish
  let U := TeamRowPrepare.setup.slots+1
  let Q := TeamRowPrepare.prepare.slots+5+nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^4
  have cap := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).1 (pass.1 team.val team.isLt)
  have run := nativeTeamTicks_le result image team dispatch hd ht X s F coordinateTicks _ positive
    (fun u v => (roleAt_pair _ u v).le.trans (checkedRoleTicks_le blocks b h K s tallySetup tallyFinish D.1 u v)) cap
  apply run.trans
  have cEq : formatCoefficient n b h K s tallySetup tallyFinish = U+Q+1000000*V := by
    dsimp only [formatCoefficient,F,U,Q,V]
    omega
  rw [cEq]
  exact absorb_clock TeamRowPrepare.setup.slots Q V Z X (pow_pos (pow_pos groups _) _)

/-- The role cost of the actual local checker, including its strict-only register swap. -/
def physicalRoleTicks (blocks b h K s : ℕ) (i : Fin (n+1)) (u v : Fin d) :=
  checkedRoleTicks blocks b h K s (LocalRow.setup n b h K s) LocalRow.finish i u v

/-- The actual packet and tally instruction tables determine a single constant. -/
def physicalCoefficient (n b h K s : ℕ) :=
  formatCoefficient n b h K s (LocalRow.setup n b h K s) LocalRow.finish

/-- Counting only the two unfixed label tails gives the stronger native bound
`formatCoefficient*(Z²+X₀)` for the physically assembled scatter, check and directory loops. -/
theorem checkedTeamTicks_le_sq {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
    {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
    (result : GroupWeights.ScheduleResult l teams orig mem)
    (image : GroupWeights.PhysicalImage l orig blocks b K h D label recv w)
    (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout) (hd : dispatch.d = l.groups)
    (ht : dispatch.teamID = team.val) (X s : ℕ) (positive : 0 < h*b) (groups : 0 < l.groups)
    (pass : (TeamBudget.Layout.mk (teams.r+1) X teams.totals).Passes mem) :
    TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
      (roleAt (physicalRoleTicks blocks b h K s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
      physicalCoefficient n b h K s*((l.groups^(n+1))^2+X) := by
  let U := TeamRowPrepare.setup.slots
  let overhead := TeamRowPrepare.prepare.slots+5
  let F := roleFixed n b h K s (LocalRow.setup n b h K s) LocalRow.finish
  let Q := nativeProbe n K h F coordinateTicks
  let V := nativeBit n b h K s
  let Z := (l.groups^(n+1))^2
  let role : Fin l.groups → Fin l.groups → ℕ := physicalRoleTicks blocks b h K s D.1
  let owner (u : Fin l.groups) := mem (teams.owners+u.val)
  have rows (u v : Fin l.groups) : role u v ≤ Q*(l.groups^n)^2+V*rowRaw blocks (h*b) D.1 u v :=
    (checkedRoleTicks_le blocks b h K s _ _ D.1 u v).trans (nativeRoleTicks_le_trials _ _ _ _ _ _ _ _ u v positive)
  have clock := teamClock_le_sq blocks (h*b) D.1 owner team.val overhead Q V role rows
  have raw : ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 :=
    (ownedRaw_le_stored result image team).trans (pass.1 team.val team.isLt)
  have clock' := clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_left V raw) _)
  have coeff : physicalCoefficient n b h K s = U+1+(overhead+Q)+1000000*V := by
    dsimp only [physicalCoefficient,formatCoefficient,U,overhead,Q,F,V]
    omega
  rw [TeamRows.ticks,hd,ht,linear_teamClock l.groups (fun u => mem (teams.owners+u)) (roleAt role) team.val overhead]
  simp only [roleAt_pair]
  rw [coeff]
  exact (Nat.add_le_add_right (Nat.add_le_add_left clock' U) 1).trans
    (absorb_clock U (overhead+Q) V Z X (pow_pos (pow_pos groups _) _))

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowClockEventually
section
/-! # Eventual exterior-width clock of the actual owned-row traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical GroupWeights TeamScales Filter

/-- At the rounded group scales, even one processor's exterior width covers
all ordered endpoint-label candidates once the processor length is large. -/
theorem eventually_labelSquare_le_exterior {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 8*α*a < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ((alphabet α k)^a)^2 ≤ exterior ξ r k := by
  have pos : 0 < 1-ξ := lt_of_le_of_lt (by positivity) gap
  filter_upwards [eventually_labelCount_power hα a 2, eventually_rpow_gap gap 2,
    eventually_exterior_volume_lower pos] with k labels room exteriorRoom
  have eq : 4*α*a*(2 : ℕ) = 8*α*a := by push_cast; ring
  rw [eq] at labels
  intro r hr
  have h := exteriorRoom r 1 hr le_rfl
  rw [Nat.mul_one] at h
  have le : (labelCount α a k : ℝ)^2 ≤ exterior ξ r k := by linarith only [labels,room,h]
  simp only [labelCount,Nat.cast_pow] at le
  exact_mod_cast le

universe u v

/-- For a fixed packet identity, every sufficiently large processor length
gives a clock at most a fixed multiple of `X₀` on every physical team. The
capacity guard follows from the balanced labels and the actual passing lengths. -/
theorem eventually_physicalTeamTicks {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (gap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r : ℕ) (l : GroupWeights.Layout) (teams : TeamNative.Layout) (blocks : ℕ)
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
      ∀ (team : Fin (teams.r+1)) (dispatch : TeamRowPrepare.Layout),
      dispatch.d = l.groups → dispatch.teamID = team.val →
      TeamRows.ticks dispatch (fun u => mem (teams.owners+u))
        (roleAt (physicalRoleTicks blocks p.b p.h p.K p.s D.1 : Fin l.groups → Fin l.groups → ℕ)) ≤
        2*physicalCoefficient n p.b p.h p.K p.s*exterior ξ r k := by
  have gap' : 8*α*((n+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using gap
  filter_upwards [p.eventually_budget_passes hη fixed hα hξ gap,
    eventually_labelSquare_le_exterior hα (n+1) gap', eventually_ge_atTop 1] with k budget labels hk
  intro r l teams blocks orig mem A _ D select label recv w hr hR groups blockCount result image pass balanced data
    team dispatch hd ht
  have ok := budget r l teams blocks orig mem A D select label recv w hr hR groups blockCount result image pass balanced data
  have pos : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk : (0:ℝ) < k) _)
  have volume : (l.groups^(n+1))^2 ≤ exterior ξ r k := groups ▸ labels r hr
  apply (checkedTeamTicks_le_sq result image team dispatch hd ht (exterior ξ r k) p.s p.blockPositive pos ok).trans
  calc
    _ ≤ physicalCoefficient n p.b p.h p.K p.s*(exterior ξ r k+exterior ξ r k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right volume _)
    _ = _ := by ring

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamRowClockStages
section
/-! # Identification of the accepted row clock with the assembled native stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA RoutingISA.OwnedStages Physical

variable {n d blocks b h K s : ℕ}

/-- Charged ticks of the concrete local strict-row check, including the swap
which restores the sorted endpoint registers. -/
def strictCheckTicks (i : Fin (n+1)) (sym : Symbols d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) + DeclaredRow.strictCost i sym blocks b K h +
    3 + LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

/-- The diagonal check has one ordered scalar pass and leaves the symbol pair in place. -/
def diagonalCheckTicks (i : Fin (n+1)) (u : Fin d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) +
    (4+SingleTally.rowCost i u u (blocks*(h*b))) +
    LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

private theorem singleStage_ticks (D : Scatter.SingleRowData n d (blocks*(h*b))) :
    singleStageCost D = OwnedRowSetup.single.slots + singleTicks blocks (h*b) D.axis D.left D.right := rfl

/-- Both local sides of a strict pair have the cost of the actual packet stage,
the two initialized singleton stages with their swaps, the vertex stage, and the
local strict declaration check. -/
theorem strict_stage_cost (i : Fin (n+1)) (sym : Symbols d)
    (first second : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : first.axis = i ∧ second.axis = i) (left : first.left = sym.val.1 ∧ second.left = sym.val.2)
    (right : first.right = sym.val.2 ∧ second.right = sym.val.1) :
    let ticks := (packetStageCost n d blocks b h K s +
      (singleStageCost first + (3+(singleStageCost second+3))) + vertexStageCost n d blocks b h K s) +
      strictCheckTicks i sym blocks b h K s
    physicalRoleTicks blocks b h K s i sym.val.1 sym.val.2 = ticks ∧
      physicalRoleTicks blocks b h K s i sym.val.2 sym.val.1 = ticks := by
  dsimp only
  have pk : packetStageCost n d blocks b h K s =
      (OwnedRowSetup.packet n b h K s).slots + packetTicks n d blocks b h K s := rfl
  have vertex : vertexStageCost n d blocks b h K s = (OwnedRowSetup.packet n b h K s).slots +
      packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)) := rfl
  rw [pk,vertex,singleStage_ticks first,singleStage_ticks second,axis.1,axis.2,left.1,left.2,right.1,right.2]
  obtain ⟨t1,t2⟩ := tallyTicks_strict blocks b h K i sym
  simp only [physicalRoleTicks,checkedRoleTicks,strictSetupSlots,scatterRoleTicks,vertexTicks,
    strictCheckTicks,sym.property.ne,sym.property.ne',ite_false,t1,t2]
  constructor <;> omega

/-- A repeated-symbol pair has one initialized singleton stage and one local
diagonal declaration check, independent of the unvisited packet directory. -/
theorem diagonal_stage_cost (i : Fin (n+1)) (u : Fin d) (row : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : row.axis = i) (left : row.left = u) (right : row.right = u) :
    physicalRoleTicks blocks b h K s i u u = singleStageCost row + diagonalCheckTicks i u blocks b h K s := by
  rw [singleStage_ticks,axis,left,right]
  simp only [physicalRoleTicks,checkedRoleTicks,scatterRoleTicks,tallyTicks,vertexTicks,diagonalCheckTicks,ite_true]
  omega

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterTrialPrefix
section
/-! # Resident slices before and at a physical row trial -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open VPVNP.BurstRAM

/-- The data emitted by the first `k` trials, including the empty contributions
of rejected candidates. -/
def trialPrefix {α : Type*} {N : ℕ} (emit : Fin N → List α) (k : ℕ) : List α :=
  ((List.finRange N).take k).flatMap emit

/-- Including one more finite trial appends its whole local contribution. -/
theorem trialPrefix_step {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    trialPrefix emit (t.val+1) = trialPrefix emit t.val ++ emit t := by
  simp only [trialPrefix,List.take_succ_eq_append_getElem (i := t.val) (l := List.finRange N) (by simp),
    List.getElem_finRange,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- At the final counter the prefix contains the complete ordered stream. -/
theorem trialPrefix_full {α : Type*} {N : ℕ} (emit : Fin N → List α) :
    trialPrefix emit N = (List.finRange N).flatMap emit := by
  rw [trialPrefix,List.take_of_length_le (by simp)]

/-- The exact split at the native trial, with rejected trials contributing an empty list. -/
theorem trialPrefix_split {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    (List.finRange N).flatMap emit = trialPrefix emit t.val ++ emit t ++ ((List.finRange N).drop (t.val+1)).flatMap emit := by
  rw [← trialPrefix_step,trialPrefix,← List.flatMap_append,List.take_append_drop]

/-- Bits at their concrete shared-memory addresses, with all reads inside the
protected source region and representable in the actual word width. -/
structure Resident {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) (xs : List Bool) : Prop where
  bits : BitsAt m base xs
  addresses : ∀ j < xs.length, base+j ∈ src ∧ base+j < 2^w

/-- The empty interval needs no memory reads. -/
theorem Resident.nil {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) : Resident src m base [] :=
  ⟨fun j => Fin.elim0 j,fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- A constituent interval retains both its actual bits and the address bounds. -/
theorem Resident.slice {w : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : Resident src m base (pre++own++post)) : Resident src m (base+pre.length) own := by
  refine ⟨BitsAt.slice pre own post h.bits,?_⟩
  intro j hj
  simpa only [Nat.add_assoc] using h.addresses (pre.length+j) (by simp; omega)

/-- Protected source words remain resident in every memory agreeing there. -/
theorem Resident.congr {w : ℕ} {src : Set ℕ} {m mt : Memory w} {base : ℕ} {xs : List Bool}
    (h : Resident src m base xs) (same : ∀ j ∈ src, mt j = m j) : Resident src mt base xs :=
  ⟨fun j => (same _ (h.addresses j.val j.isLt).1).trans (h.bits j),h.addresses⟩

/-- The trial at `t` is resident precisely at the base plus the length of all preceding emitted bits. -/
theorem Resident.atTrial {w N : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ}
    (emit : Fin N → List Bool) (t : Fin N) (h : Resident src m base ((List.finRange N).flatMap emit)) :
    Resident src m (base+(trialPrefix emit t.val).length) (emit t) :=
  Resident.slice _ _ _ ((trialPrefix_split emit t) ▸ h)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPacketPrepared
section
/-! # Feeding every native packet trial from the common row streams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Actual bits emitted by this candidate, or the empty list when it is rejected. -/
def trialWords (f : Packet n d blocks → List Bool) (t : Fin (packetTrials n d blocks)) : List Bool :=
  (packetTrial D.axis D.pair t).toList.flatMap f

/-- Concatenating all trial words preserves the order of the accepted packet visits. -/
theorem all_words (f : Packet n d blocks → List Bool) :
    (List.finRange (packetTrials n d blocks)).flatMap (D.trialWords f) =
      (packetVisits blocks D.axis D.pair).flatMap f := by
  simp only [packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  rfl

/-- The actual native cursors after any prefix equal their starting addresses
plus the lengths of the selector and crossing streams emitted by precisely those trials. -/
theorem before_cursors (m : Memory w) (k : ℕ) (hk : k ≤ packetTrials n d blocks) :
    (D.before m k).sel = D.selector+(trialPrefix (D.trialWords (selectorStream ∘ D.select)) k).length ∧
    (D.before m k).cross = D.crossing+(trialPrefix (D.trialWords (fun p => crossingStream b (D.select p) D.axis (D.supply p))) k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    obtain ⟨hsel,hcross⟩ := ih (by omega)
    by_cases ok : packetTrialValid t
    · rw [D.before_visit m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simp only [visit,trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.length_append,Function.comp_apply,selectorStream_length,
        crossingStream_length,tv,hsel,hcross,crossLength,Nat.add_assoc,true_and]
    · rw [D.before_skip m t ok,trialPrefix_step _ t,trialPrefix_step _ t]
      simpa only [trialWords,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil] using ⟨hsel,hcross⟩

/-- At row exit the crossing cursor is the actual entry address for the first
singleton orientation. The selector cursor has consumed the entire selector prefix. -/
theorem final_cursors (m : Memory w) :
    (D.before m (packetTrials n d blocks)).sel = D.selector+((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)).length ∧
    (D.before m (packetTrials n d blocks)).cross = D.crossing+((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))).length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursors m _ le_rfl

/-- Complete resident input lists and separated packet banks prepare every valid
trial, including trials after skipped candidates and after earlier packet writes. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w)
    (sels : Resident src m D.selector ((packetVisits blocks D.axis D.pair).flatMap (selectorStream ∘ D.select)))
    (cross : Resident src m D.crossing ((packetVisits blocks D.axis D.pair).flatMap
      (fun p => crossingStream b (D.select p) D.axis (D.supply p))))
    (dest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      RoutingISA.OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ RoutingISA.OwnedVertex.bankAt D.base D.stride p+j < 2^w) :
    D.PreparedRow src m := by
  rw [← D.all_words] at sels cross
  intro t ok
  let p := D.packet t ok
  let c := D.cursor p (D.before m t.val)
  let ps := selectorPositions (D.select p) ++ D.body p
  have psel : ps.filterMap Position.selectorBit = selectorStream (D.select p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).1,body,body_selector_nil,List.append_nil]
  have pcross : ps.filterMap Position.crossBit = crossingStream b (D.select p) D.axis (D.supply p) := by
    simp only [ps,List.filterMap_append,(selector_streams _).2,body,body_cross_stream,List.nil_append]
  have plen : ps.length = bankWidth n b h K s := by
    simp only [ps,List.length_append,selectorPositions,body,bodyPositions,List.length_ofFn,bodyWidth,
      bankWidth,supplyBase,Nat.add_assoc]
  obtain ⟨csel,ccross⟩ := D.before_cursors m t.val t.isLt.le
  have selAt : Resident src m c.selector (ps.filterMap Position.selectorBit) := by
    change Resident src m (D.before m t.val).sel _
    rw [psel,csel]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,Function.comp_apply] using Resident.atTrial _ t sels
  have crossAt : Resident src m c.crossing (ps.filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).cross _
    rw [pcross,ccross]
    simpa only [trialWords,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil] using Resident.atTrial _ t cross
  exact prepared_of_streams src ps c m selAt.bits crossAt.bits selAt.addresses crossAt.addresses
    (fun j hj => dest p (packetRowEquiv D.axis D.pair ⟨t,ok⟩).property j (plen ▸ hj))

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSinglePrepared
section
/-! # Feeding native singleton trials from their ordered row interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM

variable {w n d blocks width : ℕ} (D : SingleRowData n d (blocks*width))

/-- Total label-indexed input for the singleton row machine obtained from an
assignment on the genuine singleton slots. Only pairs with an equal coordinate
reach a singleton visit. -/
def extendSlots (single : SingleSlot n d blocks width → Bool) (uv : Label (n+1) d × Label (n+1) d)
    (j : Fin (blocks*width)) : Bool :=
  if h : ¬∀ i, uv.1 i ≠ uv.2 i then single (⟨uv,h⟩,j) else false

/-- Restricting the extended bits to a physical singleton recovers its exact input word. -/
theorem extendSlots_apply (single : SingleSlot n d blocks width → Bool) (z : SingleSlot n d blocks width) :
    extendSlots single z.1.val z.2 = single z := by
  simp only [extendSlots,dite_eq_left z.1.property]

/-- The prescribed bit of one genuine singleton slot. -/
def slotBit (z : SingleSlot n d blocks width) : Bool := D.value z.1.val z.2

/-- The crossing words consumed by this trial. Diagonal bits are private. -/
def trialWords (t : Fin (singlePairTrials n d)) : List Bool :=
  if D.selected t ∧ D.left ≠ D.right then D.bits t else []

/-- The ordered singleton words actually copied by this row, empty on the diagonal. -/
def crossingWords := if D.left = D.right then [] else (singleVisits blocks width D.axis D.left D.right).map D.slotBit

/-- Filtering one trial's slot offsets emits precisely the selected singleton bits. -/
theorem candidate_bits (t : Fin (singlePairTrials n d)) :
    (((List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t)).map D.slotBit) =
      if D.selected t then D.bits t else [] := by
  by_cases ok : D.selected t
  · rw [ite_eq_left ok]
    let f := fun j : Fin (blocks*width) => (singleOrderedEquiv blocks width D.axis D.left D.right (⟨t,ok⟩,j)).val
    have eq := (List.filterMap_eq_map_iff_forall_eq_some (f := singleTrial D.axis D.left D.right t)
      (g := f) (l := List.finRange (blocks*width))).mpr (fun j _ => by simp only [singleTrial,dite_eq_left ok]; rfl)
    rw [eq,List.map_map,bits,List.ofFn_eq_map]
    rfl
  · have skipped : (List.finRange (blocks*width)).filterMap (singleTrial D.axis D.left D.right t) = ([] : List (SingleSlot n d blocks width)) :=
      List.filterMap_eq_nil_iff.mpr (fun _ _ => by simp only [singleTrial,dite_eq_right ok])
    rw [ite_eq_right ok,skipped,List.map_nil]

private theorem all_words : (List.finRange (singlePairTrials n d)).flatMap D.trialWords = D.crossingWords := by
  by_cases eq : D.left = D.right
  · simp [crossingWords,eq,trialWords]
  · rw [crossingWords,ite_eq_right eq,singleVisits,List.map_flatMap]
    apply List.flatMap_congr
    intro t _
    rw [D.candidate_bits]
    by_cases yes : D.selected t
    · rw [trialWords,ite_eq_left ⟨yes,eq⟩,ite_eq_left yes]
    · rw [trialWords,ite_eq_right (fun h => yes h.1),ite_eq_right yes]

/-- The native cursor counts exactly the preceding accepted off-diagonal bit intervals. -/
theorem before_cursor (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d) :
    (D.before m k).1 = D.crossing+(trialPrefix D.trialWords k).length := by
  induction k with
  | zero => simp [before,trialPrefix]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    have tv : t.val = k := rfl
    have prev := ih (by omega)
    rw [trialPrefix_step _ t]
    by_cases ok : D.selected t
    · rw [D.before_visit m t ok]
      by_cases eq : D.left=D.right
      · have skip : ¬ (D.selected t ∧ D.left ≠ D.right) := fun h => h.2 eq
        simp only [crossWords,ite_eq_left eq,trialWords,ite_eq_right skip,List.append_nil,Nat.add_zero,tv,prev]
      · have go : D.selected t ∧ D.left ≠ D.right := ⟨ok,eq⟩
        simp only [crossWords,ite_eq_right eq,trialWords,ite_eq_left go,List.length_append,bits,List.length_ofFn,tv,prev,Nat.add_assoc]
    · rw [D.before_skip m t ok]
      simpa only [trialWords,ok,false_and,ite_false,List.append_nil] using prev

/-- At the row boundary the cursor has consumed the complete ordered singleton list. -/
theorem final_cursor (m : Memory w) : (D.before m (singlePairTrials n d)).1 = D.crossing+D.crossingWords.length := by
  simpa only [trialPrefix_full,all_words] using D.before_cursor m _ le_rfl

private theorem single_streams (same : Bool) (bs : List Bool) :
    (singlePositions same bs).filterMap Position.selectorBit = [] ∧
      (singlePositions same bs).filterMap Position.crossBit = if same then [] else bs := by
  cases same <;> induction bs with
    | nil => simp [singlePositions]
    | cons x xs ih => simp_all [singlePositions,List.filterMap_cons,Position.selectorBit,Position.crossBit]

/-- An ordered shared interval and separated singleton banks prepare all native
trials. The diagonal needs only destination separation because its bits are private. -/
theorem preparedRow_of_streams (src : Set ℕ) (m : Memory w) (stream : Resident src m D.crossing D.crossingWords)
    (dest : ∀ (t : Fin (singlePairTrials n d)), D.selected t → ∀ j < blocks*width,
      D.address t+j ∉ src ∧ D.address t+j < 2^w) : D.PreparedRow src m := by
  rw [← D.all_words] at stream
  intro t ok
  let c : Cursor := ⟨D.selector,(D.before m t.val).1,D.address t⟩
  have ss := single_streams (decide (D.left=D.right)) (D.bits t)
  have sel : Resident src m c.selector ((D.positions t).filterMap Position.selectorBit) :=
    ss.1 ▸ Resident.nil src m c.selector
  have eq : (D.positions t).filterMap Position.crossBit = D.trialWords t := by
    rw [positions,ss.2]
    by_cases he : D.left=D.right <;> simp [trialWords,he,ok]
  have cr : Resident src m c.crossing ((D.positions t).filterMap Position.crossBit) := by
    change Resident src m (D.before m t.val).1 _
    rw [eq,D.before_cursor m t.val t.isLt.le]
    exact Resident.atTrial D.trialWords t stream
  exact prepared_of_streams src (D.positions t) c m sel.bits cr.bits sel.addresses cr.addresses
    (fun j hj => dest t ok j (by simpa only [positions,singlePositions,List.length_map,bits,List.length_ofFn] using hj))

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawCopy
section
/-! # Copying and validating arbitrary received selector digits

The native selector-copy program needs the delivered binary words and the
two disjoint address ranges. Whether they encode an available selector is
decided only by the subsequent reader's actual rank guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Raw copied selector digits, before any selector tuple has been decoded. -/
def rawImage (bs : List Bool) (base : ℕ) (m : Memory w) := image (bs.map Position.selector) base m

private theorem selectorFields (bs : List Bool) :
    (bs.map Position.selector).filterMap Position.selectorBit = bs ∧
    (bs.map Position.selector).filterMap Position.crossBit = [] := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit bs ih => simp only [List.map_cons,List.filterMap_cons,Position.selectorBit,Position.crossBit,ih.1,ih.2,and_self]

/-- Copy any delivered selector word to its reserved prefix. The following
reader may still reject it as an out-of-range selector. -/
theorem rawCopy_run (src : Set ℕ) (c : Cursor) (bs : List Bool) (len : bs.length = selectorWidth n K h)
    (r : Bank w) (m : Memory w) (sel : r 36 = word w c.selector) (cross : r 37 = word w c.crossing)
    (base : r 24 = word w c.dest) (input : Resident src m c.selector bs)
    (dest : ∀ j < bs.length, c.dest+j ∉ src ∧ c.dest+j < 2^w) :
    ∃ t es, Runs pub mac (copySelectors n K h) r m es t (rawImage bs c.dest m) ∧
      (Cursor.mk (c.selector+bs.length) c.crossing (c.dest+bs.length)).loaded t ∧
      ∀ j : Reg, j ∉ ([36,37,38,59,60] : List Reg) → t j = r j := by
  let ps := bs.map Position.selector
  obtain ⟨ls,cs⟩ := selectorFields bs
  have ready : Prepared src ps c m := prepared_of_streams src ps c m (ls ▸ input.bits)
    (cs ▸ (Resident.nil src m c.crossing).bits) (ls ▸ input.addresses)
    (cs ▸ (Resident.nil src m c.crossing).addresses) (fun j hj => dest j (by simpa only [ps,List.length_map] using hj))
  let pre := effect false r m startPacket
  have head := effect_runs pub mac false r m startPacket (by decide)
  have hc : c.loaded pre.bank := by
    simp (config := {decide := true}) [pre,startPacket,Code.block,effect,Cursor.loaded,Function.update,sel,cross,base]
    rfl
  let ds := ps.map Position.digit
  let tail := result ds pre.bank m
  have loop := program_run pub mac ds pre.bank m
  have modes : ds.map Digit.mode = List.replicate (selectorWidth n K h) .selector := by
    simp [ds,ps,List.map_map,Function.comp_def,Position.digit,Digit.mode,len,List.map_const']
  rw [modes] at loop
  obtain ⟨loaded,mem,keep⟩ := result_image src ps c pre.bank m hc ready
  have cur : advance ps c = ⟨c.selector+bs.length,c.crossing,c.dest+bs.length⟩ := by
    rw [advance_counts,ls,cs,List.length_nil,Nat.add_zero,List.length_map]
  have hmem : tail.mem = rawImage bs c.dest m := mem
  have execution : Runs pub mac (copySelectors n K h) r m (pre.trace++tail.trace) tail.bank tail.mem := head.seq loop
  exact ⟨tail.bank,pre.trace++tail.trace,hmem ▸ execution,cur ▸ loaded,fun j hj => by
    simp at hj
    exact (keep j (by simp [hj])).trans (by simp [pre,startPacket,Code.block,effect,Function.update,hj])⟩

/-- Every word at the copy destination equals the corresponding original raw bit. -/
theorem rawImage_bits (bs : List Bool) (base : ℕ) (m : Memory w) : BitsAt (rawImage bs base m) base bs := by
  intro j
  apply image_at (bs.map Position.selector) base m ⟨j.val,by simp⟩
  simp [Position.value]

/-- Successful decoding of a copied raw word recovers an actual physical selector whose
canonical source spelling is exactly the original list. -/
theorem rawImage_selector {bs : List Bool} {m : Memory w} {base : ℕ} (len : bs.length = selectorWidth n K h)
    (one : 1 < 2^w) (valid : SelectorRead.Valid (readings (rawImage bs base m)) base (selectorWidth n K h)
      (Fintype.card (Selector n K h))) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings (rawImage bs base m)) base u := by
  obtain ⟨u,stored,_⟩ := (SelectorRead.valid_iff_existsUnique ..).mp valid
  refine ⟨u,List.ext_getElem (len.trans (selectorStream_length u).symm) ?_,stored⟩
  intro j hj hj'
  let k : Fin (selectorWidth n K h) := ⟨j,len ▸ hj⟩
  have raw := congrArg Fin.val (rawImage_bits bs base m ⟨j,hj⟩)
  change (rawImage bs base m (base+j)).val = (word w bs[j].toNat).val at raw
  rw [word_val _ _ (bs[j].toNat_le.trans_lt one)] at raw
  have eqn := raw.symm.trans (stored k)
  have bit : (selectorStream u)[j] = VPVNP.RAMSerialization.wordBits _
      ⟨(selectorOrder n K h u).val,(selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩ k := by
    simp [selectorStream,k]
  rw [bit]
  exact (by decide : ∀ a b : Bool, a.toNat = b.toNat → a = b) _ _ eqn

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPacket
section
/-! # A returning packet validates its raw selector independently of the crossing data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA RoutingISA.OwnedVertex Physical Physical.VertexIndex VPVNP.BurstRAM DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem body_noSelector (u : Selector n K h) (i : Fin (n+1)) (owner : Bool) :
    Mode.selector ∉ bodyModes b s u i owner := by
  intro member
  obtain ⟨pos,mem,eqn⟩ := List.mem_map.mp member
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
  change (ownedPosition u i owner (fun _ _ => false) (fun _ _ => false) ((bodyOrder n b h s).symm k)).digit.mode = .selector at eqn
  generalize hc : (bodyOrder n b h s).symm k = slot at eqn
  cases slot with
  | inl q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn
  | inr q => rcases q with ⟨e,j⟩; simp only [ownedPosition] at eqn; split_ifs at eqn <;> cases eqn

private theorem decodeOwner_valid (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (r : Bank w) (m : Memory w) (base : ℕ) (owner : OwnerInput (K := K) (h := h) p i high r)
    (addr : readings r 24 = base) (two : 2 < 2^w) (room : base+selectorWidth n K h ≤ 2^w)
    {es t mt} (run : Runs pub mac decodeOwner r m es t mt) :
    SelectorRead.Valid (readings m) base (selectorWidth n K h) (Fintype.card (Selector n K h)) := by
  obtain ⟨y,my,_,_,_,setup,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,_,_,_,_,read,_⟩ := Runs.seq_iff.mp rest
  have prim := effect_runs pub mac false r m selectorShape (by decide)
  obtain ⟨_,eqR,eqM⟩ := setup.unique_of_deterministic (by decide) prim
  subst y
  subst my
  have count : Fintype.card (Selector n K h) ≤ 2^w := owner.count.symm.le.trans (r 9).isLt.le
  have fit := Nat.clog_le_of_le_pow count
  let first := effect false r m selectorShape
  have p24 : readings first.bank 24 = base := addr
  have p41 : readings first.bank 41 = selectorWidth n K h := owner.bits
  have p42 : readings first.bank 42 = Fintype.card (Selector n K h) := owner.count
  exact ((SelectorRead.reader_run first.bank m base _ _ p24 p41 p42 two fit room).sound read).1

/-- Every return of the complete packet callback accepts the actual raw
selector chunk, advances exactly that selector cursor, and stores the recovered
selector rank. The body may copy arbitrary words from any crossing pointer. -/
theorem rawPacket_return (src : Set ℕ) (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool)
    (bs : List Bool) (len : bs.length = selectorWidth n K h) (sel base : ℕ)
    (r : Bank w) (m : Memory w) (owner : OwnerInput (K := K) (h := h) p i high r)
    (rsel : r 36 = word w sel) (addr : readings r 24 = base)
    (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+bankWidth n b h K s ≤ 2^w) (input : Resident src m sel bs)
    (off : ∀ j < bs.length, base+j ∉ src) {es t mt}
    (run : Runs pub mac (ownedPacket n b h K s) r m es t mt) :
    ∃ u : Selector n K h, bs = selectorStream u ∧ SelectorRead.Stored (readings mt) base u ∧
      t 36 = word w (sel+selectorWidth n K h) ∧ (∀ j : Reg, j.val < 36 → t j = r j) ∧
      ∀ x, x < base ∨ base+bankWidth n b h K s ≤ x → mt x = m x := by
  have span : selectorWidth n K h+bodyWidth n b h s = bankWidth n b h K s := by
    simp only [bodyWidth,bankWidth,supplyBase,Nat.add_assoc]
  have prefixRoom : base+selectorWidth n K h ≤ 2^w := by omega
  have one := (Nat.one_le_pow (n+1) 2 (by decide)).trans_lt ((le_max_right ..).trans_lt keys)
  have two : 2 < 2^w := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ n+1)).trans_lt
    ((le_max_right ..).trans_lt keys)
  let c : Cursor := ⟨sel,(r 37).val,base⟩
  obtain ⟨a,fs,copied,hcursor,low⟩ := rawCopy_run (pub := pub) (mac := mac) src c bs len r m rsel
    (Fin.ext (word_val _ _ (r 37).isLt).symm)
    (Fin.ext (addr.trans (word_val _ _ (addr ▸ (r 24).isLt)).symm))
    input (fun j hj => ⟨off j hj,by change base+j < _; omega⟩)
  let img := rawImage bs base m
  obtain ⟨y,my,_,_,_,head,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨v,mv,_,_,_,copy,decode⟩ := Runs.seq_iff.mp head
  have det : (copySelectors n K h).deterministic = true := (Bool.and_eq_true_iff.mp ownedPrefix_deterministic).1
  obtain ⟨_,eqR,eqM⟩ := copy.unique_of_deterministic det copied
  subst v
  subst mv
  have stable (j : Reg) (hj : j.val < 36) : a j = r j :=
    low j ((by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,59,60] : List Reg)) j hj)
  have en : OwnerInput (K := K) (h := h) p i high a := by
    obtain ⟨hu,ho,hg,hi,hn,hb,hk⟩ := owner
    constructor <;> apply Eq.trans (congrArg Fin.val (stable _ (by decide))) <;> assumption
  have a24 := (congrArg Fin.val (stable 24 (by decide))).trans addr
  have valid := decodeOwner_valid p i high a img base en a24 two prefixRoom decode
  obtain ⟨u,spelled,stored⟩ := rawImage_selector len one valid
  obtain ⟨z,gs,canonical,_,_,key,place,side,keep⟩ := decodeOwner_run (pub := pub) (mac := mac)
    p i high u a img base en a24 stored keys prefixRoom
  obtain ⟨_,eqR,eqM⟩ := decode.unique_of_deterministic (by decide) canonical
  subst y
  subst my
  have preserved (j : Reg) (hj : j.val < 39 ∨ j=59) :=
    keep j ((by decide : ∀ j : Reg, j.val < 39 ∨ j=59 → j ∉ decodeScratch) j hj)
  have d1 := (preserved 59 (by decide)).trans hcursor.2.2.2
  obtain ⟨ds,modes,_,endReg,endMem⟩ := (scatterPacket_iff u i (ownerBit i p.1.2 high) z img d1 key place side keys).mp tail
  let init := Function.update z (58 : Reg) 0
  have count : ds.length = bodyWidth n b h s := by
    simpa only [bodyModes,bodyPositions,List.length_map,List.length_ofFn] using congrArg List.length modes
  have frame := result_frame ds init img (base+bs.length) d1
    ((preserved 38 (by decide)).trans hcursor.2.2.1) (by omega)
  have none := modes ▸ body_noSelector (b := b) (s := s) u i (ownerBit i p.1.2 high)
  refine ⟨u,spelled,?_,?_,?_,?_⟩
  · intro j
    have hbefore : base+j.val < base+bs.length := by rw [len]; exact Nat.add_lt_add_left j.isLt _
    exact (congrArg Fin.val ((congrFun endMem _).trans (frame.2.2.1 _ (.inl hbefore)))).trans (stored j)
  · rw [endReg,frame.2.2.2 none]
    exact len ▸ (preserved 36 (by decide)).trans hcursor.1
  · intro j hj
    have held := (by decide : ∀ j : Reg, j.val < 36 → j ∉ ([36,37,38,60] : List Reg) ∧ j ≠ 58) j hj
    exact (congrFun endReg j).trans ((frame.2.1 j held.1).trans
      ((Function.update_of_ne held.2 ..).trans ((preserved j (.inl (by omega))).trans (stable j hj))))
  · intro x hx
    apply (congrFun endMem x).trans
    apply (frame.2.2.1 x (by omega)).trans
    apply image_outside
    rw [List.length_map]
    omega

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeysTrials
section
/-! # Private choices in the order of the native packet and singleton trials

Each accepted packet contributes the choices from its body slots. An accepted
singleton contributes its bits when the two symbols at the grouping coordinate
coincide. Rejected trials contribute the empty list to both native scans.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.Owned

/-- The packet row consumes the private digits of each visited body in trial order. -/
theorem PacketRowData.rowChoices_eq_visits {n d blocks b h K s : ℕ}
    (D : PacketRowData n d blocks b h K s) :
    rowChoices packetTrialValid D.choices = (packetVisits blocks D.axis D.pair).flatMap
      fun p => ((D.body p).map Position.digit).flatMap Digit.choices := by
  rw [← D.all_words, rowChoices, List.ofFn_eq_map, ← List.flatMap_def]
  apply List.flatMap_congr
  intro t _
  by_cases ok : packetTrialValid t <;>
    simp [PacketRowData.choices, PacketRowData.trialWords, packetTrial, ok, PacketRowData.packet]

/-- A diagonal row consumes every visited singleton bit in slot order. A strict
row reads its singleton bits from the shared stream and consumes no private choices. -/
theorem SingleRowData.rowChoices_eq_visits {n d blocks width : ℕ}
    (D : SingleRowData n d (blocks * width)) :
    rowChoices D.selected D.localBits = if D.left = D.right then
      (singleVisits blocks width D.axis D.left D.right).map D.slotBit else [] := by
  by_cases diag : D.left = D.right
  · rw [ite_eq_left diag, singleVisits, List.map_flatMap, rowChoices, List.ofFn_eq_map,
      ← List.flatMap_def]
    apply List.flatMap_congr
    intro t _
    rw [D.localBits_eq, ite_eq_left diag, D.candidate_bits]
  · simp [rowChoices, D.localBits_eq, diag]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSharedStreams
section
/-! # Canonical common words of each strict label-pair view

Both incident groups read the same selector stream. Its crossing suffix consists
of packet bits in the stable packet-counter order, then singleton bits in the two
orientations. These lists realize the exact widths of the declaration at its chosen cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase Tally

variable {n d blocks b h K s : ℕ}

/-- The selector prefix of one actual strict symbol-pair row. -/
def commonSelectors (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) : List Bool :=
  (packetVisits blocks i sym).flatMap (selectorStream ∘ select)

/-- The stable crossing suffix of one actual strict row. It visits both singleton orientations once. -/
def commonCrossings (b : ℕ) (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : List Bool :=
  (packetVisits blocks i sym).flatMap (fun p => crossingStream b (select p) i (z p)) ++
    (singleVisits blocks (h*b) i sym.val.1 sym.val.2).map single ++
    (singleVisits blocks (h*b) i sym.val.2 sym.val.1).map single

/-- The public row descriptor reserves exactly the emitted little-endian selector words. -/
theorem commonSelectors_length (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (commonSelectors select i sym).length = rowSelectorBits n d blocks K h i (Sym2.mk sym.val.1 sym.val.2) := by
  simp only [commonSelectors,List.length_flatMap,Function.comp_def,selectorStream_length]
  rw [packetVisits_sum,strict_rowSelectorBits]
  simp [card_packets_row,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

private theorem single_ones {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a t : Fin d) (neq : a ≠ t) :
    ((singleVisits blocks (h*b) i a t).map fun q => crossCount b s select (.inr q) i).sum =
      (singleVisits blocks (h*b) i a t).length := by
  have fixed : (singleVisits blocks (h*b) i a t).map (fun q => crossCount b s select (.inr q) i) =
      (singleVisits blocks (h*b) i a t).map (fun _ => (1 : ℕ)) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨ha,ht⟩ := (mem_singleVisits _ _ _ _ _ q).mp hq
    simp [crossCount,ha,ht,neq]
  rw [fixed]
  simp

/-- The shared bit list after the selector prefix has exactly the declared cut width. -/
theorem commonCrossings_length (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    (commonCrossings b i sym select z single).length =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  rw [← strictVisits_subtotal b s select i i sym,single_ones select i _ _ sym.property.ne,
    single_ones select i _ _ sym.property.ne']
  simp only [commonCrossings,List.length_append,List.length_map,List.length_flatMap,
    crossingStream_length,crossCount]

/-- If the binary declaration passes, its actual reserved selector-plus-crossing
length is exactly the number of words produced in canonical order. -/
theorem strictShared_length (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) (D : LengthDeclaration n d)
    (valid : passesLengths b s select D) :
    (commonSelectors select D.1 sym ++ commonCrossings b D.1 sym select z single).length =
      rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)+D.2 (Sym2.mk sym.val.1 sym.val.2) D.1 := by
  rw [List.length_append,commonSelectors_length,commonCrossings_length,valid.1]

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCommonPrepared
section
/-! # Three physical scatter passes on the actual delivered strict-row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA Physical Physical.Owned VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- The ordered singleton pass starts at the cursors returned by its predecessor. -/
def singletonRow (a t : Fin d) (bank sel cross : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool) : SingleRowData n d (blocks*(h*b)) :=
  ⟨D.axis,a,t,bank,sel,cross,value⟩

/-- Starting with the actual two common words of a strict row, the packet pass
and both singleton orientations meet their native preparation conditions in their
own successive memories. The final crossing cursor reaches the declared suffix
end and the original protected words survive all three passes. -/
theorem strictRows_prepared (src : Set ℕ) (m : Memory w) (bank : ℕ)
    (value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool)
    (sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair))
    (cross : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)))
    (packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
      OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w)
    (singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
      let addr := singleBase bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
      addr ∉ src ∧ addr < 2^w) :
    let endP := D.before m (packetTrials n d blocks)
    let first := D.singletonRow D.pair.val.1 D.pair.val.2 bank endP.sel endP.cross value
    let endA := first.before endP.mem (singlePairTrials n d)
    let second := D.singletonRow D.pair.val.2 D.pair.val.1 bank endP.sel endA.1 value
    let endB := second.before endA.2 (singlePairTrials n d)
    D.PreparedRow src m ∧ first.PreparedRow src endP.mem ∧ second.PreparedRow src endA.2 ∧
      endB.1 = D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => value z.1.val z.2)).length ∧
      ∀ j ∈ src, endB.2 j = m j := by
  intro endP first endA second endB
  let ps := (packetVisits blocks D.axis D.pair).flatMap (fun p => crossingStream b (D.select p) D.axis (D.supply p))
  let lo := (singleVisits blocks (h*b) D.axis D.pair.val.1 D.pair.val.2).map (fun z => value z.1.val z.2)
  let hi := (singleVisits blocks (h*b) D.axis D.pair.val.2 D.pair.val.1).map (fun z => value z.1.val z.2)
  change Resident src m D.crossing (ps++lo++hi) at cross
  have pstream : Resident src m D.crossing ps := by
    simpa only [List.length_nil,Nat.add_zero] using Resident.slice [] ps (lo++hi)
      (by simpa only [List.nil_append,List.append_assoc] using cross : Resident src m D.crossing ([]++ps++(lo++hi)))
  have prepP := D.preparedRow_of_streams src m sels pstream packetDest
  have sourceP : ∀ j ∈ src, endP.mem j = m j := D.before_source m prepP _
  have cursorP : endP.cross = D.crossing+ps.length := (D.final_cursors m).2
  have firstWords : first.crossingWords = lo := ite_eq_right D.pair.property.ne
  have firstRead : Resident src endP.mem first.crossing first.crossingWords := by
    change Resident src endP.mem endP.cross first.crossingWords
    rw [cursorP,firstWords]
    exact (Resident.slice ps lo hi cross).congr sourceP
  have prepA := first.preparedRow_of_streams src endP.mem firstRead (fun t _ => singleDest (first.pair t).1 (first.pair t).2)
  have sourceA : ∀ j ∈ src, endA.2 j = m j := fun j hj => (first.before_source endP.mem prepA _ j hj).trans (sourceP j hj)
  have cursorA : endA.1 = D.crossing+ps.length+lo.length := by
    rw [show endA.1 = endP.cross+first.crossingWords.length from first.final_cursor endP.mem,cursorP,firstWords]
  have secondWords : second.crossingWords = hi := ite_eq_right D.pair.property.ne'
  have secondRead : Resident src endA.2 second.crossing second.crossingWords := by
    change Resident src endA.2 endA.1 second.crossingWords
    rw [cursorA,secondWords]
    have bits := Resident.slice (ps++lo) hi [] (by simpa only [List.append_nil] using cross : Resident src m D.crossing ((ps++lo)++hi++[]))
    simpa only [List.length_append,Nat.add_assoc] using bits.congr sourceA
  have prepB := second.preparedRow_of_streams src endA.2 secondRead (fun t _ => singleDest (second.pair t).1 (second.pair t).2)
  refine ⟨prepP,prepA,prepB,?_,fun j hj => (second.before_source endA.2 prepB _ j hj).trans (sourceA j hj)⟩
  change endB.1 = D.crossing+(ps++lo++hi).length
  rw [show endB.1 = endA.1+second.crossingWords.length from second.final_cursor endA.2,cursorA,secondWords]
  simp only [List.length_append,Nat.add_assoc]

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRowCrossKeys
section
/-! # Every raw crossing word decodes to one valuation of its strict row

The order starts with native packet trials and their active cut lanes, then
continues with the two directed singleton scans. Each physical shared bit of
the row occurs once in this list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- A physical shared bit on this strict row, either a cut lane in its selected
packet or one singleton bit from the unordered row. -/
abbrev RowCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :=
  (Σ p : {p : Packet n d blocks // p.1.1 i = sym}, CrossLane (select p.val) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2}

def rowPackets (blocks : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (packetVisits blocks i sym).attachWith (fun p => p.1.1 i = sym) (fun p hp => (mem_packetVisits blocks i sym p).mp hp)

def rowSingles (blocks width : ℕ) (i : Fin (n+1)) (sym : Symbols d) :=
  (singleVisits blocks width i sym.val.1 sym.val.2 ++ singleVisits blocks width i sym.val.2 sym.val.1).attachWith
    (fun z => itemRow i (.inr z : Item n d blocks width) = Sym2.mk sym.val.1 sym.val.2)
    (fun z hz => (mem_singleVisits_append blocks width i sym.val.1 sym.val.2 z).mp hz)

/-- All row keys in their actual raw suffix order. -/
def rowCrossKeys (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    List (RowCrossBit b s select i sym) :=
  ((rowPackets blocks i sym).sigma (fun p => crossKeys b (select p.val) i s)).map Sum.inl ++
    (rowSingles blocks (h*b) i sym).map Sum.inr

/-- Every physical key of the strict row occurs in its emitted list. -/
theorem rowCrossKeys_mem (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (x : RowCrossBit b s select i sym) : x ∈ rowCrossKeys b s select i sym := by
  rw [rowCrossKeys,List.mem_append]
  cases x with
  | inl q =>
    obtain ⟨p,k⟩ := q
    apply Or.inl
    refine List.mem_map.mpr ⟨⟨p,k⟩,List.mem_sigma.mpr ⟨?_,crossKeys_mem b (select p.val) i k⟩,rfl⟩
    exact (List.mem_attachWith _ p).mpr ((mem_packetVisits blocks i sym p.val).mpr p.property)
  | inr z =>
    apply Or.inr (List.mem_map.mpr ⟨z,?_,rfl⟩)
    exact (List.mem_attachWith _ z).mpr ((mem_singleVisits_append blocks (h*b) i _ _ z.val).mpr z.property)

/-- No two raw suffix offsets refer to the same physical row bit. -/
theorem rowCrossKeys_nodup (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).Nodup := by
  have hp : (rowPackets blocks i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowPackets,List.attachWith_map_subtype_val] using packetVisits_nodup blocks i sym)
  have hs : (rowSingles blocks (h*b) i sym).Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [rowSingles,List.attachWith_map_subtype_val] using singleVisits_append_nodup blocks (h*b) i _ _ sym.property.ne)
  refine List.nodup_append.mpr ⟨(hp.sigma (fun _ => crossKeys_nodup ..)).map Sum.inl_injective,
    hs.map Sum.inr_injective,?_⟩
  intro x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact Sum.inl_ne_inr

/-- The physical value of one shared row bit. -/
def rowCrossValue {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : RowCrossBit b s select i sym → Bool
  | .inl ⟨p,k⟩ => z p.val (k.1,i) k.2
  | .inr x => single x.val

/-- Encoding the physical valuation gives exactly the native packet and
singleton crossing stream, bit for bit. -/
theorem commonCrossings_eq_keys (b : ℕ) (i : Fin (n+1)) (sym : Symbols d) (select : Packet n d blocks → Selector n K h)
    {s : ℕ} (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    commonCrossings b i sym select z single = (rowCrossKeys b s select i sym).map (rowCrossValue z single) := by
  rw [rowCrossKeys,List.map_append,List.map_map,List.map_map,commonCrossings,List.append_assoc]
  congr 1
  · rw [List.sigma,List.map_flatMap]
    let f := fun p : Packet n d blocks => crossingStream b (select p) i (z p)
    change (packetVisits blocks i sym).flatMap f = _
    rw [← (List.attachWith_map_subtype_val (fun p hp => (mem_packetVisits blocks i sym p).mp hp)),List.flatMap_map]
    apply List.flatMap_congr
    intro p _
    simp only [f,List.map_map,crossingStream_eq_keys]
    rfl
  · change _ = (rowSingles blocks (h*b) i sym).map (fun x => single x.val)
    rw [rowSingles,List.attachWith_map_val,List.map_append]

/-- The number of raw key positions is exactly the declared row width at its grouping cut. -/
theorem rowCrossKeys_length (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (rowCrossKeys b s select i sym).length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  have eq := commonCrossings_length (b := b) (s := s) i sym select (fun _ _ _ => false) (fun _ => false)
  rwa [commonCrossings_eq_keys,List.length_map] at eq

/-- Bijection between valuations on exactly the physical shared bits of this
row and arbitrary raw suffixes of the declared length. -/
noncomputable def rowCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (RowCrossBit b s select i sym → Bool) ≃
      {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := by
  classical
  let ks := rowCrossKeys b s select i sym
  let ord := List.Nodup.getEquivOfForallMemList ks (rowCrossKeys_nodup ..) (rowCrossKeys_mem b s select i sym)
  have len := rowCrossKeys_length b s select i sym
  refine ⟨fun f => ⟨ks.map f,by simpa only [List.length_map] using len⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property,← len]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding the row valuation recovers the native common suffix. -/
theorem rowCrossEquiv_encode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    ((rowCrossEquiv b s select i sym) (rowCrossValue z single)).val = commonCrossings b i sym select z single :=
  (commonCrossings_eq_keys ..).symm

/-- Supply digits recovered from a row valuation on its active cut. Other
positions receive a fixed zero extension. -/
def rowSupply {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (select p).2 e)) : Bool :=
  if hp : p.1.1 i = sym then
    if he : e.2 = i then f (.inl ⟨⟨p,hp⟩,e.1,⟨j.val,by simpa only [← he] using j.isLt⟩⟩) else false
  else false

/-- Singleton digits recovered from this unordered row. -/
def rowSingleton {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) (z : SingleSlot n d blocks (h*b)) : Bool :=
  if hz : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2 then f (.inr ⟨z,hz⟩) else false

/-- The two concrete arrays recovered from the row valuation restrict to that
same valuation at every physical key. -/
theorem rowCrossValue_extend {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d}
    (f : RowCrossBit b s select i sym → Bool) : rowCrossValue (rowSupply f) (rowSingleton f) = f := by
  funext x
  cases x with
  | inl q => rcases q with ⟨p,v,j⟩; simp only [rowCrossValue,rowSupply,dite_eq_left p.property,dite_true]
  | inr z => simp only [rowCrossValue,rowSingleton,dite_eq_left z.property]

/-- Decoding a raw suffix and populating the physical arrays produces those
exact raw bits again in the native trial order. -/
theorem commonCrossings_decode (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}) :
    let f := (rowCrossEquiv b s select i sym).symm raw
    commonCrossings b i sym select (rowSupply f) (rowSingleton f) = raw.val := by
  intro f
  rw [commonCrossings_eq_keys,rowCrossValue_extend]
  exact congrArg Subtype.val ((rowCrossEquiv b s select i sym).apply_symm_apply raw)

/-- Each arbitrary word of the declared length encodes precisely one assignment
on the physical shared row bits. -/
theorem existsUnique_rowCrossValue (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d)
    (raw : List Bool) (len : raw.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i) :
    ∃! f : RowCrossBit b s select i sym → Bool, (rowCrossKeys b s select i sym).map f = raw := by
  let e := rowCrossEquiv b s select i sym
  let x : {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i} := ⟨raw,len⟩
  exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x),fun f hf => e.injective ((Subtype.ext hf).trans (e.apply_symm_apply x).symm)⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0354
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterGlobalCrossKeys
section
/-! # Reassembling every strict row into one global shared-cut assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase

variable {n d blocks h K : ℕ}

/-- The active bits crossing one grouping cut: selected-axis supply lanes
and singleton slots with different endpoint symbols on this axis. -/
abbrev GlobalCrossBit (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (Σ p : Packet n d blocks, CrossLane (select p) i s) ⊕
    {z : SingleSlot n d blocks (h*b) // z.1.val.1 i ≠ z.1.val.2 i}

def sortedSymbols (a b : Fin d) (ne : a ≠ b) : Symbols d :=
  if lt : a < b then ⟨(a,b),lt⟩ else ⟨(b,a),lt_of_le_of_ne (le_of_not_gt lt) ne.symm⟩

theorem sortedSymbols_row (a b : Fin d) (ne : a ≠ b) :
    Sym2.mk a b = Sym2.mk (sortedSymbols a b ne).val.1 (sortedSymbols a b ne).val.2 := by
  unfold sortedSymbols
  split <;> first | rfl | exact Sym2.eq_swap

theorem symbols_inj {x y : Symbols d} (h : Sym2.mk x.val.1 x.val.2 = Sym2.mk y.val.1 y.val.2) : x = y := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have lt := x.property
    rw [h₁,h₂] at lt
    exact (y.property.not_gt lt).elim

theorem singleton_ne {b : ℕ} {i : Fin (n+1)} {sym : Symbols d} {z : SingleSlot n d blocks (h*b)}
    (row : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk sym.val.1 sym.val.2) : z.1.val.1 i ≠ z.1.val.2 i := by
  intro eq
  have hr : (itemRow i (.inr z : Item n d blocks (h*b))).IsDiag := Sym2.mk_isDiag_iff.mpr eq
  exact sym.property.ne (Sym2.mk_isDiag_iff.mp (row ▸ hr))

/-- Forget the row tag while retaining the complete physical bit identity. -/
def globalOfRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} {sym : Symbols d} :
    RowCrossBit b s select i sym → GlobalCrossBit b s select i
  | .inl ⟨p,k⟩ => .inl ⟨p.val,k⟩
  | .inr z => .inr ⟨z.val,singleton_ne z.property⟩

theorem same_single_row {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {x y : Symbols d} (eq : x = y) (z : SingleSlot n d blocks (h*b))
    (hx : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk x.val.1 x.val.2)
    (hy : itemRow i (.inr z : Item n d blocks (h*b)) = Sym2.mk y.val.1 y.val.2) :
    (⟨x,.inr ⟨z,hx⟩⟩ : Σ t, RowCrossBit b s select i t) = ⟨y,.inr ⟨z,hy⟩⟩ := by
  subst y; rfl

/-- A shared singleton chooses the increasing representative of its two symbols;
a cut supply uses the increasing symbol pair of its physical packet. -/
def globalCrossBitEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (Σ sym : Symbols d, RowCrossBit b s select i sym) ≃ GlobalCrossBit b s select i where
  toFun x := globalOfRow x.2
  invFun
    | .inl ⟨p,k⟩ => ⟨p.1.1 i,.inl ⟨⟨p,rfl⟩,k⟩⟩
    | .inr ⟨z,ne⟩ => ⟨sortedSymbols _ _ ne,.inr ⟨z,sortedSymbols_row _ _ ne⟩⟩
  left_inv := by
    rintro ⟨sym,⟨⟨p,hp⟩,k⟩ | ⟨z,hz⟩⟩
    · subst sym; rfl
    · let ne := singleton_ne hz
      have he : sortedSymbols _ _ ne = sym := symbols_inj ((sortedSymbols_row _ _ ne).symm.trans hz)
      exact same_single_row he z _ _
  right_inv := by rintro (⟨p,k⟩|⟨z,hz⟩) <;> rfl

/-- Product of the actual raw suffix types over all strict symbol rows. -/
abbrev StrictCrossWords (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :=
  (sym : Symbols d) → {xs : List Bool // xs.length = subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i}

/-- A single assignment on the physical shared cut is equivalent to arbitrary
raw suffix words of the declared lengths on all strict rows simultaneously. -/
noncomputable def globalCrossEquiv (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) :
    (GlobalCrossBit b s select i → Bool) ≃ StrictCrossWords b s select i :=
  ((globalCrossBitEquiv b s select i).symm.arrowCongr (Equiv.refl Bool)).trans <|
    (Equiv.piCurry (fun (_ : Symbols d) _ => Bool)).trans (Equiv.piCongrRight (rowCrossEquiv b s select i))

/-- Each component of the global equivalence emits the native row keys in order. -/
theorem globalCrossEquiv_apply (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
    (f : GlobalCrossBit b s select i → Bool) (sym : Symbols d) :
    ((globalCrossEquiv b s select i) f sym).val = (rowCrossKeys b s select i sym).map (fun k => f (globalOfRow k)) := rfl

/-- Native payload identity of an active cut bit. -/
def globalBitIndex {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    GlobalCrossBit b s select i → Assignment.BitIndex b s select
  | .inl ⟨p,k⟩ => .inr (.inr ⟨p,(k.1,i),k.2⟩)
  | .inr z => .inl z.val

theorem globalBitIndex_injective {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)} :
    Function.Injective (globalBitIndex (b := b) (s := s) (select := select) (i := i)) := by
  rintro (⟨p,v,j⟩|⟨z,ne⟩) (⟨p',v',j'⟩|⟨z',ne'⟩) he <;> cases he <;> rfl

/-- The region chosen by the paper's physical routing for every shared row key. -/
theorem route_rowBit {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {sym : Symbols d} (owner : Fin d → Team) (x : RowCrossBit b s select i sym) :
    Assignment.route i owner (globalBitIndex (globalOfRow x)) = .inl (Sym2.mk sym.val.1 sym.val.2) := by
  rcases x with ⟨p,k⟩ | z
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_true]
    exact congrArg Sum.inl ((packet_itemRow_eq_iff (width := h*b) i sym p.val).mpr p.property)
  · simp only [globalOfRow,globalBitIndex,Assignment.route,ite_eq_right (singleton_ne z.property)]
    exact congrArg Sum.inl z.property

theorem global_of_shared {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    {owner : Fin d → Team} {r : Sym2 (Fin d)} (k : Assignment.BitIndex b s select) (hr : Assignment.route i owner k = .inl r) :
    ∃ x : GlobalCrossBit b s select i, globalBitIndex x = k := by
  rcases k with z | (a | ⟨p,⟨v,j⟩,a⟩)
  · by_cases eq : z.1.val.1 i = z.1.val.2 i
    · simp [Assignment.route,eq] at hr
    · exact ⟨.inr ⟨z,eq⟩,rfl⟩
  · simp [Assignment.route] at hr
  · by_cases eq : j = i
    · subst j; exact ⟨.inl ⟨p,v,a⟩,rfl⟩
    · simp [Assignment.route,eq] at hr

/-- The key type of a strict raw row is exactly the corresponding shared fiber
of `Assignment.Choices`, including when both groups belong to one team. -/
noncomputable def rowChoiceEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (sym : Symbols d) :
    RowCrossBit b s select i sym ≃ {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl (Sym2.mk sym.val.1 sym.val.2)} := by
  refine Equiv.ofBijective (fun x => ⟨globalBitIndex (globalOfRow x),route_rowBit owner x⟩) ⟨?_,?_⟩
  · intro x y he
    have eq := globalBitIndex_injective (congrArg Subtype.val he)
    have eq' : (⟨sym,x⟩ : Σ t, RowCrossBit b s select i t) = ⟨sym,y⟩ := (globalCrossBitEquiv b s select i).injective eq
    cases eq'; rfl
  · rintro ⟨k,hk⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hk
    obtain ⟨⟨row,key⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
    have same : row = sym := symbols_inj (Sum.inl.inj ((route_rowBit owner key).symm.trans hk))
    subst row
    exact ⟨key,rfl⟩

/-- The unordered routing row of a shared bit, with its unique increasing representative. -/
def globalRow {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (x : GlobalCrossBit b s select i) : Symbols d := ((globalCrossBitEquiv b s select i).symm x).1

/-- Every shared bit actually routes to its reconstructed row. -/
theorem route_global {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h} {i : Fin (n+1)}
    (owner : Fin d → Team) (x : GlobalCrossBit b s select i) :
    Assignment.route i owner (globalBitIndex x) = .inl (Sym2.mk (globalRow x).val.1 (globalRow x).val.2) := by
  obtain ⟨⟨sym,k⟩,rfl⟩ := (globalCrossBitEquiv b s select i).surjective x
  simp only [globalRow,Equiv.symm_apply_apply]
  exact route_rowBit owner k

/-- The raw common-bit domain accounts for the entire shared half of the
existing physical assignment. Diagonal unordered rows have empty shared fibers. -/
noncomputable def globalSharedIndex {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : GlobalCrossBit b s select i ≃
      (Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r}) := by
  let g (x : GlobalCrossBit b s select i) : Σ r : Sym2 (Fin d), {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} :=
    ⟨Sym2.mk (globalRow x).val.1 (globalRow x).val.2,globalBitIndex x,route_global owner x⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y hxy
    exact globalBitIndex_injective (congrArg (fun q => q.2.val) hxy)
  · rintro ⟨r,k,hr⟩
    obtain ⟨x,rfl⟩ := global_of_shared k hr
    have same : r = Sym2.mk (globalRow x).val.1 (globalRow x).val.2 := Sum.inl.inj (hr.symm.trans (route_global owner x))
    subst r
    exact ⟨x,rfl⟩

/-- The private half of the physical choices, retaining the actual owning team. -/
abbrev PrivateBitChoices {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) :=
  (t : Team) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr t} → Bool

/-- Physical distributed choices are exactly the raw suffixes for every strict
row and the original private team bits. This includes same-owner strict rows. -/
noncomputable def choiceWordsEquiv {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) : Assignment.Choices b s select i owner ≃
      StrictCrossWords b s select i × PrivateBitChoices b s select i owner := by
  let Shared := (r : Sym2 (Fin d)) → {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inl r} → Bool
  let split : Assignment.Choices b s select i owner ≃ Shared × PrivateBitChoices b s select i owner :=
    ⟨fun f => (fun r => f (.inl r),fun t => f (.inr t)),fun fg r => match r with
      | .inl r => fg.1 r | .inr t => fg.2 t,
      fun f => by funext r; cases r <;> rfl,fun _ => rfl⟩
  let shared : Shared ≃ (GlobalCrossBit b s select i → Bool) :=
    (Equiv.piCurry (fun (_ : Sym2 (Fin d)) _ => Bool)).symm.trans ((globalSharedIndex b s select i owner).symm.arrowCongr (Equiv.refl Bool))
  exact split.trans ((shared.trans (globalCrossEquiv b s select i)).prodCongr (Equiv.refl _))

private theorem lookup_at_region {Team : Type*} {b s : ℕ} {select : Packet n d blocks → Selector n K h}
    {i : Fin (n+1)} {owner : Fin d → Team} (f : Assignment.Choices b s select i owner) (k : Assignment.BitIndex b s select)
    {r : Assignment.Region d Team} (eq : Assignment.route i owner k = r) : f r ⟨k,eq⟩ = Assignment.lookup f k := by
  subst r; rfl

/-- The common suffix emitted by `choiceWordsEquiv` is exactly the physical
crossing stream formed by lookup in the existing distributed assignment. -/
theorem choiceWordsEquiv_shared {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (sym : Symbols d) :
    (((choiceWordsEquiv b s select i owner) f).1 sym).val = commonCrossings b i sym select
      (fun p e j => Assignment.lookup f (.inr (.inr ⟨p,e,j⟩))) (fun z => Assignment.lookup f (.inl z)) := by
  rw [commonCrossings_eq_keys]
  apply List.map_congr_left
  intro x _
  let k := globalOfRow x
  change f (.inl (Sym2.mk (globalRow k).val.1 (globalRow k).val.2)) ⟨globalBitIndex k,route_global owner k⟩ = _
  rw [lookup_at_region f (globalBitIndex k) (route_global owner k)]
  cases x <;> rfl

/-- The team component of the equivalence is the original private routing fiber. -/
theorem choiceWordsEquiv_private {Team : Type*} (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (owner : Fin d → Team) (f : Assignment.Choices b s select i owner) (t : Team) :
    ((choiceWordsEquiv b s select i owner) f).2 t = f (.inr t) := rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamPrivateKeys
section
/-! # Bijection from physical private bits to the actual ordered team words

The team visits each directed symbol pair in ascending square-array order
and enters the local row program exactly when it owns the first symbol.
Two groups on the same team contribute their separate endpoint views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks h K : ℕ} {Team : Type*} [DecidableEq Team]
variable (b s : ℕ) (select : Packet n d blocks → Selector n K h) (i : Fin (n+1))
variable (owner : Fin d → Team) (team : Team)

/-- Actual finite row block read by the selected team at the given square ordinal. -/
def teamBlock (q : Fin (d*d)) : List (Assignment.BitIndex b s select) :=
  let v := finProdFinEquiv.symm q
  if owner v.1 = team then rowPrivateKeys select i b s v else []

/-- Chronological private-key list of one team's outer symbol scan. -/
def teamPrivateKeys : List (Assignment.BitIndex b s select) :=
  (List.finRange (d*d)).flatMap (teamBlock b s select i owner team)

private theorem teamBlock_mem (q : Fin (d*d)) (k : Assignment.BitIndex b s select) :
    k ∈ teamBlock b s select i owner team q ↔
      privateView i k = some (finProdFinEquiv.symm q) ∧ owner (finProdFinEquiv.symm q).1 = team := by
  simp [teamBlock,rowPrivateKeys_mem,and_comm]

/-- The team's list is exhaustive exactly on its physical private routing fiber. -/
theorem teamPrivateKeys_mem (k : Assignment.BitIndex b s select) :
    k ∈ teamPrivateKeys b s select i owner team ↔ Assignment.route i owner k = .inr team := by
  simp only [teamPrivateKeys,List.mem_flatMap,List.mem_finRange,true_and,teamBlock_mem,route_private_iff_view]
  constructor
  · rintro ⟨q,hq⟩; exact ⟨_,hq⟩
  · rintro ⟨v,hv⟩; exact ⟨finProdFinEquiv v,by simpa only [Equiv.symm_apply_apply] using hv⟩

/-- Distinct directed endpoint views have disjoint private keys, including
when the same physical team enters both endpoint programs. -/
theorem teamPrivateKeys_nodup : (teamPrivateKeys b s select i owner team).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun q _ => ?_,(List.nodup_finRange (d*d)).imp ?_⟩
  · dsimp only [teamBlock]
    split <;> first | exact rowPrivateKeys_nodup .. | exact List.nodup_nil
  · intro q r ne
    exact List.disjoint_left.mpr fun k hq hr => ne (finProdFinEquiv.symm.injective (Option.some.inj
      (((teamBlock_mem ..).mp hq).1.symm.trans ((teamBlock_mem ..).mp hr).1)))

/-- Fixed-length arbitrary private tapes at every physical team. Lengths are
those of the actual local loops after the packet selectors are fixed. -/
abbrev TeamPrivateWords :=
  (t : Team) → {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner t).length}

def fiberKeys := (teamPrivateKeys b s select i owner team).attachWith
  (fun k => Assignment.route i owner k = .inr team) (fun _ hk => (teamPrivateKeys_mem ..).mp hk)

/-- A fixed private team word has exactly one labeling of its entire routed
fiber. The inverse reads the chronological index of each physical bit. -/
noncomputable def teamPrivateEquiv :
    ({k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team} → Bool) ≃
      {xs : List Bool // xs.length = (teamPrivateKeys b s select i owner team).length} := by
  classical
  let ks := fiberKeys b s select i owner team
  have cover (x : {k : Assignment.BitIndex b s select // Assignment.route i owner k = .inr team}) : x ∈ ks :=
    (List.mem_attachWith _ x).mpr ((teamPrivateKeys_mem ..).mpr x.property)
  have nd : ks.Nodup := List.Nodup.of_map Subtype.val
    (by simpa only [ks,fiberKeys,List.attachWith_map_subtype_val] using teamPrivateKeys_nodup b s select i owner team)
  let ord := List.Nodup.getEquivOfForallMemList ks nd cover
  have len : ks.length = (teamPrivateKeys b s select i owner team).length := List.length_attachWith ..
  refine ⟨fun f => ⟨ks.map f,by simp only [List.length_map,len]⟩,
    fun xs k => xs.val[(ord.symm k).val]'(by rw [xs.property,← len]; exact (ord.symm k).isLt),?_,?_⟩
  · intro f
    funext k
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply k)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simpa only [List.length_map] using len.trans xs.property.symm)
    intro j hj _
    have hj' : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hj'⟩ := ord.symm_apply_apply ⟨j,hj'⟩
    simp [eq]

/-- One independent native team tape per private physical routing fiber. -/
noncomputable def privateWordsEquiv :
    PrivateBitChoices b s select i owner ≃ TeamPrivateWords b s select i owner :=
  Equiv.piCongrRight (fun t => teamPrivateEquiv b s select i owner t)

/-- Shared suffixes and actual private team words together represent every
physical choice, with a unique inverse even when strict rows are co-owned. -/
noncomputable def nativeWordsEquiv :
    Assignment.Choices b s select i owner ≃ StrictCrossWords b s select i × TeamPrivateWords b s select i owner :=
  (choiceWordsEquiv b s select i owner).trans ((Equiv.refl _).prodCongr (privateWordsEquiv b s select i owner))

/-- Reading the encoded team's private word amounts to looking up its ordered
list in the original distributed assignment. -/
theorem nativeWordsEquiv_private (f : Assignment.Choices b s select i owner) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      (teamPrivateKeys b s select i owner team).map (Assignment.lookup f) := by
  change (fiberKeys b s select i owner team).map (f (.inr team)) = _
  rw [← List.attachWith_map_subtype_val (fun k hk => (teamPrivateKeys_mem b s select i owner team k).mp hk),
    List.map_map]
  apply List.map_congr_left
  rintro ⟨k,hk⟩ _
  change f (.inr team) ⟨k,hk⟩ = Assignment.lookup f k
  have read (r : Assignment.Region d Team) (h : Assignment.route i owner k = r) :
      f r ⟨k,h⟩ = Assignment.lookup f k := by subst r; rfl
  exact read _ hk

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterSelectorPrefix
section
/-! # Unique recovery of the physical selectors from a complete common prefix

At any fixed advertised coordinate the accepted packet trials determine the
order of the fixed-width selector words. Each valid little-endian ordinal
chooses exactly one summand. A short prefix, a long prefix, or an unused
ordinal fails the decoding test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.BurstRAM VPVNP.RAMSerialization

variable {n K h : ℕ}

/-- Decode one complete selector field by the same little-endian ordinal used by the native reader. -/
def decodeSelector (n K h : ℕ) (bs : List Bool) : Option (Selector n K h) :=
  if hl : bs.length = selectorWidth n K h then
    let a := (VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).symm (fun j => bs[j.val]'(by rw [hl]; exact j.isLt))
    if ha : a.val < Fintype.card (Selector n K h) then some ((selectorOrder n K h).symm ⟨a.val,ha⟩) else none
  else none

/-- Decoding a selected summand's physical prefix returns that summand. -/
theorem decodeSelector_encode (u : Selector n K h) : decodeSelector n K h (selectorStream u) = some u := by
  let a : Word (selectorWidth n K h) := ⟨(selectorOrder n K h u).val,
    (selectorOrder n K h u).isLt.trans_le (Nat.le_pow_clog (by decide) _)⟩
  have eq : (VPVNP.RAMSerialization.wordBits _).symm (fun j : Fin (selectorWidth n K h) =>
      (selectorStream u)[j.val]'(by rw [selectorStream_length]; exact j.isLt)) = a := by
    apply (VPVNP.RAMSerialization.wordBits _).injective
    rw [Equiv.apply_symm_apply]
    funext j
    simp only [selectorStream,List.getElem_ofFn]
    rfl
  simp only [decodeSelector,dite_eq_left (selectorStream_length u),eq]
  have ha : a.val < Fintype.card (Selector n K h) := (selectorOrder n K h u).isLt
  rw [dite_eq_left ha]
  exact congrArg some ((selectorOrder n K h).symm_apply_apply u)

/-- A raw word decodes precisely when it is the unique correct physical selector encoding. -/
theorem decodeSelector_iff (bs : List Bool) (u : Selector n K h) :
    decodeSelector n K h bs = some u ↔ bs = selectorStream u := by
  constructor
  · unfold decodeSelector
    split
    · rename_i hl
      dsimp only
      split
      · rename_i ha
        intro hu
        obtain rfl := Option.some.inj hu
        apply List.ext_getElem (hl.trans (selectorStream_length _).symm)
        intro j hj _
        let k : Fin (selectorWidth n K h) := ⟨j,hl ▸ hj⟩
        have eq := congrFun ((VPVNP.RAMSerialization.wordBits (selectorWidth n K h)).apply_symm_apply
          (fun t => bs[t.val]'(by rw [hl]; exact t.isLt))) k
        simp only [selectorStream,List.getElem_ofFn,Equiv.apply_symm_apply]
        exact eq.symm
      · simp
    · simp
  · rintro rfl
    exact decodeSelector_encode _

/-- Decode the exact number of summands in the physical packet trial list. -/
def decodeSelectors (n K h : ℕ) : ℕ → List Bool → Option (List (Selector n K h))
  | 0,bs => if bs = [] then some [] else none
  | k+1,bs => do
      let u ← decodeSelector n K h (bs.take (selectorWidth n K h))
      let us ← decodeSelectors n K h k (bs.drop (selectorWidth n K h))
      return u::us

/-- A raw prefix is accepted exactly for the ordered list of actual selectors whose
native bit encodings concatenate to that prefix. This includes zero-width selector fields. -/
theorem decodeSelectors_iff (count : ℕ) (bs : List Bool) (us : List (Selector n K h)) :
    decodeSelectors n K h count bs = some us ↔ us.length = count ∧ bs = us.flatMap selectorStream := by
  induction count generalizing bs us with
  | zero =>
    cases bs <;> cases us <;> simp [decodeSelectors]
  | succ k ih =>
    simp only [decodeSelectors,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,decodeSelector_iff,ih]
    constructor
    · rintro ⟨u,head,tail,⟨len,rest⟩,rfl⟩
      exact ⟨by simp [len],by rw [List.flatMap_cons,← head,← rest,List.take_append_drop]⟩
    · cases us with
      | nil => simp
      | cons u us =>
        rintro ⟨len,rfl⟩
        refine ⟨u,?_,us,⟨by simpa using len,?_⟩,rfl⟩
        · rw [List.flatMap_cons,← selectorStream_length u,List.take_append_length]
        · rw [List.flatMap_cons,← selectorStream_length u,List.drop_append_length]

/-- Native fixed-width decoding of a valid symbol-pair prefix visits exactly the
summands at the true physical packets in their increasing trial order. -/
theorem commonSelectors_decode {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (sym : Symbols d) :
    decodeSelectors n K h (packetVisits blocks i sym).length (commonSelectors select i sym) =
      some ((packetVisits blocks i sym).map select) := by
  apply (decodeSelectors_iff ..).mpr
  exact ⟨List.length_map _,by simp [commonSelectors,List.flatMap_map,Function.comp_def]⟩

/-- At a fixed grouping coordinate, equality of all shared selector prefixes
forces equality of the complete selector tuple, including packets on different rows. -/
theorem commonSelectors_injective {d blocks : ℕ} (i : Fin (n+1))
    {u v : Packet n d blocks → Selector n K h}
    (eq : ∀ sym : Symbols d, commonSelectors u i sym = commonSelectors v i sym) : u = v := by
  funext p
  let sym := p.1.1 i
  have decoded := (commonSelectors_decode u i sym).symm.trans
    ((congrArg (decodeSelectors n K h (packetVisits blocks i sym).length) (eq sym)).trans
      (commonSelectors_decode v i sym))
  exact List.map_inj_left.mp (Option.some.inj decoded) p ((mem_packetVisits ..).mpr rfl)

/-- For an advertised grouping coordinate, the collection of all raw shared selector
prefixes passes exactly when one complete tuple of physical selectors realizes them.
The grouping coordinate is fixed before this test, so its later minimality check can
use the reconstructed summands. -/
theorem validPrefixes_iff_existsUnique {d blocks : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool) :
    (∀ sym, (decodeSelectors n K h (packetVisits blocks i sym).length (raw sym)).isSome) ↔
      ∃! u : Packet n d blocks → Selector n K h, ∀ sym, raw sym = commonSelectors u i sym := by
  classical
  constructor
  · intro valid
    choose us read using fun sym => Option.isSome_iff_exists.mp (valid sym)
    have decode (sym : Symbols d) := (decodeSelectors_iff ..).mp (read sym)
    have index (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        (packetVisits blocks i sym).idxOf p < (us sym).length := by
      rw [(decode sym).1]
      exact List.idxOf_lt_length_iff.mpr ((mem_packetVisits ..).mpr hp)
    let u (p : Packet n d blocks) := (us (p.1.1 i))[(packetVisits blocks i (p.1.1 i)).idxOf p]'(index _ _ rfl)
    have atIndex (sym : Symbols d) (p : Packet n d blocks) (hp : p.1.1 i = sym) :
        u p = (us sym)[(packetVisits blocks i sym).idxOf p]'(index sym p hp) := by subst sym; rfl
    have hu (sym : Symbols d) : (packetVisits blocks i sym).map u = us sym := by
      apply List.ext_getElem ((List.length_map _).trans (decode sym).1.symm)
      intro k hk _
      have kl : k < (packetVisits blocks i sym).length := by simpa using hk
      let p := (packetVisits blocks i sym)[k]
      have mem : p ∈ packetVisits blocks i sym := List.getElem_mem kl
      have ord : (packetVisits blocks i sym).idxOf p = k := (packetVisits_nodup ..).idxOf_getElem k kl
      simpa only [List.getElem_map,ord] using atIndex sym p ((mem_packetVisits ..).mp mem)
    have field (sym : Symbols d) : raw sym = commonSelectors u i sym := by
      exact (decode sym).2.trans (by rw [← hu sym]; simp [commonSelectors,List.flatMap_map,Function.comp_def])
    exact ⟨u,field,fun v hv => commonSelectors_injective i fun sym => (hv sym).symm.trans (field sym)⟩
  · rintro ⟨u,fields,_⟩ sym
    rw [fields sym,commonSelectors_decode]
    rfl

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterCommonDecoder
section
/-! # The complete shared lists of one advertised declaration

The selector prefix is decoded before the dependent crossing suffix. A passing
declaration fixes the grouping coordinate and the advertised lengths in all
rows. Each accepted collection of shared words corresponds to exactly one
complete selector tuple and one assignment to every shared cut bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical

variable {n d blocks b h K s : ℕ}

/-- Payload of a valid declaration before any group-private bits are read. -/
abbrev DeclaredShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) :=
  (u : {u : Packet n d blocks → Selector n K h // passesLengths b s u D}) ×
    ((sym : Symbols d) → RowCrossBit b s u.val D.1 sym → Bool)

/-- Actual shared words in native execution order, one selector prefix and one cut suffix per strict row. -/
def sharedWords (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) : List Bool :=
  commonSelectors a.1.val D.1 sym ++ (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym)

/-- Format checks on the complete raw lists followed by the physical row and coordinate tests on decoded selectors. -/
structure AcceptsShared (blocks b h K s : ℕ) (D : LengthDeclaration n d) (raw : Symbols d → List Bool) : Prop where
  /-- The raw width is exactly that of the shared transmission row. -/
  lengths : ∀ sym, (raw sym).length = rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2) +
    D.2 (Sym2.mk sym.val.1 sym.val.2) D.1
  /-- Each of the native selector reads returns a valid in-range ordinal. -/
  selectors : ∀ sym, (decodeSelectors n K h (packetVisits blocks D.1 sym).length
    ((raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome
  /-- Once the selector prefixes fix the summands, their true widths and first minimum are checked. -/
  declaration : ∀ select : Packet n d blocks → Selector n K h,
    (∀ sym : Symbols d, (raw sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors select D.1 sym) → passesLengths b s select D

private theorem sharedPrefix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).take (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      commonSelectors a.1.val D.1 sym := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.take_append_length]

private theorem sharedSuffix (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) (sym : Symbols d) :
    (sharedWords D a sym).drop (rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)) =
      (rowCrossKeys b s a.1.val D.1 sym).map (a.2 sym) := by
  rw [sharedWords,← commonSelectors_length a.1.val D.1 sym,List.drop_append_length]

/-- Encoding a physical shared payload passes all actual shared-list and declaration tests. -/
theorem sharedWords_accept (D : LengthDeclaration n d) (a : DeclaredShared blocks b h K s D) :
    AcceptsShared blocks b h K s D (sharedWords D a) := by
  constructor
  · intro sym
    simp only [sharedWords,List.length_append,List.length_map,commonSelectors_length,rowCrossKeys_length,a.1.property.1]
  · intro sym
    rw [sharedPrefix,commonSelectors_decode]
    rfl
  · intro select prefixes
    have eq := commonSelectors_injective D.1 (fun sym => (prefixes sym).symm.trans (sharedPrefix D a sym))
    exact eq ▸ a.1.property

/-- Each accepted set of routed raw lists has one physical shared payload, with
its full selector tuple and its exact active cut-lane values. -/
theorem sharedWords_iff (D : LengthDeclaration n d) (raw : Symbols d → List Bool) :
    AcceptsShared blocks b h K s D raw ↔ ∃! a : DeclaredShared blocks b h K s D, sharedWords D a = raw := by
  constructor
  · intro accepted
    let width (sym : Symbols d) := rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)
    let prefixBits (sym : Symbols d) := (raw sym).take (width sym)
    obtain ⟨select,sel,unique⟩ := (validPrefixes_iff_existsUnique (blocks := blocks) (K := K) (h := h)
      D.1 prefixBits).mp accepted.selectors
    have passing := accepted.declaration select sel
    have slen (sym : Symbols d) :
        ((raw sym).drop (width sym)).length = subtotals itemRow (crossCount b s select) D.1
          (Sym2.mk sym.val.1 sym.val.2) D.1 := by
      rw [List.length_drop,accepted.lengths,← passing.1]
      exact Nat.add_sub_cancel_left ..
    let payload (sym : Symbols d) := (rowCrossEquiv b s select D.1 sym).symm
      ⟨(raw sym).drop (width sym),slen sym⟩
    let a : DeclaredShared blocks b h K s D := ⟨⟨select,passing⟩,payload⟩
    have emits : sharedWords D a = raw := by
      funext sym
      have suffix := congrArg Subtype.val ((rowCrossEquiv b s select D.1 sym).apply_symm_apply
        ⟨(raw sym).drop (width sym),slen sym⟩)
      change commonSelectors select D.1 sym ++ (rowCrossKeys b s select D.1 sym).map (payload sym) = _
      change (rowCrossKeys b s select D.1 sym).map (payload sym) = (raw sym).drop (width sym) at suffix
      rw [← sel sym,suffix]
      exact List.take_append_drop ..
    refine ⟨a,emits,?_⟩
    rintro ⟨⟨select',passing'⟩,pay'⟩ he
    let a' : DeclaredShared blocks b h K s D := ⟨⟨select',passing'⟩,pay'⟩
    have hsel := unique select' (fun sym => by
      change (raw sym).take (width sym) = _
      rw [← congrFun he sym]
      exact sharedPrefix D a' sym)
    subst select'
    have eq : pay' = payload := by
      funext sym
      apply (rowCrossEquiv b s select D.1 sym).injective
      apply Subtype.ext
      have hh := congrArg (List.drop (width sym)) (congrFun (he.trans emits.symm) sym)
      exact (sharedSuffix D _ sym).symm.trans (hh.trans (sharedSuffix D a sym))
    subst pay'
    rfl
  · rintro ⟨a,he,_⟩
    exact he ▸ sharedWords_accept D a

/-- Bijection used to replace the sum over passing physical shared words with the sum over the mathematical payloads. -/
noncomputable def declaredSharedEquiv (blocks b h K s : ℕ) (D : LengthDeclaration n d) :
    DeclaredShared blocks b h K s D ≃ {raw : Symbols d → List Bool // AcceptsShared blocks b h K s D raw} := by
  refine Equiv.ofBijective (fun a => ⟨sharedWords D a,sharedWords_accept D a⟩) ⟨?_,?_⟩
  · intro a a' he
    have ha := (sharedWords_iff D (sharedWords D a)).mp (sharedWords_accept D a)
    exact ha.unique rfl (congrArg Subtype.val he).symm
  · intro raw
    obtain ⟨a,he,_⟩ := (sharedWords_iff D raw.val).mp raw.property
    exact ⟨a,Subtype.ext he⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterRawPrefixChunks
section
/-! # Reconstructing the physical selector prefix from the native trial reads

A valid packet trial consumes one fixed-width chunk at the compact rank of
that trial. An invalid trial consumes zero bits. These chunks reconstruct
the entire received selector stream and its decoding, also for width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned RoutingISA.OwnedVertex Tally VPVNP.BurstRAM

variable {n d blocks w : ℕ}

/-- Bits read from the received list at a fixed start and width. -/
def rawChunk (raw : List Bool) (off width : ℕ) : List Bool := (raw.drop off).take width

/-- A completely represented chunk has the native read width. -/
theorem rawChunk_length (raw : List Bool) (off width : ℕ) (fits : off+width ≤ raw.length) :
    (rawChunk raw off width).length = width := by
  simp only [rawChunk,List.length_take,List.length_drop]
  omega

/-- The chunk is present at the physical shared-row base plus its exact offset. -/
theorem Resident.chunk {src : Set ℕ} {m : Memory w} {base : ℕ} {raw : List Bool}
    (res : Resident src m base raw) (off width : ℕ) (bound : off ≤ raw.length) :
    Resident src m (base+off) (rawChunk raw off width) := by
  let preBits := raw.take off
  let suffix := raw.drop off
  let endWords := suffix.drop width
  have split : preBits ++ rawChunk raw off width ++ endWords = raw := by
    simp only [preBits,rawChunk,endWords,suffix,List.append_assoc,List.take_append_drop]
  have slice := Resident.slice preBits (rawChunk raw off width) endWords (split ▸ res)
  simpa only [preBits,List.length_take,Nat.min_eq_left bound] using slice

/-- The exact compact selector interval of one native packet trial. -/
def selectorChunk (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) : List Bool :=
  rawChunk raw (selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h) (selectorWidth n K h)

/-- Every valid trial's selector interval is in range in the received fixed-width row. -/
theorem selectorChunk_fits (K h : ℕ) (raw : List Bool) (i : Fin (n+1)) (pair : Symbols d)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (t : Fin (packetTrials n d blocks)) (ht : packetTrialValid t) :
    selectedPrefix (blocks := blocks) i pair t.val * selectorWidth n K h + selectorWidth n K h ≤ raw.length := by
  rw [len,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (selectedPrefix_capacity i pair t ht)

/-- The compact counter advances exactly on valid native trials. -/
theorem selectedPrefix_next (i : Fin (n+1)) (pair : Symbols d) (t : Fin (packetTrials n d blocks)) :
    selectedPrefix (blocks := blocks) i pair (t.val+1) = selectedPrefix (blocks := blocks) i pair t.val +
      (if packetTrialValid t then 1 else 0) := by
  unfold selectedPrefix
  rw [Finset.sum_range_succ]
  by_cases good : packetTrialValid t <;> simp [packetAtNat,packetTrial,t.isLt,good]

/-- The actual common prefix of a row is fixed by the chunks consumed at all
valid native trials. The accumulator skips invalid trials in their native order. -/
theorem raw_eq_commonSelectors_of_chunks {K h : ℕ} (u : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t),
      selectorChunk K h raw i pair t = selectorStream (u (packetRowEquiv i pair ⟨t,ok⟩).val)) :
    raw = commonSelectors u i pair := by
  let emit (t : Fin (packetTrials n d blocks)) := (packetTrial i pair t).toList.flatMap (selectorStream ∘ u)
  let off (k : ℕ) := selectedPrefix (blocks := blocks) i pair k * selectorWidth n K h
  have pre (k : ℕ) (hk : k ≤ packetTrials n d blocks) : raw.take (off k) = trialPrefix emit k := by
    induction k with
    | zero => simp [off,selectedPrefix,trialPrefix]
    | succ k ih =>
      let t : Fin (packetTrials n d blocks) := ⟨k,hk⟩
      rw [show k+1 = t.val+1 from rfl,trialPrefix_step emit t]
      by_cases ok : packetTrialValid t
      · have inc : off (t.val+1) = off t.val + selectorWidth n K h := by
          simp only [off,selectedPrefix_next,ite_eq_left ok,Nat.add_mul,Nat.one_mul]
        rw [inc,List.take_add,ih (by omega)]
        change trialPrefix emit t.val ++ selectorChunk K h raw i pair t = trialPrefix emit t.val ++ emit t
        rw [chunks t ok]
        simp only [emit,packetTrial,dite_eq_left ok,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,Function.comp_apply]
      · have skip : off (t.val+1) = off t.val := by simp only [off,selectedPrefix_next,ite_eq_right ok,Nat.add_zero]
        rw [skip,ih (by omega)]
        change trialPrefix emit t.val = trialPrefix emit t.val ++ emit t
        simp only [emit,packetTrial,dite_eq_right ok,Option.toList_none,List.flatMap_nil,List.append_nil]
  have all := pre _ le_rfl
  rw [show off (packetTrials n d blocks) = raw.length from (congrArg (· * selectorWidth n K h)
    (selectedPrefix_end i pair)).trans len.symm,List.take_length,trialPrefix_full] at all
  simpa only [commonSelectors,packetVisits,List.filterMap_eq_flatMap_toList,List.flatMap_assoc,emit] using all

/-- Per-trial physical witnesses, including any observed packet-bank property,
glue to a single selector function on this row. Extending it to packets in
other rows uses the same valid trial ordinal, even when there are no selectors. -/
theorem exists_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (P : Packet n d blocks → Selector n K h → Prop)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)) (ok : packetTrialValid t), ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x ∧ P (packetRowEquiv i pair ⟨t,ok⟩).val x) :
    ∃ u : Packet n d blocks → Selector n K h, raw = commonSelectors u i pair ∧
      ∀ p : {p : Packet n d blocks // p.1.1 i = pair}, P p.val (u p.val) := by
  classical
  choose x hit holds using chunks
  let rank (p : Packet n d blocks) := (packetRowEquiv i (p.1.1 i)).symm ⟨p,rfl⟩
  let u (p : Packet n d blocks) := x (rank p).val (rank p).property
  have here (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
      u (packetRowEquiv i pair t).val = x t.val t.property := by
    have back : rank (packetRowEquiv i pair t).val = t := (packetRowEquiv i pair).symm_apply_apply t
    exact congrArg (fun z => x z.val z.property) back
  refine ⟨u,raw_eq_commonSelectors_of_chunks u i pair raw len (fun t ok => (hit t ok).trans
    (congrArg selectorStream (here ⟨t,ok⟩)).symm),?_⟩
  intro p
  obtain ⟨t,rfl⟩ := (packetRowEquiv i pair).surjective p
  rw [here]
  exact holds t.val t.property

/-- Accepted per-trial chunks make the literal row decoder succeed on the whole incoming prefix. -/
theorem decodeSelectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (pair : Symbols d) (raw : List Bool)
    (len : raw.length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h raw i pair t = selectorStream x) :
    (decodeSelectors n K h (packetVisits blocks i pair).length raw).isSome := by
  obtain ⟨u,rfl,_⟩ := exists_selectors_of_chunks i pair raw len (fun _ _ => True)
    (fun t ok => (chunks t ok).imp (fun _ eq => ⟨eq,trivial⟩))
  rw [commonSelectors_decode]
  rfl


/-- The native trial checks over all strict rows determine exactly one global
selector tuple, including when the declared alphabet has no strict pairs. -/
theorem unique_selectors_of_chunks {K h : ℕ} (i : Fin (n+1)) (raw : Symbols d → List Bool)
    (len : ∀ pair, (raw pair).length = 2*blocks*(d.choose 2)^n*selectorWidth n K h)
    (chunks : ∀ pair (t : Fin (packetTrials n d blocks)), packetTrialValid t → ∃ x : Selector n K h,
      selectorChunk K h (raw pair) i pair t = selectorStream x) :
    ∃! u : Packet n d blocks → Selector n K h, ∀ pair, raw pair = commonSelectors u i pair :=
  (validPrefixes_iff_existsUnique i raw).mp (fun pair => decodeSelectors_of_chunks i pair (raw pair)
    (len pair) (chunks pair))

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawPacketLoop
section
/-! # Recovering every copied selector chunk from a returning native packet scan

The induction follows the actual cursor and all its valid and skipped trials.
The shared selector prefix and all previously decoded physical packet cells
survive later writes to disjoint packet rectangles. No crossing input appears
in this induction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex
open CellDispatch Physical.VertexIndex

variable {w n d blocks b h K s : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

private theorem foreign_slot (p q : Packet n d blocks) (ne : p ≠ q) (base : ℕ)
    (j : Fin (selectorWidth n K h)) :
    let stride := bankWidth n b h K s
    let x := bankAt base stride p+j.val
    x < bankAt base stride q ∨ bankAt base stride q+stride ≤ x := by
  intro stride x
  have width : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
  have diff := (fun he => ne (packetIndex_injective he) : packetIndex p ≠ packetIndex q)
  rcases lt_or_gt_of_ne diff with lo | hi
  · have step := Nat.mul_le_mul_right stride lo
    rw [Nat.succ_mul] at step
    exact .inl (by dsimp only [x,bankAt]; have := j.isLt; omega)
  · have step := Nat.mul_le_mul_right stride hi
    rw [Nat.succ_mul] at step
    exact .inr (by dsimp only [x,bankAt]; omega)

private def Seen (i : Fin (n+1)) (p : Symbols d) (base : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool)
    (k : ℕ) (m : Memory w) : Prop :=
  ∀ t : Fin (packetTrials n d blocks), ∀ ht : packetTrialValid t, t.val < k →
    ∃ u : Selector n K h, chunks t = selectorStream u ∧
      SelectorRead.Stored (readings m) (bankAt base (bankWidth n b h K s) (packetRowEquiv i p ⟨t,ht⟩).val) u

/-- A real returning local packet loop validates every selected raw prefix chunk,
places the same selector in its packet rectangle, and consumes the whole selector
prefix. All exterior source cells and outer low registers survive. -/
theorem rawPacketLoop_return (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols d) (high : Bool)
    (base sel : ℕ) (chunks : Fin (packetTrials n d blocks) → List Bool) (orig : Bank w) (old : Memory w)
    (ready : packetReady (blocks := blocks) i pair (bankWidth n b h K s) base 0 (.ofWords orig old))
    (group : readings orig 3 = (if high then pair.val.2 else pair.val.1).val)
    (axis : readings orig 4 = i.val) (dim : readings orig 5 = n)
    (width : readings orig 8 = selectorWidth n K h) (count : readings orig 9 = Fintype.card (Selector n K h))
    (start : orig 36 = word w sel)
    (positive : 0 < bankWidth n b h K s) (keys : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w)
    (room : base+(d*d)^(n+1)*2*blocks*bankWidth n b h K s ≤ 2^w)
    (source : ∀ p : Packet n d blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt base (bankWidth n b h K s) p ∨ bankAt base (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src old
      (sel+selectedPrefix (blocks := blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) orig old es t mt) :
    (∀ j : Reg, j.val < 24 → j ≠ 18 → t j = orig j) ∧
      t 36 = word w (sel+(2*blocks*(d.choose 2)^n)*selectorWidth n K h) ∧ (∀ x ∈ src, mt x = old x) ∧
      ∀ k : Fin (packetTrials n d blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt base (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  let N := packetTrials n d blocks
  let stride := bankWidth n b h K s
  let offset (k : ℕ) := sel+selectedPrefix (blocks := blocks) i pair k*selectorWidth n K h
  let I (r : Bank w) (m : Memory w) := readings r 18 ≤ N ∧
    (∀ j : Reg, j.val < 24 → j ≠ 18 → r j = orig j) ∧ r 36 = word w (offset (readings r 18)) ∧
    (∀ x ∈ src, m x = old x) ∧ Seen (b := b) (h := h) (K := K) (s := s) i pair base chunks (readings r 18) m
  let body := Code.seq (packetCandidate n) (.seq (.ifEq 40 1 (ownedPacket n b h K s) .nop) (.binary .add 18 18 1))
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := ready
  have cap : N < 2^w := r19.symm.le.trans_lt (orig 19).isLt
  have step {r : Bank w} {m : Memory w} {gs z mz} (inv : I r m) (lt : r 18 < r 19)
      (run : Runs pub mac body r m gs z mz) : I z mz := by
    obtain ⟨_,persistent,selector,oldWords,seen⟩ := inv
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (persistent j hj hn)
    have bound : readings r 19 = N := (low _ (by decide) (by decide)).trans r19
    let k : Fin N := ⟨readings r 18,bound ▸ lt⟩
    let dest := base+trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val k.val*stride
    have space : dest+stride ≤ 2^w := by
      have hb := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair k)
      rw [Nat.succ_mul] at hb
      dsimp only [dest]
      change base+(d*d)^(n+1)*2*blocks*stride ≤ 2^w at room
      omega
    obtain ⟨_,v,mv,_,_,candidate,tail⟩ := seq_split run
    obtain ⟨_,y,my,_,_,branch,inc⟩ := seq_split tail
    have tested := (packetCandidate_run pub mac r m i pair k
      ((low _ (by decide) (by decide)).trans r0) ((low _ (by decide) (by decide)).trans r1)
      ((low _ (by decide) (by decide)).trans r2) ((low _ (by decide) (by decide)).trans r10)
      ((low _ (by decide) (by decide)).trans r11) ((low _ (by decide) (by decide)).trans r12)
      ((low _ (by decide) (by decide)).trans r13) ((low _ (by decide) (by decide)).trans r14)
      ((low _ (by decide) (by decide)).trans r15) ((low _ (by decide) (by decide)).trans r16)
      ((low _ (by decide) (by decide)).trans r17) rfl positive ((Nat.lt_add_of_pos_right positive).trans_le space)).asTest
        (packetCandidate_deterministic n)
    obtain ⟨addr,ori,_,flag,hold,same⟩ := (tested.sound candidate).2
    have keepV (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := (Fin.ext (hold j hj)).trans (persistent j hj hn)
    have srcV x hx := (Fin.ext (congrFun same x)).trans (oldWords x hx)
    have vsel := (candidate.keepsReg (packetCandidate_frame n).2.1).trans selector
    have unit : readings v 1 = 1 := (congrArg Fin.val (keepV _ (by decide) (by decide))).trans r1
    have eqFlag : v 40 = v 1 ↔ packetTrialValid k := by
      rw [Fin.ext_iff]
      change readings v 40 = readings v 1 ↔ _
      have fl : readings v 40 = if packetTrialValid k then 1 else 0 := flag
      by_cases ok : packetTrialValid k <;> simp [fl,unit,ok]
    have bump : Runs pub mac (.binary .add 18 18 1) y my [tick w] (bumpBank y 18) my := Runs.localStep _ rfl rfl
    obtain ⟨_,hz,hmz⟩ := inc.unique_of_deterministic (by decide) bump
    subst z
    subst mz
    obtain ⟨_,_,chosen⟩ := eq_split branch
    have advance (keep : ∀ j : Reg, j.val < 24 → y j = v j) :
        readings (bumpBank y 18) 18 = k.val+1 ∧
        ∀ j : Reg, j.val < 24 → j ≠ 18 → bumpBank y 18 j = orig j := by
      have h18 : readings y 18 = k.val := (congrArg Fin.val (keep 18 (by decide))).trans (hold 18 (by decide))
      have h1 : readings y 1 = 1 := (congrArg Fin.val (keep 1 (by decide))).trans unit
      refine ⟨?_,fun j hj hn => (Function.update_of_ne hn ..).trans ((keep j hj).trans (keepV j hj hn))⟩
      change ((bumpBank y 18) 18).val = k.val+1
      simp only [bumpBank,Function.update_self,Fin.val_add]
      change (y 18).val = k.val at h18
      change (y 1).val = 1 at h1
      rw [h18,h1,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt k.isLt cap)]
    by_cases ok : packetTrialValid k
    · rw [ite_eq_left (eqFlag.mpr ok)] at chosen
      let p := (packetRowEquiv i pair ⟨k,ok⟩).val
      have pr : p.1.1 i = pair := (packetRowEquiv i pair ⟨k,ok⟩).property
      have position : dest = bankAt base stride p := by dsimp only [dest,bankAt,p]; rw [trialPacketIndex_eq i pair ⟨k,ok⟩]
      have owner : OwnerInput (K := K) (h := h) p i high v := by
        refine ⟨pr ▸ (congrArg Fin.val (keepV 15 (by decide) (by decide))).trans r15,?_,?_,
          (congrArg Fin.val (keepV 4 (by decide) (by decide))).trans axis,
          (congrArg Fin.val (keepV 5 (by decide) (by decide))).trans dim,
          (congrArg Fin.val (keepV 8 (by decide) (by decide))).trans width,
          (congrArg Fin.val (keepV 9 (by decide) (by decide))).trans count⟩
        · exact ori.trans (selected_fields i pair k ok).2.2.1.symm
        · rw [groupSymbol,pr]
          exact (congrArg Fin.val (keepV 3 (by decide) (by decide))).trans group
      have wfit : selectorWidth n K h ≤ stride := by dsimp [stride,bankWidth,supplyBase]; omega
      obtain ⟨u,spelling,stored,next,keep,away⟩ := rawPacket_return src p i high (chunks k) (length k ok)
        (offset k.val) (bankAt base stride p) v mv owner vsel (position ▸ addr) keys (position ▸ space)
        ((bits k ok).congr srcV) (fun j hj he => by
          have side := source p pr _ he
          rw [length k ok] at hj
          change _ < bankAt base stride p ∨ bankAt base stride p+stride ≤ _ at side
          omega) chosen
      obtain ⟨adv,persist⟩ := advance (fun j hj => keep j (by omega))
      refine ⟨adv ▸ k.isLt,persist,?_,fun x hx => (away x (source p pr x hx)).trans (srcV x hx),?_⟩
      · change y 36 = word w (offset (readings (bumpBank y 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_left ok,Nat.succ_mul,Nat.add_assoc] using next
      · intro a ha prev
        change a.val < readings (bumpBank y 18) 18 at prev
        rw [adv] at prev
        by_cases eqn : a=k
        · subst a; exact ⟨u,spelling,stored⟩
        have lt : a.val < k.val := by have := (Fin.val_ne_of_ne eqn); omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        refine ⟨prior,word,fun j => ?_⟩
        let a' := (packetRowEquiv i pair ⟨a,ha⟩).val
        have diff : a' ≠ p := fun eqn' => eqn (congrArg Subtype.val ((packetRowEquiv i pair).injective (Subtype.ext eqn')))
        exact (congrArg Fin.val (away _ (foreign_slot a' p diff base j))).trans ((congrFun same _).trans (held j))
    · rw [ite_eq_right (eqFlag.not.mpr ok)] at chosen
      have nop : Runs pub mac .nop v mv [tick w] v mv := Runs.localStep _ rfl rfl
      obtain ⟨_,eqR,eqM⟩ := chosen.unique_of_deterministic (by decide) nop
      subst y
      subst my
      obtain ⟨adv,persist⟩ := advance (fun _ _ => rfl)
      refine ⟨adv ▸ k.isLt,persist,?_,srcV,?_⟩
      · change v 36 = word w (offset (readings (bumpBank v 18) 18))
        rw [adv]
        simpa only [offset,selectedPrefix_next,ite_eq_right ok,Nat.add_zero] using vsel
      · intro a ha prev
        change a.val < readings (bumpBank v 18) 18 at prev
        rw [adv] at prev
        have ne : a ≠ k := fun eqn => ok (eqn ▸ ha)
        have lt : a.val < k.val := by have := Fin.val_ne_of_ne ne; omega
        obtain ⟨prior,word,held⟩ := seen a ha lt
        exact ⟨prior,word,fun j => (congrFun same _).trans (held j)⟩
  have initial : I orig old := by
    refine ⟨by rw [show readings orig 18 = 0 from r18]; exact Nat.zero_le _,
      fun _ _ _ => rfl,?_,fun _ _ => rfl,?_⟩
    · simpa [offset,show readings orig 18 = 0 from r18,selectedPrefix] using start
    · intro k _ hk
      change k.val < readings orig 18 at hk
      rw [show readings orig 18 = 0 from r18] at hk
      exact (Nat.not_lt_zero _ hk).elim
  obtain ⟨result,done⟩ := path.while_invariant 18 19 body I step rfl initial
  obtain ⟨bound,keep,cursor,words,seen⟩ := result
  have end19 : (t 19).val = N := (congrArg Fin.val (keep 19 (by decide) (by decide))).trans r19
  have final : readings t 18 = N := bound.antisymm (end19.symm.le.trans (le_of_not_gt done))
  exact ⟨keep,by simpa only [offset,final,N,selectedPrefix_end] using cursor,words,fun k hk => seen k hk (final ▸ k.isLt)⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedRawPacketStage
section
/-! # Raw selector observations from the actual packet-stage entry frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open _root_.OAI.Computability.BorderVNP.Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned OwnedVertex

variable {w n b h K s : ℕ}

/-- The real setup and the returning packet scan reveal each native selector
chunk. The observations do not presuppose any selector tuple. -/
theorem rawPacketStage_chunks (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (chunks : Fin (packetTrials n l.d l.blocks) → List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (length : ∀ t, packetTrialValid t → (chunks t).length = selectorWidth n K h)
    (bits : ∀ t, packetTrialValid t → Resident src m
      (sel+selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h) (chunks t))
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+(2*l.blocks*(l.d.choose 2)^n)*selectorWidth n K h) ∧
      (∀ x ∈ src, mt x = m x) ∧
      ∀ k : Fin (packetTrials n l.d l.blocks), ∀ hk : packetTrialValid k,
        ∃ u : Selector n K h, chunks k = selectorStream u ∧ SelectorRead.Stored (readings mt)
          (bankAt l.bank (bankWidth n b h K s) (packetRowEquiv i pair ⟨k,hk⟩).val) u := by
  obtain ⟨v,mv,_,_,_,setup,scan⟩ := Runs.seq_iff.mp path
  have count : Fintype.card (Selector n K h) < 2^w := (le_max_left ..).trans_lt fit.keys
  have width : selectorWidth n K h < 2^w := (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)).trans_lt count
  have first := (OwnedRowSetup.packet_run pub mac r m l i pair b h K s loaded fit.layout
    fit.trials width count fit.stride entry.zero entry.one entry.axis entry.left entry.right).asTest
    (OwnedRowSetup.packet_deterministic ..)
  obtain ⟨ready,dim,bitsAt,countAt,keep,mem⟩ := (first.sound setup).2
  have hm : mv = m := funext fun j => Fin.ext (congrFun mem j)
  subst mv
  obtain ⟨low,rest⟩ := rawPacketLoop_return src i pair high l.bank sel chunks v m ready
    ((keep 3 (by decide)).trans group) ((keep 4 (by decide)).trans entry.axis) dim bitsAt countAt
    ((Fin.ext (keep 36 (by decide))).trans start) fit.positive fit.keys fit.bank source length bits scan
  exact ⟨keeps_setup_loop keep low,rest⟩

/-- The raw selector prefix at the directed physical address is the exact encoding
of a recovered packet tuple on this row. This follows from an arbitrary returning
packet stage even if its declared crossing length or crossing words are wrong. -/
theorem rawPacketStage_return (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (src : Set ℕ) (i : Fin (n+1)) (pair : Symbols l.d) (high : Bool)
    (sel : ℕ) (raw : List Bool) (r : Bank w) (m : Memory w)
    (entry : Entry i pair.val.1 pair.val.2 r) (group : readings r 3 = (if high then pair.val.2 else pair.val.1).val)
    (start : r 36 = word w sel) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : PacketRoom l w n b h K s (pub 0).val)
    (source : ∀ p : Packet n l.d l.blocks, p.1.1 i = pair → ∀ x ∈ src,
      x < bankAt l.bank (bankWidth n b h K s) p ∨ bankAt l.bank (bankWidth n b h K s) p+bankWidth n b h K s ≤ x)
    (len : raw.length = 2*l.blocks*(l.d.choose 2)^n*selectorWidth n K h) (bits : Resident src m sel raw)
    {es t mt} (path : Runs pub mac (packetStage n b h K s) r m es t mt) :
    Keeps r t ∧ t 36 = word w (sel+raw.length) ∧ (∀ x ∈ src, mt x = m x) ∧
      ∃ S : Packet n l.d l.blocks → Selector n K h, raw = commonSelectors S i pair ∧
        ∀ p : Packet n l.d l.blocks, p.1.1 i = pair →
          SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) (S p) := by
  let offset (t : Fin (packetTrials n l.d l.blocks)) := selectedPrefix (blocks := l.blocks) i pair t.val*selectorWidth n K h
  have size := selectorChunk_fits K h raw i pair len
  obtain ⟨control,endSel,keep,checked⟩ := rawPacketStage_chunks pub mac l src i pair high sel
    (selectorChunk K h raw i pair) r m entry group start loaded fit source
    (fun t ht => rawChunk_length raw (offset t) _ (size t ht))
    (fun t ht => bits.chunk (offset t) _ ((Nat.le_add_right ..).trans (size t ht))) path
  obtain ⟨S,encoded,stored⟩ := exists_selectors_of_chunks i pair raw len
    (fun p u => SelectorRead.Stored (readings mt) (bankAt l.bank (bankWidth n b h K s) p) u) checked
  exact ⟨control,len.symm ▸ endSel,keep,S,encoded,fun p hp => stored ⟨p,hp⟩⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI
end
end
end

