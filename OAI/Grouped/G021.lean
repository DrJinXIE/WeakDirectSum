module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G016
public import OAI.Grouped.G009
public import OAI.Compact.P032
public import OAI.Compact.P044
public import OAI.Compact.P051
public import OAI.Grouped.G011
public import OAI.Compact.P015
public import OAI.Grouped.G019
public import OAI.Grouped.G014
public import OAI.Grouped.G020
public import OAI.Grouped.G013
public import OAI.Grouped.G006
public import OAI.Grouped.G010
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.Grouped.G002
public import OAI.Fused.B0021
public import Mathlib.Data.List.SplitLengths
public import OAI.Fused.B0076x4
public import OAI.Grouped.G004

@[expose] public section

-- CLEAN MODULE OAI.Fused.B0268x0
section


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeAssignment
section
/-! # The finite native group assignment pass of Section 8.2

The native pass scans the current team totals, records the selected team and
increments its scaled weight. Its work is linear in the number of groups
times the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit one owner and its increased load, then advance the group cursor. -/
def commitGroup : Code := .block [
  .binary .add 14 5 8, .load 15 14, .binary .add 16 11 15,
  .binary .add 17 7 8, .store 17 10, .binary .add 18 6 10, .store 18 16,
  .binary .add 8 8 1]

/-- Process all groups in numeric symbol order. -/
def assignmentLoop : Code := .seq (.copy 8 0) (.whileLt 8 4 (teamMinimum.seq commitGroup))

/-- Section 8.2's native frame read, team initialization, and group traversal. -/
def assignGroupsNative : Code := loadTeamLayout.seq (clearTotals.seq assignmentLoop)

/-- Total tick bound, including the setup and both terminating guards. -/
def assignmentTicks (l : Layout) : ℕ :=
  loadTeamLayout.slots + (4*(l.r+1)+2 + (l.groups*(12*(l.r+1)+9)+2))

private theorem run_commitGroup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (hk : k < l.groups)
    (al : l.Allocated w) (hr : l.Ready (.ofWords s m)) (t : Tables l ws orig k (readings m))
    (h8 : readings s 8 = k) (h10 : readings s 10 = (owner l.r ws k).val)
    (h11 : readings s 11 = loads l.r ws k (owner l.r ws k))
    (hw : orig (l.weights+k) = ws k) (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros commitGroup s m 8 (fun z =>
      l.Ready z ∧ z.reg 8 = k+1 ∧ Tables l ws orig (k+1) z.mem) := by
  let z := NatState.ofWords s m
  let j := owner l.r ws k
  have h1 : z.reg 1 = 1 := hr.oneReg
  have h5 : z.reg 5 = l.weights := hr.weightBase
  have h6 : z.reg 6 = l.totals := hr.totalBase
  have h7 : z.reg 7 = l.owners := hr.ownerBase
  change z.reg 8 = k at h8
  change z.reg 10 = j.val at h10
  change z.reg 11 = loads l.r ws k j at h11
  have hread : z.mem (l.weights+k) = ws k :=
    (t.other _ (al.weightsTotals k hk) (al.weightsOwners k hk)).trans hw
  have hweight := al.weightsFit k hk
  have howner := al.ownersFit k hk
  have htotal := al.totalsFit j
  have inc : k+1 < 2^w := Nat.lt_of_le_of_lt hk (hr.groupCount ▸ (s 4).isLt)
  have hsum' : loads l.r ws k j + ws k < 2^w := by
    apply lt_of_le_of_lt _ hsum
    apply (Nat.add_le_add_right (loads_le _ _ _ _) _).trans
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have safe : commitGroup.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,h1,h5,h6,h7,h8,h10,h11,hread,
      inc,hweight,howner,htotal,hsum']
  apply (commitGroup.runFixed pub macros s m safe).mono (by decide)
  rintro y rfl
  refine ⟨hr.congr (fun a ha => commitGroup.fixedEval_protected _ _ (by decide) a ha), ?_, ?_⟩
  · change (commitGroup.fixedEval _ z).reg 8 = k+1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h1,h8]
  · change Tables l ws orig (k+1) (commitGroup.fixedEval _ z).mem
    convert t.commit al hk using 1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h5,h6,h7,h8,h10,h11,hread,commitWords,j]
    rfl

/-- The loop consumes a linearly bounded minimum scan per group and returns all
actual owners and loads while preserving every other word. -/
theorem run_assignmentLoop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) (initial : Tables l ws orig 0 (readings m))
    (hw : ∀ i < l.groups, orig (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignmentLoop s m (l.groups*(12*(l.r+1)+9)+2)
      (fun z => l.Ready z ∧ Tables l ws orig l.groups z.mem) := by
  let b := teamMinimum.seq commitGroup
  let cost := 12*(l.r+1)+8
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 8 = i ∧ Tables l ws orig i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 8 = i ∧ z.reg 4 = l.groups :=
    ⟨h.2.1,h.1.groupCount⟩
  have step (i : ℕ) (hi : i < l.groups) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu cost (P (i+1)) := by
    have run := run_teamMinimum pub macros u mu l.totals (loads l.r ws i)
      h.1.zeroReg h.1.oneReg h.1.teamCount h.1.totalBase h.2.2.totals al.totalsFit
    apply run.seq
    rintro v mv ⟨hp,hm,h10,h11⟩
    change readings mv = readings mu at hm
    exact run_commitGroup pub macros v mv l ws orig i hi al (h.1.congr fun a ha =>
      hp a (by omega)) (by rw [hm]; exact h.2.2) ((hp 8 (by decide)).trans h.2.1)
      h10 h11 (hw i hi) hsum
  have run := ((Code.copy 8 0).runFixed pub macros s m trivial).seq (b := .whileLt 8 4 b)
    (t := (l.groups-0)*(cost+1)+1) (Q := P l.groups) (fun u mu hu =>
    run_counted_loop pub macros 8 4 b l.groups cost P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj), ?_, initial⟩
      simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg))
  exact run.mono (by
    change 1+(l.groups-0)*(12*(l.r+1)+8+1)+1 ≤ _
    rw [Nat.sub_zero, show 12*(l.r+1)+8+1 = 12*(l.r+1)+9 by omega]
    omega)
    fun _ h => ⟨h.1,h.2.2⟩

/-- The full native program from a physical input frame. It implements the public
group assignment for every admissible word array, including an empty group list. -/
theorem run_assignGroupsNative {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (fit : readings pub 0+77 < 2^w) (frame : l.Frame (readings pub 0) (readings m))
    (hw : ∀ i < l.groups, readings m (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignGroupsNative s m (assignmentTicks l)
      (fun z => l.Ready z ∧ Tables l ws (readings m) l.groups z.mem) := by
  apply (run_loadTeamLayout pub macros s m l fit frame).seq
  rintro u mu ⟨hr,hm⟩
  apply (run_clearTotals pub macros u mu l ws al hr).seq
  rintro v mv ⟨hr',ht⟩
  change readings mu = readings m at hm
  rw [hm] at ht
  exact run_assignmentLoop pub macros v mv l ws (readings m) al hr' ht hw hsum

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeBudget
section
/-! # The paper's joint-weight bound on native team totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Every team total actually written by the public pass, measured in the paper's
units, is at most the mean weight plus the largest permitted group weight. -/
theorem Tables.team_weight_le {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ i < l.groups, unscale (ws i) ≤ M) (j : Fin (l.r+1)) :
    unscale (mem (l.totals+j.val)) ≤
      ((List.range l.groups).map (fun i => unscale (ws i))).sum/(l.r+1)+M := by
  rw [t.totals, congrFun (loads_unscale l.r ws l.groups) j]
  apply assigned_weight_le _ M hM
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact ⟨by unfold unscale; positivity, hw i (List.mem_range.mp hi)⟩

/-- The owner stored for group `i` minimizes the current rational joint load, with
the paper's numerical tie rule. -/
theorem Tables.owner_eq_rational {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) {i : ℕ} (hi : i < l.groups) :
    mem (l.owners+i) = (firstMinimum (assignGroups
      ((List.range i).map (fun k => unscale (ws k))) (fun _ : Fin (l.r+1) => 0))).val := by
  rw [t.owners i hi, ← loads_unscale l.r ws i, firstMinimum_unscale]
  rfl

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightLayout
section
/-! # Inputs and exact prefix weights of the group histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Public word addresses and dimensions for constructing the group-weight vector. -/
structure Layout where
  /-- Native frame base and declaration-header base. -/
  frame : ℕ
  /-- Base of the secondary declaration header. -/
  header : ℕ
  /-- Alphabet of symbols, number of cube axes and selected axis. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- Selected grouping coordinate. -/
  axis : ℕ
  /-- Crossing matrix base, fixed off-diagonal selector length and output weight array. -/
  rows : ℕ
  /-- Fixed number of selector bits in each strict symbol row. -/
  selectors : ℕ
  /-- Base of the output group-weight array. -/
  weights : ℕ
  /-- Count of packed cells, their labels and their incoming data totals. -/
  cells : ℕ
  /-- Base of the packed-cell product-label array. -/
  labels : ℕ
  /-- Base of the incoming bit widths per cell. -/
  demands : ℕ
  /-- Public table of alphabet powers and number of product labels. -/
  powers : ℕ
  /-- Number of product labels. -/
  alphabet : ℕ
  /-- Number of wires per packet block and number of blocks per ordered label pair. -/
  blockWidth : ℕ
  /-- Number of packet blocks per ordered pair of product labels. -/
  blocks : ℕ

/-- Place value of the grouping coordinate in the little-endian label code. -/
def Layout.place (l : Layout) := l.groups^l.axis

/-- Raw charge for one symbol, obtained by inclusion and exclusion of the two ends. -/
def Layout.raw (l : Layout) :=
  l.blocks*l.blockWidth*(l.alphabet/l.groups)*(2*l.alphabet-l.alphabet/l.groups)

/-- Row location of an unordered symbol pair in the declared square matrix. -/
def Layout.rowAddr (l : Layout) (s t : ℕ) :=
  l.rows + ((min s t)*l.groups + max s t)*l.axes + l.axis

/-- Numeric grouping symbol of a packed cell. -/
def Layout.symbol (l : Layout) (orig : ℕ → ℕ) (c : ℕ) :=
  orig (l.labels+c) / l.place % l.groups

/-- Contribution to group `s` from one ordered pair of symbols.
The two orders count incidence separately at the two ends. -/
def Layout.rowCharge (l : Layout) (orig : ℕ → ℕ) (q s : ℕ) :=
  if q/l.groups = s ∧ s ≠ q%l.groups then orig (l.rowAddr s (q%l.groups)) + l.selectors else 0

/-- Incoming bits at a cell are charged once to its receiving group. -/
def Layout.dataCharge (l : Layout) (orig : ℕ → ℕ) (c s : ℕ) :=
  if l.symbol orig c = s then orig (l.demands+c) else 0

/-- Shared width incident to a symbol after the first `k` ordered-pair reads. -/
def Layout.sharedTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ q ∈ Finset.range k, l.rowCharge orig q s

/-- Delivery width after the first `k` packed-cell reads. -/
def Layout.dataTotal (l : Layout) (orig : ℕ → ℕ) (k s : ℕ) :=
  ∑ c ∈ Finset.range k, l.dataCharge orig c s

/-- Exact value to store at group `s`. -/
def Layout.weight (l : Layout) (orig : ℕ → ℕ) (s : ℕ) :=
  TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig l.cells s) l.raw

/-- Initialization, incident declaration reads and incoming data reads. -/
inductive Phase | init | shared | data
  deriving DecidableEq

/-- Each square-matrix read or packed-cell read occurs only once in its pass. -/
def Phase.count (p : Phase) (l : Layout) := match p with
  | .init => l.groups | .shared => l.groups*l.groups | .data => l.cells

/-- Exact weight after a prefix of a pass. -/
def Phase.value (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i s : ℕ) := match p with
  | .init => if s < i then l.raw else orig (l.weights+s)
  | .shared => TeamNative.scaledWeight (l.sharedTotal orig i s) 0 l.raw
  | .data => TeamNative.scaledWeight (l.sharedTotal orig (l.groups*l.groups) s) (l.dataTotal orig i s) l.raw

/-- Exact prefix contents of every output word, with all other addresses preserved. -/
structure Image (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- Output words, including unprocessed slots in the initialization pass. -/
  weights : ∀ s < l.groups, mem (l.weights+s) = p.value l orig i s
  /-- The program only writes the group-weight interval. -/
  outside : ∀ a, (∀ s < l.groups, a ≠ l.weights+s) → mem a = orig a

/-- Expected stable values loaded by the physical setup. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1000000 | 3 => l.groups | 4 => l.axes
  | 5 => l.axis | 6 => l.rows | 7 => l.selectors | 8 => l.weights
  | 9 => l.cells | 10 => l.labels | 11 => l.demands | 12 => l.place
  | 13 => l.raw | 14 => l.groups*l.groups | _ => 0

/-- Stable register prefix for the three scans. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val < 15 → z.reg j = l.param j.val

/-- All addresses actually touched during the public scans fit their word and the
input cells stay disjoint from the output interval. -/
structure Layout.Fits (l : Layout) (w : ℕ) (orig : ℕ → ℕ) : Prop where
  positive : 0 < l.groups
  square : l.groups*l.groups < 2^w
  weights : ∀ s < l.groups, l.weights+s < 2^w
  rows : ∀ s < l.groups, ∀ t < l.groups, l.rowAddr s t < 2^w
  labels : ∀ c < l.cells, l.labels+c < 2^w
  demands : ∀ c < l.cells, l.demands+c < 2^w
  rowSep : ∀ s < l.groups, ∀ t < l.groups, ∀ u < l.groups, l.rowAddr s t ≠ l.weights+u
  labelSep : ∀ c < l.cells, ∀ u < l.groups, l.labels+c ≠ l.weights+u
  dataSep : ∀ c < l.cells, ∀ u < l.groups, l.demands+c ≠ l.weights+u
  /-- Only the final nonnegative weight needs a separate volume bound. -/
  weightsFit : ∀ s < l.groups, l.weight orig s < 2^w

/-- Prefixes of a nonnegative histogram are bounded by the final group word. -/
theorem value_le_weight {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hp : p ≠ .init)
    (i s : ℕ) (hi : i ≤ p.count l) : p.value l orig i s ≤ l.weight orig s := by
  have hs {i j : ℕ} (h : i ≤ j) : l.sharedTotal orig i s ≤ l.sharedTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hd {i j : ℕ} (h : i ≤ j) : l.dataTotal orig i s ≤ l.dataTotal orig j s :=
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  cases p with
  | init => contradiction
  | shared =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add (hs hi) (Nat.zero_le _)
  | data =>
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    exact Nat.add_le_add_left (hd hi) _

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightImage
section
/-! # Exact memory image of the sparse histogram updates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

/-- Target symbol and additive increment of one public row. -/
def Phase.target (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => i | .shared => i/l.groups | .data => l.symbol orig i

/-- Joint-weight increment for a declaration or incoming-cell descriptor. -/
def Phase.delta (p : Phase) (l : Layout) (orig : ℕ → ℕ) (i : ℕ) := match p with
  | .init => 0
  | .shared => 1000000*l.rowCharge orig i (i/l.groups)
  | .data => 1000000*orig (l.demands+i)

/-- Store the initial raw charge or add the incident contribution to its actual symbol. -/
def Phase.step (p : Phase) (l : Layout) (orig mem : ℕ → ℕ) (i : ℕ) :=
  let addr := l.weights + p.target l orig i
  Function.update mem addr (if p = .init then l.raw else mem addr+p.delta l orig i)

/-- Every target belongs to the actual alphabet. -/
theorem Phase.target_lt {l : Layout} {orig : ℕ → ℕ} (p : Phase) (hd : 0 < l.groups)
    {i : ℕ} (hi : i < p.count l) : p.target l orig i < l.groups := by
  cases p with
  | init => exact hi
  | shared => exact (Nat.div_lt_iff_lt_mul hd).2 hi
  | data => exact Nat.mod_lt _ hd

private theorem charge_target (p : Phase) (hp : p ≠ .init) (l : Layout)
    (orig : ℕ → ℕ) (i : ℕ) :
    p.value l orig (i+1) (p.target l orig i) =
      p.value l orig i (p.target l orig i) + p.delta l orig i := by
  cases p with
  | init => contradiction
  | shared =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.sharedTotal,
      Finset.sum_range_succ,Nat.mul_add]
    omega
  | data =>
    simp [Phase.value,Phase.target,Phase.delta,TeamNative.scaledWeight,Layout.dataTotal,
      Layout.dataCharge,Finset.sum_range_succ,Nat.mul_add]
    omega

/-- A total-word bound controls every intermediate additive update of the RAM pass. -/
theorem Image.incrementFits {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i w : ℕ}
    (h : Image p l orig mem i) (f : l.Fits w orig) (hp : p ≠ .init) (hi : i < p.count l) :
    mem (l.weights+p.target l orig i)+p.delta l orig i < 2^w := by
  have ht := p.target_lt (orig := orig) f.positive hi
  rw [h.weights _ ht, ← charge_target p hp]
  exact (value_le_weight p hp _ _ hi).trans_lt (f.weightsFit _ ht)

/-- A single concrete store moves the exact histogram image to its next prefix. -/
theorem Image.advance {p : Phase} {l : Layout} {orig mem : ℕ → ℕ} {i : ℕ}
    (h : Image p l orig mem i) (hd : 0 < l.groups) (hi : i < p.count l) :
    Image p l orig (p.step l orig mem i) (i+1) := by
  have ht := p.target_lt (orig := orig) hd hi
  constructor
  · intro s hs
    by_cases he : s = p.target l orig i
    · subst s
      rw [Phase.step, Function.update_self]
      by_cases hp : p = .init
      · subst p
        simp [Phase.value,Phase.target]
      · rw [ite_eq_right hp, h.weights _ ht, ← charge_target p hp]
    · rw [Phase.step, Function.update_of_ne (show l.weights+s ≠ l.weights+p.target l orig i by omega),
        h.weights _ hs]
      cases p with
      | init =>
        change s ≠ i at he
        simp [Phase.value, show s < i+1 ↔ s < i by omega]
      | shared =>
        change s ≠ i/l.groups at he
        simp [Phase.value,Layout.sharedTotal,Finset.sum_range_succ,Layout.rowCharge,Ne.symm he]
      | data =>
        change s ≠ l.symbol orig i at he
        simp [Phase.value,Layout.dataTotal,Finset.sum_range_succ,Layout.dataCharge,Ne.symm he]
  · intro a ha
    rw [Phase.step,Function.update_of_ne (ha _ ht)]
    exact h.outside a ha

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightSemantic
section
/-! # Physical meaning of the native group-weight histogram

The native pass reads the crossing and selector lengths of every incident shared
list. A packed cell contributes its incoming data to its grouping symbol. The
raw term counts all original padded wires in packets and singletons meeting that
symbol, including the wires pinned to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA.CubeLengths Finset

variable {l : Layout} {mem : ℕ → ℕ} {n blocks K h : ℕ}

/-- Public dimensions and table contents consumed by the three weight scans. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (blocks b K h : ℕ)
    (D : LengthDeclaration n l.groups) (label : Fin l.cells → Label (n+1) l.groups)
    {A : Type*} [Fintype A] (recv : A → Fin l.cells) (w : A → ℕ) : Prop where
  /-- Number of cube coordinates and the ordinal selected in the declaration. -/
  axes : l.axes = n+1
  axis : l.axis = D.1.val
  /-- The same crossing table as the physical length checks. -/
  rows : StoredRows mem l.rows D.2
  /-- Header length of the fixed-format selectors in one strict row. -/
  selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
    VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h
  /-- Public padding dimensions. -/
  alphabet : l.alphabet = l.groups^(n+1)
  blockCount : l.blocks = blocks
  blockWidth : l.blockWidth = h*b
  /-- The actual little-endian product label of each packed cell. -/
  labels : ∀ c, mem (l.labels+c.val) = (finFunctionFinEquiv (label c)).val
  /-- Every incoming delivery contributes its actual width at its receiving cell. -/
  demands : ∀ c : Fin l.cells, mem (l.demands+c.val) = ∑ a, if recv a = c then w a else 0

variable {A : Type*} [Fintype A] {b : ℕ} {D : LengthDeclaration n l.groups}
variable {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {w : A → ℕ}
variable (image : PhysicalImage l mem blocks b K h D label recv w)
include image

private theorem row_word (s t : Fin l.groups) :
    mem (l.rowAddr s.val t.val) = D.2 (Sym2.mk s t) D.1 := by
  by_cases he : s ≤ t
  · have eq := image.rows s t D.1
    rw [entryOrder_val,ite_eq_left he] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_left (show s.val ≤ t.val from he),max_eq_right (show s.val ≤ t.val from he)] using eq
  · have hle := le_of_not_ge he
    have eq := image.rows t s D.1
    rw [entryOrder_val,ite_eq_left hle] at eq
    simpa only [Layout.rowAddr,Nat.add_assoc,image.axes,image.axis,min_eq_right (show t.val ≤ s.val from hle),max_eq_left (show t.val ≤ s.val from hle),
      (show Sym2.mk t s = Sym2.mk s t from Sym2.eq_swap)] using eq

private theorem selector_word (s t : Fin l.groups) (hne : s ≠ t) :
    l.selectors = rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s t) := by
  rw [image.selectors]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (Owned.strict_rowSelectorBits K h D.1 ⟨(s,t),hlt⟩).symm
  · rw [(show Sym2.mk s t = Sym2.mk t s from Sym2.eq_swap)]
    exact (Owned.strict_rowSelectorBits K h D.1 ⟨(t,s),hgt⟩).symm

/-- All ordered row reads directed into one symbol give exactly the incident lists. -/
theorem PhysicalImage.shared_eq (s : Fin l.groups) :
    l.sharedTotal mem (l.groups*l.groups) s.val = incidentWidth blocks K h D s := by
  let value := fun p : Fin l.groups × Fin l.groups => if p.1 = s ∧ s ≠ p.2 then
    D.2 (Sym2.mk s p.2) D.1 + rowSelectorBits n l.groups blocks K h D.1 (Sym2.mk s p.2) else 0
  have read (q : Fin (l.groups*l.groups)) :
      l.rowCharge mem q.val s.val = value (finProdFinEquiv.symm q) := by
    let p : Fin l.groups × Fin l.groups := finProdFinEquiv.symm q
    have hf : p.1.val = q.val / l.groups := rfl
    have hs : p.2.val = q.val % l.groups := rfl
    change _ = value p
    simp only [Layout.rowCharge,← hf,← hs,ne_eq,Fin.val_inj,value]
    split
    · exact congrArg₂ Nat.add (row_word image s p.2) (selector_word image s p.2 ‹_ ∧ _›.2)
    · rfl
  calc
    l.sharedTotal mem (l.groups*l.groups) s.val = ∑ q : Fin (l.groups*l.groups), l.rowCharge mem q.val s.val :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ p, value p := Fintype.sum_equiv finProdFinEquiv.symm _ _ read
    _ = incidentWidth blocks K h D s := by
      rw [Fintype.sum_prod_type, Fintype.sum_eq_single s]
      · apply sum_congr rfl
        intro t _
        by_cases hst : s = t <;> simp [value,hst]
      · intro t ht
        simp [value,ht]

/-- The native division and remainder read the chosen coordinate of the actual label. -/
theorem PhysicalImage.symbol_eq (c : Fin l.cells) :
    l.symbol mem c.val = (label c D.1).val := by
  rw [Layout.symbol,image.labels,Layout.place,image.axis]
  exact congrArg (fun f : Label (n+1) l.groups => (f D.1).val)
    (finFunctionFinEquiv.symm_apply_apply (label c))

/-- All cell-demand reads for a group count exactly the bits delivered to it. -/
theorem PhysicalImage.data_eq (s : Fin l.groups) :
    l.dataTotal mem l.cells s.val = incomingWidth label recv w D.1 s := by
  change (∑ c ∈ range l.cells, l.dataCharge mem c s.val) = _
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Layout.dataCharge,image.symbol_eq,Fin.val_inj,image.demands]
  have summands (c : Fin l.cells) :
      (if label c D.1 = s then ∑ a, if recv a = c then w a else 0 else 0) =
        ∑ a, if recv a = c then (if label (recv a) D.1 = s then w a else 0) else 0 := by
    by_cases hc : label c D.1 = s
    · rw [ite_eq_left hc]
      apply sum_congr rfl
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
    · rw [ite_eq_right hc]
      symm
      apply sum_eq_zero
      intro a _
      by_cases ha : recv a = c <;> simp [ha,hc]
  simp_rw [summands]
  rw [sum_comm]
  simp [incomingWidth]

/-- Closed header arithmetic counts the actual padded wires touching the symbol. -/
theorem PhysicalImage.raw_eq (s : Fin l.groups) :
    l.raw = groupRaw (blocks*(h*b)) D.1 s := by
  have hd : 0 < l.groups := Nat.zero_lt_of_lt s.isLt
  have cancel : l.groups^(n+1)/l.groups = l.groups^n := by
    rw [pow_succ, Nat.mul_div_cancel _ hd]
  rw [Layout.raw,image.alphabet,image.blockCount,image.blockWidth,cancel,groupRaw_eq]

/-- The millionfold native weight equals the paper's three actual costs. -/
theorem PhysicalImage.weight_eq (s : Fin l.groups) :
    l.weight mem s.val = TeamNative.scaledWeight (incidentWidth blocks K h D s)
      (incomingWidth label recv w D.1 s) (groupRaw (blocks*(h*b)) D.1 s) := by
  rw [Layout.weight,image.shared_eq,image.data_eq,image.raw_eq s]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightRead
section
/-! # Native reads of a declared shared row or receiving-cell demand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Look up a strict pair in its sorted declaration row and add the fixed selector prefix. -/
def sharedWidth : Code := .block [
  .ifLt 21 22 (.block [.binary .mul 23 21 3,.binary .add 23 23 22])
    (.block [.binary .mul 23 22 3,.binary .add 23 23 21]),
  .binary .mul 23 23 4,.binary .add 23 6 23,.binary .add 23 23 5,
  .load 26 23,.binary .add 26 26 7]

/-- Read the target group into register 21 and the unscaled increment into 26. -/
def Phase.readRow : Phase → Code
  | .init => .nop
  | .shared => .block [.binary .div 21 20 3,.binary .mod 22 20 3,
      .ifEq 21 22 (.copy 26 0) sharedWidth]
  | .data => .block [.binary .add 22 10 20,.load 21 22,.binary .div 21 21 12,
      .binary .mod 21 21 3,.binary .add 22 11 20,.load 26 22]

private theorem pairKey_lt {d s t : ℕ} (hs : s < d) (ht : t < d) :
    s*d+t < d*d := calc
  _ < s*d+d := Nat.add_lt_add_left ht _
  _ = (s+1)*d := (Nat.succ_mul _ _).symm
  _ ≤ d*d := Nat.mul_le_mul_right _ hs

private theorem sharedWidth_run {l : Layout} {orig : ℕ → ℕ} {w : ℕ} (pub : Arg → ℕ)
    (z : NatState) (ready : l.Ready z) (fit : l.Fits w orig) {s t : ℕ} (hs : s < l.groups)
    (ht : t < l.groups) (h21 : z.reg 21 = s) (h22 : z.reg 22 = t)
    (he : z.mem (l.rowAddr s t) = orig (l.rowAddr s t))
    (hwidth : orig (l.rowAddr s t)+l.selectors < 2^w) :
    sharedWidth.fixedSafe w pub z ∧
      (sharedWidth.fixedEval pub z).reg 26 = orig (l.rowAddr s t)+l.selectors ∧
      (sharedWidth.fixedEval pub z).reg 21 = s ∧ (sharedWidth.fixedEval pub z).mem = z.mem := by
  have h3 : z.reg 3 = l.groups := ready 3 (by decide)
  have h4 : z.reg 4 = l.axes := ready 4 (by decide)
  have h5 : z.reg 5 = l.axis := ready 5 (by decide)
  have h6 : z.reg 6 = l.rows := ready 6 (by decide)
  have h7 : z.reg 7 = l.selectors := ready 7 (by decide)
  have ha := fit.rows s hs t ht
  have sq := fit.square
  by_cases hst : s < t
  · have key := pairKey_lt hs ht
    simp only [Layout.rowAddr,min_eq_left hst.le,max_eq_right hst.le] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega
  · have key := pairKey_lt ht hs
    have hts := le_of_not_gt hst
    simp only [Layout.rowAddr,min_eq_right hts,max_eq_left hts] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega

/-- With the actual memory image, every word operation in the physical read fits
and the target and charge coincide with the semantic histogram update. -/
theorem Phase.readRow_sound (p : Phase) (hp : p ≠ .init) {w : ℕ} (pub : Arg → ℕ)
    (l : Layout) (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    p.readRow.fixedSafe w pub z ∧
      (p.readRow.fixedEval pub z).reg 21 = p.target l orig i ∧
      1000000*(p.readRow.fixedEval pub z).reg 26 = p.delta l orig i ∧
      (p.readRow.fixedEval pub z).mem = z.mem := by
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have hd := fit.positive
  cases p with
  | init => contradiction
  | data =>
    have r10 : z.reg 10 = l.labels := ready 10 (by decide)
    have r11 : z.reg 11 = l.demands := ready 11 (by decide)
    have r12 : z.reg 12 = l.place := ready 12 (by decide)
    have hplace : 0 < l.place := pow_pos hd _
    have hl := im.outside _ (fit.labelSep i hi)
    have hw := im.outside _ (fit.dataSep i hi)
    simp (config := {decide := true}) [Phase.readRow,Phase.target,Phase.delta,Layout.symbol,
      Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      r3,r10,r11,r12,hc,hd,hplace,hl,hw,fit.labels i hi,fit.demands i hi]
  | shared =>
    let s := i/l.groups
    let t := i%l.groups
    have hs : s < l.groups := (Nat.div_lt_iff_lt_mul hd).2 hi
    have ht : t < l.groups := Nat.mod_lt _ hd
    let before := Code.block [.binary .div 21 20 3,.binary .mod 22 20 3]
    let mid := before.fixedEval pub z
    have mid21 : mid.reg 21 = s := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,s]
    have mid22 : mid.reg 22 = t := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,t]
    have midready : l.Ready mid := fun a ha =>
      (before.fixedEval_protected _ _ (by decide) a ha).trans (ready a ha)
    have beforeSafe : before.fixedSafe w pub z := by
      simp (config := {decide := true}) [before,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOpFits,r3,hd]
    have he := im.outside _ (fit.rowSep s hs t ht)
    have hm : mid.mem = z.mem := rfl
    by_cases hs' : s = t
    · have r0 : mid.reg 0 = 0 := midready 0 (by decide)
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      exact ⟨⟨beforeSafe.1,beforeSafe.2,by simp [Code.fixedSafe,Code.safeReadOnly,mid21,mid22,hs']⟩,
        by simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,mid21,mid22,hs'],
        by simp [Code.fixedEval,Code.evalNat,mid21,mid22,hs',r0,Phase.delta,Layout.rowCharge,
          show i/l.groups = i%l.groups from hs'],
        by simp [Code.fixedEval,mid21,mid22,hs',hm]⟩
    · have hwidth : orig (l.rowAddr s t)+l.selectors < 2^w := by
        have inc := im.incrementFits fit (by decide) hi
        change _ + 1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0) < _ at inc
        rw [ite_eq_left ⟨rfl,hs'⟩] at inc
        omega
      obtain ⟨safe,width,target,mem⟩ := sharedWidth_run pub mid midready fit hs ht mid21 mid22
        (hm ▸ he) hwidth
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      refine ⟨⟨beforeSafe.1,beforeSafe.2,?_⟩,?_,?_,?_⟩ <;>
        simp only [Code.fixedSafe,Code.fixedEval,mid21,mid22,ite_eq_right hs']
      · exact safe
      · exact target
      · change 1000000*(sharedWidth.fixedEval pub mid).reg 26 =
          1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0)
        rw [width,ite_eq_left ⟨rfl,hs'⟩]
      · exact mem.trans hm

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupWeightPass
section
/-! # Counted native loops constructing the joint group weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize one word of the histogram. -/
def initWeight : Code := .block [.binary .add 27 8 20,.store 27 13]

/-- Scale the read width by a million and add it to its symbol's physical word. -/
def addWeight : Code := .block [.binary .mul 26 2 26,.binary .add 27 8 21,
  .load 28 27,.binary .add 28 28 26,.store 27 28]

/-- One output update and cursor advance in a public pass. -/
def Phase.body (p : Phase) : Code := .seq (if p = .init then initWeight else p.readRow.seq addWeight)
    (.binary .add 20 20 1)

/-- Register containing the actual length of a pass. -/
def Phase.boundReg : Phase → Reg | .init => 3 | .shared => 14 | .data => 9

/-- Native scan of a single input interval. -/
def Phase.scan (p : Phase) : Code := .seq (.copy 20 0) (.whileLt 20 p.boundReg p.body)

/-- Exact instruction allowance including both loop boundary guards. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.body.slots+1)+2

/-- The three pass loops read the shape registers left by the setup. -/
theorem Phase.bound {l : Layout} {z : NatState} (p : Phase) (h : l.Ready z) :
    z.reg p.boundReg = p.count l := by
  cases p <;> exact h _ (by decide)

private theorem update_run {p : Phase} {w : ℕ} (pub : Arg → ℕ) (l : Layout)
    (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    c.fixedSafe w pub z ∧ (c.fixedEval pub z).mem = p.step l orig z.mem i ∧
      (c.fixedEval pub z).reg 20 = i ∧ l.Ready (c.fixedEval pub z) := by
  have r8 : z.reg 8 = l.weights := ready 8 (by decide)
  by_cases hp : p = .init
  · subst p
    have r13 : z.reg 13 = l.raw := ready 13 (by decide)
    have hw := fit.weights i hi
    refine ⟨?_,?_,?_,fun j hj => (initWeight.fixedEval_protected _ _ (by decide) j hj).trans (ready j hj)⟩ <;>
      simp (config := {decide := true}) [initWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,r8,r13,hc,hw,Phase.step,Phase.target]
  · rw [ite_eq_right hp]
    obtain ⟨safe,target,delta,mem⟩ := p.readRow_sound hp pub l orig z i hi fit ready im hc
    let mid := p.readRow.fixedEval pub z
    have kept (a : Reg) (ha : a.val < 21) : mid.reg a = z.reg a :=
      p.readRow.fixedEval_protected _ z (by cases p <;> decide) a ha
    have r2 : mid.reg 2 = 1000000 := (kept 2 (by decide)).trans (ready 2 (by decide))
    have r8' : mid.reg 8 = l.weights := (kept 8 (by decide)).trans r8
    have r20 : mid.reg 20 = i := (kept 20 (by decide)).trans hc
    change mid.reg 21 = p.target l orig i at target
    change 1000000*mid.reg 26 = p.delta l orig i at delta
    change mid.mem = z.mem at mem
    have ht := p.target_lt (orig := orig) fit.positive hi
    have haddr := fit.weights _ ht
    have inc := im.incrementFits fit hp hi
    have hdelta : p.delta l orig i < 2^w := by omega
    change (_ ∧ addWeight.fixedSafe w pub mid) ∧ (addWeight.fixedEval pub mid).mem = _ ∧
      (addWeight.fixedEval pub mid).reg 20 = _ ∧ l.Ready (addWeight.fixedEval pub mid)
    refine ⟨⟨safe,?_⟩,?_,?_,fun j hj =>
      (addWeight.fixedEval_protected _ mid (by decide) j hj).trans ((kept j (by omega)).trans (ready j hj))⟩ <;>
      simp (config := {decide := true}) [addWeight,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,Phase.step,hp,r8',r20,r2,
        target,delta,mem,hdelta,haddr,inc]

/-- Execute an entire real histogram pass with its physical loop counter and bound. -/
theorem Phase.run_scan {w : ℕ} (p : Phase) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (s : Bank w) (m : Memory w) (fit : l.Fits w orig)
    (ready : l.Ready (.ofWords s m)) (init : Image p l orig (readings m) 0) :
    BoundedRun pub macros p.scan s m (p.ticks l)
      (fun z => l.Ready z ∧ Image p l orig z.mem (p.count l)) := by
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 20 = i ∧ Image p l orig z.mem i
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 20 = i ∧ z.reg p.boundReg = p.count l :=
    ⟨h.2.1,p.bound h.1⟩
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros p.body u mu p.body.slots (P (i+1)) := by
    let z := NatState.ofWords u mu
    let c := if p = .init then initWeight else p.readRow.seq addWeight
    let mid := c.fixedEval (readings pub) z
    obtain ⟨safe,mem,r20,hr⟩ := update_run (readings pub) l orig z i hi fit h.1 h.2.2 h.2.1
    change mid.reg 20 = i at r20
    have r1 : mid.reg 1 = 1 := hr 1 (by decide)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (p.bound h.1 ▸ (u p.boundReg).isLt)
    have safe' : p.body.fixedSafe w (readings pub) z :=
      ⟨safe,show mid.reg 20 + mid.reg 1 < 2^w by rwa [r20,r1]⟩
    apply (p.body.runFixed pub macros u mu safe').mono le_rfl
    rintro y rfl
    let c' := Code.binary .add 20 20 1
    change P (i+1) (c'.fixedEval (readings pub) mid)
    refine ⟨fun j hj => (c'.fixedEval_protected _ mid (by decide) j hj).trans (hr j hj), ?_, ?_⟩
    · simp [c',Code.fixedEval,Code.evalNat,addressOp,r20,r1]
    · change Image p l orig mid.mem (i+1)
      rw [mem]
      exact h.2.2.advance fit.positive hi
  have run := ((Code.copy 20 0).runFixed pub macros s m trivial).seq
    (b := .whileLt 20 p.boundReg p.body) (t := (p.count l-0)*(p.body.slots+1)+1) (Q := P (p.count l))
    (fun u mu hu => run_counted_loop pub macros 20 p.boundReg p.body (p.count l) p.body.slots P regs
      step 0 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => (Code.fixedEval_protected _ _ _ (by decide) j hj).trans (ready j hj),?_,init⟩
        simpa [Code.fixedEval,Code.evalNat,Layout.param] using ready 0 (by decide)))
  exact run.mono (by
    change 1+((p.count l-0)*(p.body.slots+1)+1) ≤ p.count l*(p.body.slots+1)+2
    rw [Nat.sub_zero]; omega) fun _ h => ⟨h.1,h.2.2⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamBudgetFrame
section
/-! # Exact word limits for the team budgets in Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of teams, crossing scale from (7.2), and the team-total array. -/
structure Layout where
  /-- Physical team count. -/
  teams : ℕ
  /-- Public length-dependent scale, frame 31. -/
  X₀ : ℕ
  /-- Pointer to the total weight of each team. -/
  totals : ℕ

/-- Maximum integer team weight in millionths. -/
def Layout.teamLimit (l : Layout) := 1000000*l.X₀/256

/-- Maximum aggregate integer weight in millionths. -/
def Layout.totalLimit (l : Layout) := 1000000*l.X₀*l.teams/1024

/-- The individual integer comparison expresses exactly the paper's rational limit. -/
theorem Layout.le_teamLimit (l : Layout) (v : ℕ) :
    v ≤ l.teamLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)/256 := by
  rw [Layout.teamLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [Nat.mul_comm 1000000 l.X₀]

/-- The aggregate integer comparison expresses the rational aggregate cap. -/
theorem Layout.le_totalLimit (l : Layout) (v : ℕ) :
    v ≤ l.totalLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  rw [Layout.totalLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [mul_comm (l.X₀*l.teams) 1000000, ← Nat.mul_assoc]

/-- Public frame words read at entry. -/
structure Layout.Fields (l : Layout) (frame : ℕ) (m : ℕ → ℕ) : Prop where
  teams : m (frame+1) = l.teams
  X₀ : m (frame+31) = l.X₀
  totals : m (frame+76) = l.totals

/-- Word bounds for preparing limits and addressing all the total words. -/
structure Layout.Fits (l : Layout) (frame w : ℕ) : Prop where
  frameFit : frame+76 < 2^w
  million : 1000000 < 2^w
  scaled : 1000000*l.X₀ < 2^w
  allScaled : 1000000*l.X₀*l.teams < 2^w
  address : ∀ i < l.teams, l.totals+i < 2^w

/-- Start the two budget tests from the actual allocated frame.
Register 5 holds the remaining aggregate allowance. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,
  readFrame 2 62 63 1, readFrame 3 62 63 76, readFrame 7 62 63 31,
  .constant 8 100,.binary .mul 9 8 8,.binary .mul 9 9 8,.binary .mul 9 9 7,
  .constant 10 128,.binary .add 10 10 10,.binary .div 4 9 10,
  .binary .add 10 10 10,.binary .add 10 10 10,.binary .mul 9 9 2,.binary .div 5 9 10]

/-- Sum of the initial segment of actual team-total words. -/
def Layout.prefix (l : Layout) (mem : ℕ → ℕ) (i : ℕ) := ∑ k ∈ Finset.range i, mem (l.totals+k)

/-- Successful scan state, including exact remaining budget and all memory words. -/
structure Prefix (l : Layout) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  mem : z.mem = m
  cursor : z.reg 0 = i
  one : z.reg 1 = 1
  teams : z.reg 2 = l.teams
  totals : z.reg 3 = l.totals
  limit : z.reg 4 = l.teamLimit
  remaining : z.reg 5 = l.totalLimit - l.prefix m i
  within : l.prefix m i ≤ l.totalLimit

/-- Actual frame reads return both integer caps and the empty prefix. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (h : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    BoundedRun pub macros setup s m setup.slots (Prefix l (readings m) 0) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 76) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by have := fit.frameFit; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    constructor <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
        Code.evalNat,addressOp,NatState.ofWords,Layout.teamLimit,Layout.totalLimit,Layout.prefix,
        h.teams,h.totals,h.X₀]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,readFrame_fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,
      safe _ _ _ (by decide : (1:Word 8).val ≤ 76),safe _ _ _ (by decide : (76:Word 8).val ≤ 76),
      safe _ _ _ (by decide : (31:Word 8).val ≤ 76), h.teams,h.X₀,fit.million,fit.scaled,fit.allScaled]
    have hv := fit.million
    have hw : w ≠ 0 := by rintro rfl; simp at hv
    omega

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamBudgetGuard
section
/-! # Exact native rejection of team schedules exceeding their physical budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After testing the current word against both limits, subtract it from the
remaining aggregate allowance and advance to the next team. -/
def row : Code := .block [.binary .add 21 3 0,.load 22 21,
  .ifLt 4 22 .reject (.ifLt 5 22 .reject (.block [.binary .sub 5 5 22,.binary .add 0 0 1]))]

/-- Public, memory-preserving check of all the actual team totals. -/
def check : Code := setup.seq (.whileLt 0 2 row)

/-- Both capacity checks of Section 8.2 in scaled integer units. -/
def Layout.Passes (l : Layout) (m : ℕ → ℕ) : Prop :=
  (∀ i < l.teams, m (l.totals+i) ≤ l.teamLimit) ∧ l.prefix m l.teams ≤ l.totalLimit

private theorem prefix_good {l : Layout} {m : ℕ → ℕ} :
    (∀ i, 0 ≤ i → i < l.teams →
      m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) ↔ l.Passes m := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega) hi).1, ?_⟩
    cases he : l.teams with
    | zero => simp [Layout.prefix]
    | succ r => exact (h r (by omega) (by omega)).2
  · rintro ⟨h,hs⟩ i _ hi
    exact ⟨h i hi,(Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans hs⟩

private theorem row_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (m : ℕ → ℕ) (frame : ℕ) (fit : l.Fits frame w) (i : ℕ) (hi : i < l.teams)
    (s : Bank w) (mu : Memory w) (h : Prefix l m i (.ofWords s mu)) :
    TestRun pub macros row s mu row.slots
      (m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) (Prefix l m (i+1)) := by
  let ok := m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit
  have r0 : readings s 0 = i := h.cursor
  have r1 : readings s 1 = 1 := h.one
  have r2 : readings s 2 = l.teams := h.teams
  have r3 : readings s 3 = l.totals := h.totals
  have r4 : readings s 4 = l.teamLimit := h.limit
  have r5 : readings s 5 = l.totalLimit-l.prefix m i := h.remaining
  have hm : readings mu = m := h.mem
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.teams ▸ (s 2).isLt)
  have addr := fit.address i hi
  have old := h.within
  have next : l.prefix m (i+1) = l.prefix m i + m (l.totals+i) := Finset.sum_range_succ ..
  have res : TestRun pub macros row s mu row.slots ok (fun z => ok → Prefix l m (i+1) z) := by
    apply CubeLengths.readTest _ _ _ _ _ (by decide)
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.relaxReject,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha]
      omega
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha,ok,next] <;> omega
    · rintro ⟨hp,ha⟩
      have hper := not_lt.mpr hp
      have hrem : ¬ l.totalLimit-l.prefix m i < m (l.totals+i) := by omega
      constructor <;>
        simp (config := {decide := true}) [row,Code.block,Code.evalNat,addressOp,r0,r1,r2,r3,r4,r5,hm,
          hper,hrem,next] <;> omega
  exact ⟨fun good => (res.complete good).mono le_rfl (fun _ h' => h' good),fun r =>
    ⟨(res.sound r).1, (res.sound r).2 (res.sound r).1⟩⟩

/-- The check returns exactly for arrays satisfying the individual and aggregate
limits. A malformed word can be rejected before any budget subtraction. -/
theorem check_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (fields : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    TestRun pub macros check s m (setup.slots+l.teams*(row.slots+1)+1) (l.Passes (readings m))
      (fun z => z.mem = readings m) := by
  let I := Prefix l (readings m)
  let good i := readings m (l.totals+i) ≤ l.teamLimit ∧ l.prefix (readings m) (i+1) ≤ l.totalLimit
  have regs (i : ℕ) (z : NatState) (h : I i z) : z.reg 0 = i ∧ z.reg 2 = l.teams :=
    ⟨h.cursor,h.teams⟩
  have step (i : ℕ) (hi : i < l.teams) (u : Bank w) (mu : Memory w)
      (h : I i (.ofWords u mu)) : TestRun pub macros row u mu row.slots (good i) (I (i+1)) :=
    row_test pub macros l (readings m) _ fit i hi u mu h
  have start := (run_setup pub macros l s m fields fit).asTest (by decide)
  apply (start.seq fun u mu hz => test_counted_loop 0 2 row l.teams (fun _ => row.slots)
    good I regs step 0 (Nat.zero_le _) u mu hz).mono
  · simp [Finset.sum_const,Nat.add_assoc]
  · simpa only [true_and] using (show True ∧ (∀ i, 0 ≤ i → i < l.teams → good i) ↔ _ by
      rw [true_and]; exact prefix_good)
  · exact fun _ hz => hz.mem

/-- The reflected check uses the paper's rational limits on actual word totals. -/
theorem Layout.passes_iff_rational (l : Layout) (m : ℕ → ℕ) :
    l.Passes m ↔ (∀ i < l.teams, TeamNative.unscale (m (l.totals+i)) ≤ (l.X₀ : ℚ)/256) ∧
      TeamNative.unscale (l.prefix m l.teams) ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  simp only [Layout.Passes,l.le_teamLimit,l.le_totalLimit]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowScan
section
/-! # Clearing and comparing an incident declaration row

Both operations visit exactly the number of cube coordinates. Clearing precedes
each owned role, including the second role when both endpoints have one team.
Comparison uses that row's two addresses and leaves the shared table intact.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM CubeLengths

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- Clear the addressed coordinate and advance the local cursor. -/
def clearBody : Code := .block [.binary .add 62 58 56, .store 62 0, .binary .add 56 56 1]

/-- Clear one incident row of the true subtotal array before tallying it. -/
def clear : Code := .whileLt 56 57 clearBody

/-- Compare this row's local subtotal to the saved declaration at all coordinates. -/
def compare : Code := .whileLt 56 57 rowBody

/-- The physically cleared interval contains exactly the required zero initialization. -/
theorem clear_run (r : Bank w) (m : Memory w) (base a : ℕ)
    (zero : readings r 0 = 0) (one : readings r 1 = 1) (start : readings r 56 = 0)
    (dim : readings r 57 = a) (ptr : readings r 58 = base) (room : base+a ≤ 2^w) :
    BoundedRun pub mac clear r m (4*a+1) (fun z => z.mem = zeroPrefix base a (readings m)) := by
  let P (k : ℕ) (z : NatState) := z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 56 = k ∧
    z.reg 57 = a ∧ z.reg 58 = base ∧ z.mem = zeroPrefix base k (readings m)
  have step (k : ℕ) (hk : k < a) (t : Bank w) (mt : Memory w) (hs : P k (.ofWords t mt)) :
      BoundedRun pub mac clearBody t mt 3 (P (k+1)) := by
    let z := NatState.ofWords t mt
    obtain ⟨h0,h1,h56,h57,h58,hm⟩ := hs
    change z.reg 0 = 0 at h0
    change z.reg 1 = 1 at h1
    change z.reg 56 = k at h56
    change z.reg 57 = a at h57
    change z.reg 58 = base at h58
    change z.mem = _ at hm
    have inc : k+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have addr : base+k < 2^w := by omega
    have safe : clearBody.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [clearBody,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,h56,h58,h1,addr,inc]
    apply (clearBody.runFixed pub mac t mt safe).mono (by decide)
    rintro y rfl
    change P (k+1) (clearBody.fixedEval _ z)
    simp (config := {decide := true}) [P,clearBody,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      h0,h1,h56,h57,h58,hm,extend_zeroPrefix]
  have init : P 0 (.ofWords r m) :=
    ⟨zero,one,start,dim,ptr,by funext x; simp [zeroPrefix,NatState.ofWords]⟩
  apply (run_counted_loop pub mac 56 57 clearBody a 3 P (fun _ _ h => ⟨h.2.2.1,h.2.2.2.1⟩)
    step 0 (Nat.zero_le _) r m init).mono (by omega)
  exact fun _ h => h.2.2.2.2.2

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- The local guard accepts exactly pointwise equality between the addressed
rows. The runtime scan never modifies memory or caller registers below 56. -/
theorem compare_run (r : Bank w) (m : Memory w) (A B N : ℕ)
    (cur : readings r 56 = 0) (lim : readings r 57 = N) (left : readings r 58 = A)
    (right : readings r 59 = B) (one : readings r 60 = 1)
    (fitA : A+N ≤ 2^w) (fitB : B+N ≤ 2^w) :
    TestRun pub mac compare r m (N*(rowBody.slots+1)+1)
      (∀ j : Fin N, readings m (A+j.val) = readings m (B+j.val))
      (Kept (readings r) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let I := ScanState (readings r) mem N A B (readings r 61)
  let good j := mem (A+j) = mem (B+j)
  have step (i : ℕ) (hi : i < N) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : A+i < 2^w := by omega
    have b : B+i < 2^w := by omega
    have inc : i+1 < 2^w := by have := (r 57).isLt; change readings r 57 < _ at this; omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = A := hs.left
    have h59 : readings t 59 = B := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,Code.evalNat,
        addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init : I 0 (.ofWords r m) := ⟨⟨rfl,fun _ _ => rfl⟩,cur,lim,left,right,one,rfl⟩
  apply (test_counted_loop 56 57 rowBody N (fun _ => rowBody.slots) good I
    (fun _ _ hs => ⟨hs.cursor,hs.limit⟩) step 0 (Nat.zero_le _) r m init).mono
  · simp [Finset.sum_const]
  · simp only [Nat.zero_le, good, mem]
    exact ⟨fun h j => h j.val trivial j.isLt, fun h j _ hj => h ⟨j,hj⟩⟩
  · exact fun _ h => h.kept

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstall
section
/-! # Native installation of the static cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Retain the coordinate width and initialize the row-width computation. -/
def nextWidth : Code := .block [.copy 31 46,.binary .add 45 33 1]

/-- The fixed installation fragment reads the primary frame, calculates both
binary widths and the packet volume, then writes the thirteen consecutive cells. -/
def install (n bits : ℕ) : Code := .seq setup (.seq (volumeCode n bits)
  (.seq HeaderInstall.width (.seq nextWidth (.seq HeaderInstall.width
  (.seq (.copy 32 46) (pushWords columns))))))

/-- Opcode tick allowance, including every loop test in both binary-width computations. -/
def Inputs.cost (l : Inputs) (n bits : ℕ) : ℕ :=
  95+n+bits+4*Nat.clog 2 l.a+4*Nat.clog 2 (l.cap+1)

/-- Static installation has a unique physical execution. -/
theorem install_deterministic (n bits : ℕ) : (install n bits).deterministic = true := by
  simp only [install,volumeCode,Code.deterministic,repeatOp_deterministic,HeaderInstall.width_deterministic,
    show setup.deterministic = true by decide,show nextWidth.deterministic = true by decide,
    show (pushWords columns).deterministic = true by decide,Bool.and_true]

private theorem outsideWidth (r : Reg) (h : r.val ≤ 33) : r.val < 45 ∨ 50 < r.val := Or.inl (by omega)

/-- The unique native initializer installs exactly the specified memory image on every
fitting input, regardless of the initial register bank or initial header contents. -/
theorem install_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac (install n bits) s m (l.cost n bits) (fun z => z.mem = l.image n bits (readings m)) := by
  have hw : 2 < 2^w := by have h := fit.primary; omega
  let cw := Nat.clog 2 l.a
  let rw := Nat.clog 2 (l.cap+1)
  have cost : l.cost n bits = setup.slots + (((n+1)+(bits+1)) + ((12+4*cw) +
      (2 + ((12+4*rw) + (1+27))))) := by
    change 95+n+bits+4*cw+4*rw = 39+_
    omega
  rw [cost]
  apply (setup_run pub mac s m l loaded fit).seq
  rintro t mt ⟨st,h40,h36,h27,h45,m0⟩
  apply (volumeCode_run pub mac t mt l fit h40 h36 h27).seq
  rintro u mu ⟨vol,keep,m1⟩
  have su := st.congr (fun j hj j27 _ _ => keep j j27 (by intro h; subst j; contradiction))
  have a : readings u 45 = l.a := (keep 45 (by decide) (by decide)).trans h45
  have run := HeaderInstall.width_run pub mac u mu hw
  rw [a] at run
  apply run.seq
  rintro v mv ⟨width1,keepMem,keepRegs⟩
  have sv := su.congr (fun j hj _ _ _ => keepRegs j (outsideWidth _ hj))
  have v27 := (keepRegs 27 (by decide)).trans vol
  have v46 : readings v 46 = cw := width1
  have vc : readings v 33 = l.cap := sv.cap
  have vone : readings v 1 = 1 := sv.one
  have room : nextWidth.fixedSafe w (readings pub) (.ofWords v mv) := by
    simpa (config := {decide := true}) [nextWidth,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,vc,vone] using fit.cap
  apply (Code.runFixed nextWidth pub mac v mv room).seq
  rintro aBank aMem he
  let vv := (nextWidth.fixedEval (readings pub) (.ofWords v mv)).reg
  have ha : readings aBank = vv := congrArg NatState.reg he
  have am : readings aMem = readings mv := congrArg NatState.mem he
  have k (j : Reg) (h31 : j ≠ 31) (h45 : j ≠ 45) : readings aBank j = readings v j := by
    simp [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h31,h45]
  have sa := sv.congr (fun j hj _ h31 _ => k j h31 (by intro h; subst j; contradiction))
  have a27 := (k 27 (by decide) (by decide)).trans v27
  have a31 : readings aBank 31 = cw := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,v46]
  have a45 : readings aBank 45 = l.cap+1 := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,vc,vone]
  have w2 := HeaderInstall.width_run pub mac aBank aMem hw
  rw [a45] at w2
  apply w2.seq
  rintro b mb ⟨width2,km,kr⟩
  have sb := sa.congr (fun j hj _ _ _ => kr j (outsideWidth _ hj))
  have b27 := (kr 27 (by decide)).trans a27
  have b31 := (kr 31 (by decide)).trans a31
  apply (Code.runFixed (.copy 32 46) pub mac b mb trivial).seq
  rintro c mc hc
  have cr : readings c = Function.update (readings b) 32 (readings b 46) := congrArg NatState.reg hc
  have cm : readings mc = readings mb := congrArg NatState.mem hc
  have kc (j : Reg) (j32 : j ≠ 32) : readings c j = readings b j := by simp [cr,j32]
  have sc := sb.congr (fun j _ _ _ j32 => kc j j32)
  have c32 : readings c 32 = rw := by rw [cr,Function.update_self]; exact width2
  have final := write_run pub mac c mc l fit sc ((kc 27 (by decide)).trans b27)
    ((kc 31 (by decide)).trans b31) c32
  have eq : readings mc = readings m := cm.trans (km.trans (am.trans (keepMem.trans (m1.trans m0))))
  simpa only [eq] using final

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinIndex
section
/-! # The live and substituted columns in the physical evaluator

The identity branch compares the processor-tape index to the advised column. The
evaluation branch keeps the actual live index in H, while a separate binary guess
supplies I. All inactive substitution slots contain the encoded zero bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

private theorem word_bit_inj {b c : Bool} (hw : 1 < 2^w) (e : TeamTapeInputEmit.word w b.toNat = TeamTapeInputEmit.word w c.toNat) :
    b = c := by
  have hv := congrArg Fin.val e
  simp only [TeamTapeInputEmit.word, Fin.val_ofNat, Nat.mod_eq_of_lt ((Bool.toNat_le b).trans_lt hw),
    Nat.mod_eq_of_lt ((Bool.toNat_le c).trans_lt hw)] at hv
  cases b <;> cases c <;> simp_all

/-- With the actual initialized processor words and advised H* in RAM, the memory
criterion for the identity branch is exactly equality of the two finite bit functions
on team zero. Other teams perform no index comparison. -/
theorem Wiring.identityMatches_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 1 < 2^w) (room : d ≤ r*(G.program.length+t)) :
    IdentityMatches (G.pinLayout u ibase hbase starbase) m ↔ (u = 0 → pin = advised) := by
  constructor
  · intro matched hu
    subst u
    funext i
    have e := matched rfl i.val i.isLt
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = m (starbase+i.val) at e
    rw [G.read_liveBit _ pin ext ibase hbase starbase m physical _ (i.isLt.trans_le room),
      reference i] at e
    apply word_bit_inj hw
    simpa [liveBit, i.isLt] using e
  · intro eqIndex hu x hx
    have hu' : u = 0 := Fin.ext hu
    have eq := congrFun (eqIndex hu') (⟨x,hx⟩ : Fin d)
    change m (livePinAddress (R+1) (G.program.length+t) link x) = m (starbase+x)
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical _ (hx.trans_le room),
      reference ⟨x,hx⟩]
    have hx' : x < d := hx
    simpa only [liveBit, hu', ite_true, dite_eq_left hx'] using congrArg (fun b : Bool => TeamTapeInputEmit.word w b.toNat) eq

/-- The returning paths of the actual native identity branch exist precisely when the
live column equals the advised H* on its owner, with the formal width allowed to be zero. -/
theorem Wiring.identityPinIndex_iff (u : Fin (R+1)) (pin advised : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : u = 0 → IdentityFits (G.pinLayout u ibase hbase starbase) w) :
    (∃ es z mz, Runs pub macros checkIdentityPins s m es z mz) ↔ (u = 0 → pin = advised) :=
  (checkIdentityPins_iff _ pub macros m s frame hframe (Nat.zero_lt_succ _) hs hc
    (fun hu ↦ fit (Fin.ext hu))).trans
    (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference (by omega) room)

/-- Every independently selected column gives an actual native preparation. H receives
the genuine input on every active position, and I receives the chosen bit or a clamped
zero on every physical position. The trace records exactly the real guesses. -/
theorem Wiring.preparePinIndices (u : Fin (R+1)) (pin guess : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (frame : Frame (G.pinLayout u ibase hbase starbase) (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w)
    (hs : (G.pinLayout u ibase hbase starbase).stride < 2^w)
    (hc : r*(G.program.length+t) < 2^w) (room : d ≤ r*(G.program.length+t))
    (fit : LoopFits w (G.pinLayout u ibase hbase starbase))
    (sep : Separated (G.pinLayout u ibase hbase starbase)) :
    ∃ es z mz, Runs pub macros preparePins s m es z mz ∧
      traceCost es ≤ pinSetup.slots + 17*(r*(G.program.length+t)) + 1 ∧
      es.flatMap TeamRAM.Event.choices = (if u=0 then List.ofFn guess else []) ∧
      (∀ x < r*(G.program.length+t), mz (ibase+x) = TeamTapeInputEmit.word w (liveBit u guess x).toNat) ∧
      (u = 0 → ∀ i : Fin d, mz (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  let L := G.pinLayout u ibase hbase starbase
  let b := liveBit u guess
  obtain ⟨es,z,run,cost,choices,_⟩ := preparePins_run L pub macros m s b frame hframe
    (Nat.zero_lt_succ _) hs hc room fit
  refine ⟨es,z,_,run,cost,?_,?_,?_⟩
  · rw [choices]
    by_cases hu : u = 0
    · subst u
      simp [L,Wiring.pinLayout,b,liveBit]
    · have hv : u.val ≠ 0 := fun he ↦ hu (Fin.ext he)
      simp [L,Wiring.pinLayout,hu,hv]
  · intro x hx
    change preparedMemory L b m L.count (L.ibase+x) = _
    rw [preparedMemory_substitute L b m sep le_rfl hx]
    by_cases ha : L.active x
    · simp [ha,b]
    · have hb : liveBit u guess x = false := by
        by_cases hu : u = 0
        · have hn : ¬ x < d := fun h ↦ ha ⟨congrArg Fin.val hu,h⟩
          simp [liveBit,hu,hn]
        · simp [liveBit,hu]
      simp [ha,hb,TeamTapeInputEmit.word]
  · intro hu i
    have ha : L.active i.val := ⟨congrArg Fin.val hu,i.isLt⟩
    have hi := i.isLt.trans_le room
    change preparedMemory L b m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L b m sep le_rfl hi ha]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val hi]
    simp [liveBit,hu,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeGuessImage
section
/-! # The substituted row and original live column on every pin-preparation return

The single fixed-length local choice on team zero and the empty choice on other teams
give an exact path bijection. Its memory image contains the clamped substituted row
at every physical slot and the unchanged original column at each real lead-team slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator

variable {w R r t d link inner n : ℕ} {Edge : Type}

/-- One actual native pin return per substituted row on the lead team, with its genuine
original column and every prescribed zero in the resulting physical RAM image. -/
theorem Wiring.guessImageEquiv (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    let L := G.pinLayout u ibase hbase starbase
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    Frame L (readings pub) (readings m) → (pub 0).val+24 < 2^w →
    L.stride < 2^w → L.count < 2^w → L.width ≤ L.count → LoopFits w L → Separated L →
    ∃ E : (Fin L.guessWidth → Bool) ≃ Returns preparePins pub mac s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots+17*L.count+1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count ∧
      (∀ i < L.count, (E b).val.2.2 (ibase+i) = TeamTapeInputEmit.word w (extendGuess b i).toNat) ∧
      (u = 0 → ∀ i : Fin d, (E b).val.2.2 (hbase+i.val) = TeamTapeInputEmit.word w (pin i).toNat) := by
  intro L physical frame hf hs hc room fits sep
  obtain ⟨E,effects⟩ := preparePins_exact L pub mac m s frame hf (Nat.succ_pos _) hs hc room fits
  refine ⟨E,?_⟩
  intro b
  obtain ⟨bits,cost,_,_,mem⟩ := effects b
  refine ⟨bits,cost,mem,?_,?_⟩
  · intro i hi
    apply (congrFun mem (ibase+i)).trans
    change preparedMemory L (extendGuess b) m L.count (L.ibase+i) = _
    rw [preparedMemory_substitute L _ _ sep le_rfl hi]
    by_cases active : L.active i
    · rw [ite_eq_left active]
    · have outside : ¬ i < L.guessWidth := by
        unfold Layout.guessWidth
        split_ifs with hz
        · exact fun h => active ⟨hz,h⟩
        · omega
      simp [active,extendGuess,outside,TeamTapeInputEmit.word]
  · intro lead i
    apply (congrFun mem (hbase+i.val)).trans
    have live : L.active i.val := ⟨congrArg Fin.val lead,i.isLt⟩
    have inside : i.val < L.count := i.isLt.trans_le room
    change preparedMemory L (extendGuess b) m L.count (L.hbase+i.val) = _
    rw [preparedMemory_liveCopy L _ _ sep le_rfl inside live]
    change m (livePinAddress (R+1) (G.program.length+t) link i.val) = _
    rw [G.read_liveBit u pin ext ibase hbase starbase m physical i.val inside]
    simp [liveBit,lead,i.isLt]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTeamPinChoices
section
/-! # One substituted pin in the joint product of all team prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ibase hbase starbase : Fin (R+1) → ℕ)

/-- Exact bit-vector type guessed by the physical preparation on this team. -/
abbrev TeamGuess (u : Fin (R+1)) :=
  Fin (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth → Bool

/-- At the joint preparation stage only team zero has a nonempty guess
width. All other teams have the unique empty assignment. -/
def Wiring.jointGuess : (∀ u, TeamGuess G ibase hbase starbase u) ≃ (Fin d → Bool) where
  toFun z := z 0
  invFun b u := if e : u = 0 then e ▸ (show TeamGuess G ibase hbase starbase 0 from b)
    else fun j => False.elim (by
      have ne : u.val ≠ 0 := fun h => e (Fin.ext h)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right ne
      exact (Nat.not_lt_zero j.val (width ▸ j.isLt)))
  left_inv z := by
    funext u
    by_cases h : u = 0
    · subst u; rfl
    · funext j
      exfalso
      have h' : u.val ≠ 0 := fun eq => h (Fin.ext eq)
      have width : (G.pinLayout u (ibase u) (hbase u) (starbase u)).guessWidth = 0 := ite_eq_right h'
      exact Nat.not_lt_zero j.val (width ▸ j.isLt)
  right_inv _ := rfl

/-- Separate the raw guessed pin and one native preparation return per
team. The post-pin state of each team is its actual state for this guess. -/
def Wiring.jointPrefixes (Prep : ∀ u, TeamGuess G ibase hbase starbase u → Type*) :
    (∀ u : Fin (R+1), Σ b : TeamGuess G ibase hbase starbase u, Prep u b) ≃
      (Σ b : Fin d → Bool, ∀ u, Prep u ((G.jointGuess ibase hbase starbase).symm b u)) :=
  let e := G.jointGuess ibase hbase starbase
  let a : (∀ u, Σ b, Prep u b) ≃ (Σ b : ∀ u, TeamGuess G ibase hbase starbase u, ∀ u, Prep u (b u)) :=
    { toFun := fun z => ⟨fun u => (z u).1,fun u => (z u).2⟩
      invFun := fun z u => ⟨z.1 u,z.2 u⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  a.trans (Equiv.sigmaCongrLeft' (β := fun b => ∀ u, Prep u (b u)) e)

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P056
section


-- ORIGINAL MODULE OAI.Fused.B0270x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionReadback
section
/-!
# What each substituted consumer reads

A received bit is the value from the endpoint's actual initialized link. A local
data bit comes directly from its source address and a local shared bit is the single
chosen value at that offset. The readback proof covers coincident destinations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
open scoped Classical

variable {w : ℕ}

/-- The addresses written by one role at the current within-range offset. -/
def Role.writes (mode : Role) (s : Bank w) (a : ℕ) : Prop :=
  match mode with
  | .sharedHere => a = (s 13+s 16).val ∨ a = (s 14+s 16).val
  | .dataHere | .receiveB => a = (s 14+s 16).val
  | .receiveA => a = (s 13+s 16).val
  | .sendData => False

/-- Value delivered to a consumer. In the origin-only role the source is checked against
its physical link and there is no consumer in this row. -/
def Role.payload (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Word w :=
  match mode with
  | .sharedHere => if b then s 1 else s 2
  | .dataHere | .sendData => m (s 12+s 16).val
  | .receiveA => m (endpointNat 10 pub s m)
  | .receiveB => m (endpointNat 9 pub s m)

/-- The complete addressed update, including every untouched memory word. -/
theorem Role.output_at (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (b : Bool) (a : ℕ) :
    mode.output pub s m b a = if mode.writes s a then mode.payload pub s m b else m a := by
  cases mode <;> simp only [Role.output,Role.writes,Role.payload,write,Function.update_apply]
  all_goals split_ifs <;> simp_all

/-- The addressed consumer receives the value computed at the nominated bit offset. Later
offsets preserve it whenever they do not write that same address. -/
theorem rangeMemory_readback (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) {a j k : ℕ} (hj : j < k)
    (hit : mode.writes (Function.update s 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < k → ¬ mode.writes (Function.update s 16 (Fin.ofNat _ i)) a) :
    rangeMemory mode pub s m bits k a =
      mode.payload pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s m bits j) (bits j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [rangeMemory,Role.output_at]
    by_cases h : j=k
    · subst k; rw [ite_eq_left hit]
    · have hlt : j < k := by omega
      rw [ite_eq_right (later k hlt k.lt_succ_self)]
      exact ih hlt fun i hi hi' => later i hi (hi'.trans k.lt_succ_self)

/-- Readback from the canonical memory transform of a whole selected row. -/
theorem Range.readback (row : Range w) (self : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → Bool) {mode : Role} (hs : row.selected self = some (some mode))
    {a j : ℕ} (hj : j < row.width.val)
    (hit : mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ j)) a)
    (later : ∀ i, j < i → i < row.width.val →
      ¬ mode.writes (Function.update (row.bank self) 16 (Fin.ofNat _ i)) a) :
    row.apply self pub m bits a =
      mode.payload pub (Function.update (row.bank self) 16 (Fin.ofNat _ j))
        (rangeMemory mode pub (row.bank self) m bits j) (bits j) := by
  rw [Range.apply,hs]
  exact rangeMemory_readback _ _ _ _ _ hj hit later

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSources
section
/-!
# Literal and substituted-index sources in the seven-word delivery table

A literal row addresses the original processor input, including the program prefix and
private description suffix. A row for the extra field addresses the independently
prepared substitution array. Its source does not read the live matrix-column pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA VPVNP.BurstRAM

/-- Absolute source base of a data transmission obtained from a public delivery row. -/
def Row.sourceBase (r : Row) (L : Pins.Layout) : ℕ :=
  if r.field = 0 then r.processor*L.stride + r.offset
  else L.ibase + r.processor*L.literal + r.offset

theorem literal_address_lt (L : Pins.Layout) {p off : ℕ} (hp : p < L.processors)
    (ho : off < L.literal) : p * L.stride + off < L.processors * L.stride := by
  have h : L.literal ≤ L.stride := by unfold Pins.Layout.stride Pins.Layout.offset; omega
  exact (Nat.add_lt_add_left (ho.trans_le h) _).trans_le
    ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.stride hp)

/-- After pin preparation, reading a literal-row source at offset `e` still returns
the actual programmed input bit. This applies equally to code, scalar advice and private
site strings placed in the literal suffix. -/
theorem Row.literal_source {w : ℕ} (r : Row) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (guess : ℕ → Bool) (m : Memory w) (hm : P.ContainsInput m) (e : ℕ)
    (hf : r.field = 0) (hp : r.processor < L.processors) (ho : r.offset+e < L.literal)
    (hi : L.processors * L.stride ≤ L.ibase) (hh : L.processors * L.stride ≤ L.hbase) :
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      TeamTapeInputEmit.headerWord w (P.literal ⟨r.processor,hp⟩) (r.offset+e) := by
  have ha := literal_address_lt L hp ho
  simp only [Row.sourceBase,hf,ite_true,Nat.add_assoc]
  rw [Pins.preparedMemory_other]
  · exact hm.literal ⟨r.processor,hp⟩ ⟨r.offset+e,ho⟩
  · intro j _; omega
  · intro j _ _; omega

/-- An extra-field delivery returns the independently guessed substitution bit on the
index team, and returns zero for each padding position and each other team. -/
theorem Row.pin_source {w : ℕ} (r : Row) (L : Pins.Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Pins.Separated L) (e : ℕ) (hf : r.field = 1) (hp : r.processor < L.processors)
    (ho : r.offset+e < L.literal) :
    let i := r.processor * L.literal + (r.offset+e)
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      if L.active i then Fin.ofNat _ (guess i).toNat else 0 := by
  have hpos : r.processor * L.literal + (r.offset+e) < L.count :=
    (Nat.add_lt_add_left ho _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal hp)
  simp only [Row.sourceBase,hf,Nat.one_ne_zero,ite_false,Nat.add_assoc]
  exact Pins.preparedMemory_substitute L guess m sep le_rfl hpos

/-- A bit in the ordinary literal appears in an enumerated directory row and that row's
actual addressed source word equals the original bit. -/
theorem Layout.deliver_literal_source {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams)
    (p : Fin d.processors) (b : Fin d.literal) (hb : 0 < d.block) (hf : 0 < d.fields)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (hl : d.literal = L.literal)
    (hproc : d.processors = L.processors) (guess : ℕ → Bool) (m : Memory w)
    (hm : P.ContainsInput m) (hi : L.processors*L.stride ≤ L.ibase) (hh : L.processors*L.stride ≤ L.hbase) :
    let pos := p.val * d.stride + b.val
    let dst := lp (t.val * d.sites + pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.cell = dst.1 ∧
      r.slot+e = dst.2+pos%d.block ∧
      Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
        TeamTapeInputEmit.headerWord w (P.literal (p.cast hproc)) b.val := by
  obtain ⟨r,hr,e,he,ht,hp,field,hoff,hcell,hslot⟩ := d.live_delivered pp lp t p ⟨0,hf⟩ hb b
  have hproc' : r.processor < L.processors := hp ▸ (hproc ▸ p.isLt)
  have ho : r.offset+e < L.literal := hoff ▸ (hl ▸ b.isLt)
  refine ⟨r,hr,e,he,ht,by simpa using hcell,by simpa using hslot,?_⟩
  rw [r.literal_source L P guess m hm e field hproc' ho hi hh,hoff]
  congr 2
  exact Fin.ext hp

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionSiteStrings
section
/-!
# The private site-description suffix in the live literal

An original description bit is assigned a consecutive tail index. The packing
program's public range identifies the same team, processor and literal offset.
This establishes the actual RAM source for every bit of every site description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

/-- All programmed bits preceding the reserved suffix can be selected independently.
Inside the suffix, concatenate the actual descriptions and zero the unused capacity. -/
def Layout.literalBit (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ) : Bool :=
  let head := d.literal-d.literal/2
  let linear := (team*d.processors+processor)*(d.literal/2) + (offset-head)
  if offset < head then literalHead team processor offset
  else if h : linear / d.description < d.entries ∧ linear % d.description < d.description then
    strings ⟨linear/d.description,h.1⟩ ⟨linear%d.description,h.2⟩
  else false

/-- The first portion of the physical literal retains the supplied program and its public
parameters verbatim. -/
theorem Layout.literalBit_head (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ)
    (h : offset < d.literal - d.literal/2) :
    d.literalBit literalHead strings team processor offset = literalHead team processor offset := by
  simp [literalBit,h]

theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

/-- Every original private bit has an actual delivery row with a valid processor source
field; the encoded live literal at that position is precisely the original string bit. -/
theorem Layout.private_literal_row (d : Layout) (pp lp : ℕ → ℕ × ℕ) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (j : Fin d.entries) (b : Fin d.description)
    (hp : 0 < d.processors) (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.field = 0 ∧ r.team < d.teams ∧
      r.processor < d.processors ∧ r.offset+e < d.literal ∧
      r.cell = (pp j).1 ∧ r.slot+e = (pp j).2+b ∧
      d.literalBit literalHead strings r.team r.processor (r.offset+e) = strings j b := by
  obtain ⟨k,⟨e,he,hc,hslot,hsrc⟩,_⟩ := d.private_bit pp j ht short b
  let r := d.privateRow pp j k
  have hm : r ∈ d.directory pp lp := by
    obtain ⟨hindex,hrow⟩ := d.row_privateIndex pp lp j k
    exact (d.mem_directory_iff ..).mpr ⟨_,hindex,hrow,Nat.zero_lt_of_lt he⟩
  obtain ⟨hlo,hhi⟩ := tail_field_bounds d pp j k e he
  change d.literal-d.literal/2 ≤ r.offset+e at hlo
  change (r.team*d.processors+r.processor)*(d.literal/2)+(r.offset+e-(d.literal-d.literal/2)) = j.val*d.description+b.val at hsrc
  have hproc : r.processor < d.processors := Nat.mod_lt _ hp
  have hcap : j.val*d.description+b.val < d.teams*d.processors*(d.literal/2) :=
    ((Nat.add_lt_add_left b.isLt _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right d.description j.isLt)).trans_le fits
  have hteam : r.team < d.teams := by
    by_contra! no
    have h := (Nat.mul_le_mul_right d.processors no).trans (Nat.le_add_right _ r.processor)
    have hr := Nat.mul_le_mul_right (d.literal/2) h
    change (r.team*d.processors+r.processor)*(d.literal/2)+_ = j.val*d.description+b at hsrc
    omega
  refine ⟨r,hm,e,he,rfl,hteam,hproc,hhi,hc,hslot,?_⟩
  have hdiv : (j.val*d.description+b.val)/d.description = j.val := by
    rw [Nat.mul_comm j.val d.description, Nat.mul_add_div (Nat.zero_lt_of_lt b.isLt),Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have hmod : (j.val*d.description+b.val)%d.description = b.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt]
  change d.literalBit literalHead strings r.team r.processor (r.offset+e) = _
  simp only [literalBit,ite_eq_right (Nat.not_lt_of_ge hlo),hsrc,hdiv,hmod,
    dite_eq_left (And.intro j.isLt b.isLt)]

/-- The real source word at each site-description delivery is the bit of the original
private network. The processor inputs may contain arbitrary code and public parameters
before the reserved tail. -/
theorem Layout.private_source_word {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (literalHead : ℕ → ℕ → ℕ → Bool) (strings : Fin d.entries → Fin d.description → Bool)
    (j : Fin d.entries) (b : Fin d.description) (hp : 0 < d.processors)
    (ht : 0 < d.literal/2) (short : d.description ≤ d.literal/2)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    (L : ℕ → Pins.Layout) (P : ∀ t, Pins.ProcessorFields (L t))
    (hlit : ∀ t, d.literal = (L t).literal) (hproc : ∀ t, d.processors = (L t).processors)
    (guess : ℕ → ℕ → Bool) (mem : ℕ → Memory w) (loaded : ∀ t, (P t).ContainsInput (mem t))
    (scratchI : ∀ t, (L t).processors*(L t).stride ≤ (L t).ibase)
    (scratchH : ∀ t, (L t).processors*(L t).stride ≤ (L t).hbase)
    (literals : ∀ t p, (P t).literal p =
      List.ofFn (fun i : Fin d.literal => d.literalBit literalHead strings t p.val i.val)) :
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team < d.teams ∧ r.cell = (pp j).1 ∧
      r.slot+e = (pp j).2+b ∧
      Pins.preparedMemory (L r.team) (guess r.team) (mem r.team) (L r.team).count
        (r.sourceBase (L r.team)+e) = Fin.ofNat _ (strings j b).toNat := by
  obtain ⟨r,hm,e,he,hf,hteam,hp',ho,hc,hslot,hs⟩ :=
    d.private_literal_row pp lp literalHead strings j b hp ht short fits
  refine ⟨r,hm,e,he,hteam,hc,hslot,?_⟩
  have read := r.literal_source (L r.team) (P r.team) (guess r.team) (mem r.team)
    (loaded r.team) e hf (hproc r.team ▸ hp') (hlit r.team ▸ ho) (scratchI _) (scratchH _)
  rw [read,literals]
  simp [TeamTapeInputEmit.headerWord,ho,hs]

end Packing.Directory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataWriter
section
/-! # Lowering a packed literal or pin demand to a physical transmission record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word)
open Packing.Directory.ISA (pushWords)

/-- Values loaded from the common public frame. -/
structure Layout where
  /-- Width and locations of the physical processor inputs. -/
  pins : Pins.Layout
  /-- Base of the seven-column delivery demands. -/
  input : ℕ
  /-- Number of populated demand rows. -/
  count : ℕ
  /-- First transmission descriptor address. -/
  output : ℕ
  /-- Two words per cell giving its owner and absolute input bank base. -/
  owners : ℕ

/-- Read the actual public dimensions and both table bases. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨⟨f 0,f 1,f 2,f 3,f 4,f 23,f 21,f 22,f 24⟩,f 8,f 9,f 12,f 72⟩

/-- Read one populated raw delivery row from the demand writer. -/
def demandAt (mem : ℕ → ℕ) (a : ℕ) : Row :=
  ⟨mem a,mem (a+1),mem (a+2),mem (a+3),mem (a+4),mem (a+5),mem (a+6)⟩

/-- Resolve both cell directory words, preserving the natural source and within-cell
slot. In particular an extra-field source points to the prepared substitution array. -/
def record (d : Layout) (mem : ℕ → ℕ) (r : Row) : List ℕ :=
  let a := d.owners+r.cell*2
  [1,r.team,mem a,r.width,r.sourceBase d.pins,0,mem (a+1)+r.slot]

/-- Decode the frame and establish the immutable constants, source stride and cursors.
Register 10 counts rows; register 20 points to the next seven output words. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 7,
  readFrame 4 62 63 8, readFrame 5 62 63 9, readFrame 6 62 63 72, readFrame 7 62 63 3,
  readFrame 8 62 63 21, readFrame 9 62 63 1, readFrame 11 62 63 4,
  .binary .sub 9 9 1, .binary .mul 9 9 11, .binary .add 9 7 9, .binary .add 9 9 7,
  .copy 10 0, readFrame 20 62 63 12]

/-- Select the actual source address, then look up the receiver's team and bank. -/
def compute : Code := .block [
  .binary .mul 30 10 3, .binary .add 30 4 30,
  popWord 22 30, popWord 23 30, popWord 24 30, popWord 25 30, popWord 26 30,
  popWord 27 30, .load 28 30,
  .binary .mul 30 26 2, .binary .add 30 6 30, .load 29 30, .binary .add 30 30 1,
  .load 31 30, .binary .add 31 31 27,
  .ifEq 24 0 (.binary .mul 32 23 9)
    (.seq (.binary .mul 32 23 7) (.binary .add 32 8 32)),
  .binary .add 32 32 25]

/-- Emitted columns, in the physical scheduler's order. -/
def columns : List Reg := [1,22,29,28,32,0,31]

/-- Lower one descriptor and advance to the next raw row. -/
def step : Code := .block [compute,pushWords columns,.binary .add 10 10 1]

/-- Fill the initial data rows and publish their count before shared rows append. -/
def program : Code := .block [setup, .whileLt 10 5 step, writeFrame 5 62 63 13]

/-- The low registers of the data writer at the beginning of row `i`. -/
structure Prepared (d : Layout) (i : ℕ) (s : Reg → ℕ) : Prop where
  /-- The four physical literal constants. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 7
  /-- Input records, count and cell-owner directory. -/
  input : s 4 = d.input ∧ s 5 = d.count ∧ s 6 = d.owners
  /-- Literal, substitution base and complete processor stride. -/
  source : s 7 = d.pins.literal ∧ s 8 = d.pins.ibase ∧ s 9 = d.pins.stride
  /-- The current demand index. -/
  index : s 10 = i
  /-- The next emitted record begins at this word address. -/
  cursor : s 20 = d.output+i*7

/-- Unbounded arithmetic evaluation of initialization. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    Prepared (layout pub mem) 0 (setup.evalNat pub mem s) := by
  constructor <;> simp (config := {decide := true}) [setup,layout,Code.block,Code.evalNat,readFrameFixed,
    Pins.Layout.stride,Pins.Layout.offset,addressOp]

/-- Numeric word room for the setup's reached address and stride instructions. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (fitted : pub 0+72 < 2^w) (teams : 0 < (layout pub mem).pins.teams)
    (stride : (layout pub mem).pins.stride < 2^w) :
    setup.safeReadOnly w pub mem s := by
  simp (config := {decide := true}) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrame,
    addressOp,addressOpFits]
  simp only [layout, Pins.Layout.stride, Pins.Layout.offset, frameField] at stride teams
  have hw : w ≠ 0 := by rintro rfl; simp at fitted
  repeat' apply And.intro
  all_goals first | exact hw | omega

/-- The concrete registers contain exactly the seven mathematical transmission columns. -/
theorem compute_eval {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) : columns.map (compute.evalNat pub mem s) =
      record d mem (demandAt mem (d.input+i*7)) := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp (config := {decide := true}) [columns,compute,popWord,Code.block,Code.evalNat,addressOp,
      z,u,two,seven,input,owners,lit,sub,stride,idx,demandAt,record,Row.sourceBase,
      Nat.add_assoc, literal]

/-- The four genuine scalar bounds for decoding one row. The input table and the
two owner words, the source sum and the destination sum all fit their words. -/
structure RowFits (w : ℕ) (d : Layout) (mem : ℕ → ℕ) (i : ℕ) : Prop where
  /-- The last of the seven input words is addressable. -/
  input : d.input+i*7+6 < 2^w
  /-- Both words of the owner directory entry fit. -/
  owner : d.owners+(demandAt mem (d.input+i*7)).cell*2+1 < 2^w
  /-- Adding the within-cell slot to the absolute bank base fits. -/
  destination : let r := demandAt mem (d.input+i*7)
                mem (d.owners+r.cell*2+1)+r.slot < 2^w
  /-- The literal or substituted-pin address fits. -/
  source : (demandAt mem (d.input+i*7)).sourceBase d.pins < 2^w

/-- The native read-only computation has no wrapped arithmetic on a fitted row. -/
theorem compute_safe {w : ℕ} {d : Layout} {i : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d i s) (fit : RowFits w d mem i) : compute.safeReadOnly w pub mem s := by
  obtain ⟨⟨z,u,two,seven⟩,⟨input,_,owners⟩,⟨lit,sub,stride⟩,idx,_⟩ := h
  obtain ⟨raw,own,dst,src⟩ := fit
  by_cases literal : mem (d.input+i*7+2) = 0 <;>
    simp only [Nat.add_assoc] at literal <;>
    simp [demandAt, Row.sourceBase, Nat.add_assoc, literal] at own dst src <;>
    simp (config := {decide := true}) [compute,popWord,Code.block,Code.evalNat,Code.safeReadOnly,
      addressOp,addressOpFits,z,u,two,seven,input,owners,lit,sub,stride,idx,Nat.add_assoc,literal] <;> omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataStep
section
/-! # A native delivery-record write -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (pushWords putWords pushWords_runs)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- The body performs the actual owner-directory lookup and seven stores. Only
the output region is changed. Its runtime is independent of the bit width of the row. -/
theorem step_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {d : Layout} {i : ℕ} (h : Prepared d i (readings s)) (fit : RowFits w d (readings m) i)
    (room : d.output+(i+1)*7 < 2^w) :
    let r := demandAt (readings m) (d.input+i*7)
    let mt := putWords m (d.output+i*7) ((record d (readings m) r).map (word w))
    ∃ es t, Runs pub macros step s m es t mt ∧ Prepared d (i+1) (readings t) ∧
      traceCost es ≤ step.slots := by
  intro r mt
  obtain ⟨es,a,calcRun,costA,ha⟩ := compute.runReadOnly pub macros m s (compute_safe _ _ _ h fit)
  have eq (j : Reg) (hj : j.val < 22) : a j = s j :=
    Fin.ext ((congrFun ha j).trans (compute.evalNat_protected _ _ _ (lo := 22) (by decide) j hj))
  have out : a 20 = word w (d.output+i*7) := by
    apply Fin.ext
    rw [eq 20 (by decide),word_val _ _ (by omega)]
    exact h.cursor
  have one : a 1 = 1 := by
    apply Fin.ext
    rw [eq 1 (by decide),Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    exact h.constants.2.1
  have regVals : columns.map a = (record d (readings m) r).map (word w) := by
    have hn : columns.map (readings a) = record d (readings m) r := ha ▸ compute_eval _ _ _ h
    rw [← hn,List.map_map]
    exact List.map_congr_left (fun i _ => (Fin.ofNat_val_eq_self (a i)).symm)
  let addr := d.output+i*7
  obtain ⟨fs,storeRun,costB⟩ := pushWords_runs pub macros columns a m addr out one
    (by change d.output+i*7+7 < 2^w; omega) (by decide)
  rw [regVals] at storeRun
  let b := Function.update a 20 (word w (addr+7))
  let t := Function.update b 10 (b 10 + b 1)
  have inc : Runs pub macros (.binary .add 10 10 1) b mt [tick w] t mt := Runs.localStep _ rfl rfl
  refine ⟨_,t,calcRun.seq (storeRun.seq inc),?_,?_⟩
  · have same (j : Reg) (hj : j.val < 10) : readings t j = readings s j := by
      simp only [readings,t,b,Function.update_of_ne (by intro e; subst j; omega : j ≠ 10),
        Function.update_of_ne (by intro e; subst j; omega : j ≠ 20), eq j (by omega)]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide)] using h.constants
    · simpa only [same 4 (by decide),same 5 (by decide),same 6 (by decide)] using h.input
    · simpa only [same 7 (by decide),same 8 (by decide),same 9 (by decide)] using h.source
    · have iv : (s 10).val = i := h.index
      have hw : 1 < 2^w := by omega
      simp [readings,t,b,eq 10 (by decide),one,Fin.val_add,iv,
        Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]
    · change (Function.update b 10 (b 10+b 1) (20 : Reg)).val = _
      rw [Function.update_of_ne (by decide : (20 : Reg) ≠ 10)]
      change (word w (addr+7)).val = _
      rw [word_val _ _ (by dsimp [addr]; omega)]
      dsimp [addr]; omega
  · rw [cost_append,cost_append,costB]
    change traceCost es + (15+1) ≤ compute.slots+(15+1)
    omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataProgram
section
/-! # Native construction of the initial transmission table from all data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word word_val)

variable {w : ℕ}

/-- Wire-format words of one lowered data row in the initial memory. -/
def encoded (d : Layout) (m : Memory w) (i : ℕ) : List (Word w) :=
  (record d (readings m) (demandAt (readings m) (d.input+i*7))).map (word w)

/-- The stream emitted through the first `i` demand rows. -/
def emittedPrefix (d : Layout) (m : Memory w) : ℕ → List (Word w)
  | 0 => []
  | i+1 => emittedPrefix d m i ++ encoded d m i

theorem prefix_length (d : Layout) (m : Memory w) (i : ℕ) : (emittedPrefix d m i).length = i*7 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [emittedPrefix,List.length_append,ih]; change i*7+7 = (i+1)*7; omega

/-- All output words and the published physical count. -/
def publish (d : Layout) (pub : Arg → Word w) (m : Memory w) : Memory w :=
  Function.update (putWords m d.output (emittedPrefix d m d.count)) ((pub 0).val+13) (word w d.count)

/-- The complete output directory is separate from the raw demands and the two owner
words used by each demand. Either ordering of the allocated intervals is supported. -/
structure Separate (d : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Disjoint raw input and emitted record spans. -/
  raw : d.input+d.count*7 ≤ d.output ∨ d.output+d.count*7 ≤ d.input
  /-- Disjoint two-word owner entry for each active input record. -/
  owner : ∀ i < d.count, let atOwner := d.owners+(demandAt mem (d.input+i*7)).cell*2
    atOwner+2 ≤ d.output ∨ d.output+d.count*7 ≤ atOwner

private theorem prefix_input {d : Layout} {m : Memory w} {i : ℕ} (hi : i < d.count)
    (sep : Separate d (readings m)) :
    let m' := putWords m d.output (emittedPrefix d m i)
    demandAt (readings m') (d.input+i*7) = demandAt (readings m) (d.input+i*7) ∧
    let addr := d.owners+(demandAt (readings m) (d.input+i*7)).cell*2
    readings m' addr = readings m addr ∧ readings m' (addr+1) = readings m (addr+1) := by
  let m' := putWords m d.output (emittedPrefix d m i)
  have same (x : ℕ) (hx : x < d.output ∨ d.output+i*7 ≤ x) : readings m' x = readings m x :=
    congrArg Fin.val (putWords_outside m d.output x (emittedPrefix d m i) (by rwa [prefix_length]))
  have field (j : ℕ) (hj : j < 7) := same (d.input+i*7+j) (by rcases sep.raw with h | h <;> omega)
  have own := sep.owner i hi
  refine ⟨?_,same _ (by dsimp only at own; omega),same _ (by dsimp only at own; omega)⟩
  unfold demandAt
  congr 1
  all_goals first | exact field 0 (by decide) | exact field 1 (by decide) | exact field 2 (by decide) | exact field 3 (by decide) | exact field 4 (by decide) | exact field 5 (by decide) | exact field 6 (by decide)

private theorem finish_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (count : ℕ) (hc : (s 5).val = count) (frame : (pub 0).val+13 < 2^w) :
    ∃ es t, Runs pub macros (writeFrame 5 62 63 13) s m es t
      (Function.update m ((pub 0).val+13) (word w count)) ∧ traceCost es ≤ 4 := by
  let a := Function.update s 62 (pub 0)
  let b := Function.update a 63 (13 : Word w)
  let c := Function.update b 62 (pub 0 + 13)
  have ra : Runs pub macros (.publicWord 62 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  have rb : Runs pub macros (.constant 63 13) a m [tick w] b m := Runs.localStep _ rfl rfl
  have rc : Runs pub macros (.binary .add 62 62 63) b m [tick w] c m :=
    Runs.localStep _ rfl (by simp [Code.atom,BinaryOp.eval,c,b,a])
  have st := Runs.store pub macros 62 5 c m
  have addr : (c 62).val = (pub 0).val+13 := by
    change (pub 0 + Fin.ofNat _ 13).val = _
    rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : 13 < 2^w),Nat.mod_eq_of_lt frame]
  have val : c 5 = word w count := by
    have bound := (s 5).isLt
    apply Fin.ext
    rw [word_val _ _ (by omega)]
    simpa [c,b,a] using hc
  rw [addr, val] at st
  have run : Runs pub macros (writeFrame 5 62 63 13) s m _ _ _ := ra.seq (rb.seq (rc.seq st))
  exact ⟨_,_,run,run.cost_le_slots (by decide)⟩

/-- The fixed native compiler lowers every actual data demand, places its seven
addressed words at the start of the output directory, and publishes the number to
frame field 13. Its charge is linear in the number of demands. -/
theorem program_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := layout (readings pub) (readings m)
    (pub 0).val+72 < 2^w → 0 < d.pins.teams → d.pins.stride < 2^w →
    d.output+d.count*7 < 2^w → Separate d (readings m) →
    (∀ i < d.count, RowFits w d (readings m) i) →
    ∃ es t, Runs pub macros program s m es t (publish d pub m) ∧
      traceCost es ≤ setup.slots + d.count*(step.slots+1) + 5 := by
  intro d frame teams stride room sep fits
  obtain ⟨es,a,ra,ca,ha⟩ := setup.runReadOnly pub macros m s (setup_safe _ _ _ frame teams stride)
  let M (i : ℕ) := putWords m d.output (emittedPrefix d m i)
  let Inv (i : ℕ) (s : Bank w) (mt : Memory w) := Prepared d i (readings s) ∧ mt = M i
  have init : Inv 0 a m := ⟨ha ▸ setup_eval _ _ _, rfl⟩
  have next (i : ℕ) (hi : i < d.count) (v : Bank w) (mt : Memory w) (iv : Inv i v mt) :
      ∃ fs z mz, Runs pub macros step v mt fs z mz ∧ Inv (i+1) z mz ∧ traceCost fs ≤ step.slots := by
    obtain ⟨hv,rfl⟩ := iv
    obtain ⟨row,howner,hbank⟩ := prefix_input hi sep
    let r := demandAt (readings m) (d.input+i*7)
    have ok := fits i hi
    have fit' : RowFits w d (readings (M i)) i :=
      ⟨ok.input,by simpa only [M,row] using ok.owner,by simpa only [M,row,hbank] using ok.destination,
        by simpa only [M,row] using ok.source⟩
    have words : (record d (readings (M i)) (demandAt (readings (M i)) (d.input+i*7))).map (word w) = encoded d m i := by
      simp only [M, row, record, howner, hbank, encoded]
    obtain ⟨fs,z,rz,hz,cost⟩ := step_runs pub macros v (M i) hv fit' (by omega)
    rw [words] at rz
    refine ⟨fs,z,_,rz,⟨hz,?_⟩,cost⟩
    simp only [M,emittedPrefix,putWords_append,prefix_length]
  obtain ⟨fs,z,mz,loop,ih,cl⟩ := loop_runs 10 5 step d.count (fun _ => step.slots) Inv
    (fun _ _ _ iv => ⟨iv.1.index,iv.1.input.2.1⟩) next 0 (Nat.zero_le _) a m init
  obtain ⟨gs,t,finish,cf⟩ := finish_runs pub macros z mz d.count ih.1.input.2.1 (by omega)
  rw [ih.2] at loop finish
  refine ⟨_,t,ra.seq (loop.seq finish),?_⟩
  rw [cost_append,cost_append]
  simp only [Nat.Ico_zero_eq_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at cl
  omega

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteLiteral
section


/-! # The physical literal of the signed processor, including distributed RAM advice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM TeamTapeHandoff
open Wires

variable {k reg w r : ℕ}

/-- Prefix consumed after the four startup fields. At the first real processor the
canonical initial frame is supplied by the literal itself. The routing metadata follows. -/
def sitePrefix (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) : List Bool :=
  TeamPublicWords.bytes (TeamSite.Layout.parameters pub H limit burst) ++
    [decide (j.val = 0), decide (j.val+1 = r)] ++
    (if j.val = 0 then start.bits else []) ++
    TeamTapeInputRoute.metadataBits n e (w+1) (primary j) (secondary j)

/-- A single public length suffices for all site prefixes, including the optional
initial frame and both possible virtual indices. -/
def prefixCapacity (r k reg w n : ℕ) : ℕ :=
  (k+8)*w + 2 + frameWidth reg w + (2*Nat.clog 2 (n+1)+1) + 2*(2*Nat.clog 2 r+1)+1

/-- The optional frame and optional secondary row each fit in their declared reservation. -/
theorem sitePrefix_length_le (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) :
    (sitePrefix pub H limit burst start j e n).length ≤ prefixCapacity r k reg w n := by
  cases h : secondary j <;> by_cases hj : j.val = 0 <;>
    simp [sitePrefix, prefixCapacity, TeamPublicWords.bytes_length, frameWidth,
      TeamTapeInputRoute.metadataBits, TeamTapeInputRoute.sizeBits, TeamTapeInputRoute.secondId,
      TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, h, hj, Frame.bits_length] <;> omega

/-- Every processor puts its independent advice bit at the same literal offset, after
all startup data. Remaining arbitrary literal bits follow this designated position. -/
def payload {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) : List Bool :=
  let pref := sitePrefix pub H limit burst start j e n
  pref ++ List.replicate (prefixCapacity r k reg w n - pref.length) false ++ [advice] ++ List.ofFn free

/-- The bit reservation and arbitrary free suffix give one common literal width. -/
theorem payload_length {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free).length = prefixCapacity r k reg w n+1+a := by
  have h := sitePrefix_length_le pub H limit burst start j e n
  simp [payload]
  omega

/-- The fixed literal position contains the chosen advice bit even when the site
omits one or both of the optional metadata fields. -/
theorem payload_advice {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    (payload pub H limit burst start j e n advice free)[prefixCapacity r k reg w n]? = some advice := by
  let pref := sitePrefix pub H limit burst start j e n
  let cap := prefixCapacity r k reg w n
  have hl : (pref ++ List.replicate (cap-pref.length) false).length = cap := by
    have h := sitePrefix_length_le pub H limit burst start j e n
    simp [cap,pref]; omega
  change (((pref ++ List.replicate (cap-pref.length) false) ++ [advice]) ++ List.ofFn free)[cap]? = _
  rw [List.append_assoc, List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

/-- The exactly sized input to the four-field constructor `entryWiring`. -/
def payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  fun i => (payload pub H limit burst start j e n advice free)[i.val]'(by rw [payload_length]; exact i.isLt)

/-- Reading the pinned site-specific fields as one finite bit array recovers their original order. -/
theorem ofFn_payloadBits {a : ℕ} (pub : Fin k → Word w) (H limit burst : Word w) (start : Frame w reg)
    (j : Fin r) (e n : ℕ) (advice : Bool) (free : Fin a → Bool) :
    List.ofFn (payloadBits pub H limit burst start j e n advice free) =
      payload pub H limit burst start j e n advice free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, payload_length]
  · intros; simp [payloadBits]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0287x1
section


-- SOURCE OAI.Computability.BorderVNP.CellPacketSources
section
/-! # Public words and private one-copy site strings in a cell packet

The public shape lists local boxes by ordinal. The initial wiring, relative bit numbers
and row tables of an original site are encoded only in its delivered string. A private
length header delimits the payload within the common public reservation. Repetitions
refer to the ordinal through `Record.box` and do not duplicate the string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open BorderVNP.RoutingISA.CellPacket
open BorderVNP.RoutingISA.CellPacketEncode (packet)
open BorderVNP.CellMacro.Generator (records records_append)

theorem frame_append (xs ys : List ℕ) : packet (xs ++ ys) = packet xs ++ packet ys := by
  simp only [packet, List.map_append, records_append]

/-- All relative wire numbers and tables in one original site, including the factor count. -/
def boxBody (fs : List Factor) : List Bool := packet (fieldList factor fs)

/-- A private site string begins with its true payload length in a fixed-width word.
Its tail is zero-filled to the public description width when read by `siteString`. -/
def siteData (width : ℕ) (fs : List Factor) : List Bool :=
  List.ofFn (fun i : Fin width => (boxBody fs).length.testBit i.val) ++ boxBody fs

/-- Original private string at the width reserved by the delivery directory. -/
def siteString {description : ℕ} (width : ℕ) (fs : List Factor) (b : Fin description) : Bool :=
  ((siteData width fs)[b.val]?).getD false

/-- Meaningful box bytes in the delivered reservation. A separate tally list may use
the rest of that reservation. -/
def Delivered {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor) : Prop :=
  ∀ b : Fin description, b.val < (siteData width fs).length → mem (slot + b.val) = (siteString width fs b).toNat

/-- The native opaque chunk reads its header and unpadded body from the delivered site.
No public descriptor exposes the used length. -/
theorem box_stored {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor)
    (sent : Delivered (description := description) mem slot width fs)
    (room : width + (boxBody fs).length ≤ description) (fits : (boxBody fs).length < 2^width) :
    (Chunk.box slot width (boxBody fs)).Stored mem := by
  refine ⟨fits, fun i => ?_, fun i => ?_⟩
  · have h := sent ⟨i.val,by have := i.isLt; omega⟩ (by simp [siteData]; have := i.isLt; omega)
    simpa [siteString,siteData,List.getElem?_append_left, i.isLt] using h
  · have h := sent ⟨width+i.val,by have := i.isLt; omega⟩ (by simp [siteData])
    simpa [siteString,siteData,List.getElem?_append_right, i.isLt,Nat.add_assoc] using h

/-- Public blocks include shape words, profile records and any fixed crossing boxes.
An original bottom box is named only by its private-delivery key. -/
inductive Part (Site : Type) where
  | publicWords (xs : List ℕ)
  | original (site : Site)

/-- Words specified by geometry, excluding the contents of original site boxes. -/
def Part.publicBuffer {Site : Type} : Part Site → List ℕ
  | .publicWords xs => xs
  | .original _ => []

/-- The expected encoded stream of a single part. -/
def Part.denote {Site : Type} (fs : Site → List Factor) : Part Site → List Bool
  | .publicWords xs => packet xs
  | .original j => boxBody (fs j)

/-- Native chunks in final stream order. Only public groups consume addresses from the
public word buffer. Every original box descriptor uses the common header width. -/
def chunks {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor) :
    ℕ → List (Part Site) → List Chunk
  | _, [] => []
  | a, .publicWords xs :: ps => .words a xs :: chunks slot width fs (a + xs.length) ps
  | a, .original j :: ps => .box (slot j) width (boxBody (fs j)) :: chunks slot width fs a ps

/-- Changing arbitrary private wiring or table data does not alter any word of the
public descriptor array. -/
theorem descriptors_private {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs gs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    descriptors (chunks slot width fs base parts) = descriptors (chunks slot width gs base parts) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks, descriptors,List.flatMap_cons,Chunk.descriptor] at ih ⊢ <;> rw [ih]

/-- Each source meets the actual native reader's memory precondition. The required
inputs are a packed public word buffer and per-site delivery at its original slot. -/
theorem chunks_stored {Site : Type} {description : ℕ} (mem : ℕ → ℕ) (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (sent : ∀ j, Part.original j ∈ parts → Delivered (description := description) mem (slot j) width (fs j))
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description)
    (fits : ∀ j, (boxBody (fs j)).length < 2^width)
    (pub : WordsAt mem base (parts.flatMap Part.publicBuffer)) :
    ∀ c ∈ chunks slot width fs base parts, c.Stored mem := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons p ps ih =>
    intro c hc
    cases p with
    | publicWords xs =>
      change WordsAt mem base (xs ++ ps.flatMap Part.publicBuffer) at pub
      rcases List.mem_cons.mp hc with rfl | h
      · exact pub.left
      · exact ih _ (fun j hj => sent j (List.mem_cons_of_mem _ hj)) pub.right _ h
    | original j =>
      rcases List.mem_cons.mp hc with rfl | h
      · exact box_stored mem _ _ _ (sent j List.mem_cons_self) (room j) (fits j)
      · exact ih _ (fun k hk => sent k (List.mem_cons_of_mem _ hk)) pub _ h

theorem chunks_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    (chunks slot width fs base parts).flatMap Chunk.bits = parts.flatMap (Part.denote fs) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks,List.flatMap_cons,Chunk.bits,Part.denote,ih]

/-- A box ordinal denotes either a fixed public crossing box or an original site box. -/
abbrev Box (Site : Type) := List Factor ⊕ Site

/-- Resolve a box ordinal to its one-copy factors. -/
def factors {Site : Type} (fs : Site → List Factor) : Box Site → List Factor := Sum.elim id fs

/-- Public words for a fixed box, or one opaque slice for an original site. -/
def boxPart {Site : Type} : Box Site → Part Site
  | .inl fs => .publicWords (fieldList factor fs)
  | .inr j => .original j

/-- The cell's canonical ordered chunk schedule. Box IDs in `rows` refer to indices
in `boxes`, independently of the processor or source-slot numbering. -/
def plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) : List (Part Site) :=
  .publicWords [privateWires,boxes.length] :: boxes.map boxPart ++
    [.publicWords (fieldList record rows ++ fieldList vector reports)]

theorem box_parts {Site : Type} (fs : Site → List Factor) (boxes : List (Box Site)) :
    (boxes.map boxPart).flatMap (Part.denote fs) =
      packet ((boxes.map (factors fs)).flatMap (fieldList factor)) := by
  induction boxes with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [boxPart,factors,Part.denote,boxBody,frame_append,ih]

/-- The physical assembly yields exactly the bit input of `CellSparse.Packet`, including
private local relative indices, public repeat counts, and multiplicity-bit addresses. -/
theorem packet_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) (base : ℕ) :
    (chunks slot width fs base (plan privateWires boxes rows reports)).flatMap Chunk.bits =
      bits ⟨boxes.map (factors fs),rows,reports⟩ privateWires := by
  rw [chunks_bits]
  simp only [plan, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
    Part.denote, box_parts, bits, words, List.cons_append, List.nil_append, List.length_map, fieldList]
  change packet [_,_] ++ (_ ++ _) = packet _
  simp only [← frame_append, List.cons_append, List.nil_append, List.append_assoc]

/-- Original private IDs in the schedule, in order. -/
def privateKeys {Site : Type} (parts : List (Part Site)) : List Site :=
  parts.filterMap fun | .original j => some j | .publicWords _ => none

/-- Each original site entry appears once per box ordinal regardless of how many rows
and copies refer to that ordinal. -/
theorem privateKeys_plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site))
    (rows : List Record) (reports : List (List ℕ)) :
    privateKeys (plan privateWires boxes rows reports) = boxes.filterMap Sum.getRight? := by
  simp only [privateKeys, plan, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    List.filterMap_nil, List.append_nil]
  congr 1
  funext b; cases b <;> rfl

/-- Public slot order assigns every original site of the cell one box ordinal. -/
def cellSites (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell : ℕ) : List (Fin entries) :=
  (List.finRange entries).filter fun j => decide ((placed j.val).1 = cell)

/-- The bottom bundles' site directory never requests a private site twice. -/
theorem privateKeys_once (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell privateWires : ℕ)
    (paid : List (List Factor)) (rows : List Record) (reports : List (List ℕ)) :
    (privateKeys (plan privateWires (paid.map Sum.inl ++ (cellSites entries placed cell).map Sum.inr)
      rows reports)).Nodup := by
  rw [privateKeys_plan]
  simp [List.filterMap_map, Function.comp_def, Sum.getRight?,cellSites]
  exact (List.nodup_finRange entries).filter _

/-- Sparse reader work charged to each public word block and once per original site.
The box term uses the padded description cap, independent of all repeat counts. -/
theorem chunks_work_le {Site : Type} (slot : Site → ℕ) (width description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description) :
    ((chunks slot width fs base parts).map (Chunk.work w)).sum ≤
      (parts.map (fun | .publicWords xs => 60*(xs.length+1)*(w+1)
                      | .original _ => 60*(description+1))).sum := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | publicWords xs => exact Nat.add_le_add_left (ih _) _
    | original j => exact Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.succ_le_succ (room j))) (ih _)

/-- A public cap on the original bodies gives a single common header and padded
description width, chosen independently of the private wiring. -/
theorem siteData_room (fs : List Factor) (cap : ℕ) (bounded : (boxBody fs).length ≤ cap) :
    (siteData cap.size fs).length ≤ cap.size + cap ∧ (boxBody fs).length < 2^cap.size := by
  exact ⟨by simpa [siteData] using bounded,bounded.trans_lt (Nat.lt_size_self cap)⟩

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteWords
section
/-! # Public site and cell words in their stable geometry order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box Part boxPart plan)

variable {C : ℕ} {S Orig : Type}

/-- Annotate each public word by its cell owner before stable geometry sorting. -/
def tag (c : Fin C) (xs : List ℕ) : List (Fin C × ℕ) := xs.map (Prod.mk c)

/-- Extract one cell's public words, preserving raw ordinal order. -/
def select (c : Fin C) (rows : List (Fin C × ℕ)) : List ℕ :=
  rows.filterMap fun r => if r.1 = c then some r.2 else none

@[simp] theorem select_append (c : Fin C) (xs ys : List (Fin C × ℕ)) :
    select c (xs++ys) = select c xs ++ select c ys := List.filterMap_append

@[simp] theorem select_tag (c a : Fin C) (xs : List ℕ) :
    select c (tag a xs) = if a=c then xs else [] := by
  induction xs with
  | nil => simp [select,tag]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [select,tag,h] at ih ⊢

/-- One list of consecutive geometry words per site, assigned to its selected cell. -/
def siteRows (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) : List (Fin C × ℕ) :=
  sites.flatMap fun s => tag (owner s) (emit s)

/-- Keep exactly the sites of this cell in their original order. -/
def owned (c : Fin C) (owner : S → Fin C) (sites : List S) := sites.filter fun s => decide (owner s = c)

/-- Filtering the native geometry source restricts the underlying site list. -/
theorem select_sites (c : Fin C) (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    select c (siteRows owner emit sites) = (owned c owner sites).flatMap emit := by
  induction sites with
  | nil => rfl
  | cons s sites ih =>
    change select c (tag (owner s) (emit s) ++ siteRows owner emit sites) = _
    rw [select_append,select_tag,ih]
    by_cases hs : owner s = c <;> simp [owned,hs]

/-- One public field sequence per geometric cell. -/
def cellRows (emit : Fin C → List ℕ) := siteRows id emit (List.finRange C)

theorem filter_one (c : Fin C) (xs : List (Fin C)) (nodup : xs.Nodup) :
    owned c id xs = if c ∈ xs then [c] else [] := by
  induction xs with
  | nil => simp [owned]
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nodup
    have tail := ih rest
    simp only [owned,id_eq] at tail ⊢
    by_cases same : a=c
    · subst a; simp [tail,fresh]
    · simp [same,Ne.symm same,tail]

/-- The public section for a named cell occurs exactly once. -/
theorem select_cells (c : Fin C) (emit : Fin C → List ℕ) :
    select c (cellRows emit) = emit c := by
  rw [cellRows,select_sites,filter_one _ _ (List.nodup_finRange C)]
  simp

/-- A public known box contributes its factor count and compact factors. Opaque
original boxes contribute a private delivery descriptor and zero public words. -/
def boxWords (boxes : List (Box Orig)) : List ℕ :=
  (boxes.map boxPart).flatMap CellSparse.Packet.Source.Part.publicBuffer

private theorem boxWords_append (xs ys : List (Box Orig)) :
    boxWords (xs++ys) = boxWords xs ++ boxWords ys := by simp [boxWords]

private theorem boxWords_flatMap (box : S → List (Box Orig)) (xs : List S) :
    boxWords (xs.flatMap box) = xs.flatMap fun s => boxWords (box s) := by
  induction xs with
  | nil => rfl
  | cons s xs ih => simp only [List.flatMap_cons,boxWords_append,ih]

/-- The stable public streams are emitted by cell headers, original-site boxes,
cell row counts, original-site records and cell reports, in this order. -/
structure Directory (S Orig : Type) (C : ℕ) where
  /-- Original sites in the geometry source order. -/
  sites : List S
  /-- Current cell of each original site. -/
  owner : S → Fin C
  /-- Known public boxes and delivered opaque boxes at the site. -/
  boxes : S → List (Box Orig)
  /-- Compact public row records emitted by the site. -/
  rows : S → List Record
  /-- Private assignment bank length of each cell. -/
  privateWires : Fin C → ℕ
  /-- Multiplicity address vectors reported by each cell. -/
  reports : Fin C → List (List ℕ)

/-- Merged box ordinal list for the selected cell. -/
def Directory.cellBoxes (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.boxes

/-- Merged row list, in exactly the original geometry site order. -/
def Directory.cellRecords (D : Directory S Orig C) (c : Fin C) :=
  (owned c D.owner D.sites).flatMap D.rows

/-- Two scalar header words per cell. -/
def Directory.headers (D : Directory S Orig C) :=
  cellRows fun c => [D.privateWires c,(D.cellBoxes c).length]

/-- Public portion of the original box records. -/
def Directory.boxRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => boxWords (D.boxes s)) D.sites

/-- The leading count for each merged cell record list. -/
def Directory.counts (D : Directory S Orig C) :=
  cellRows fun c => [(D.cellRecords c).length]

/-- Actual per-site sparse row words, with no repeated merged-list count. -/
def Directory.recordRows (D : Directory S Orig C) :=
  siteRows D.owner (fun s => (D.rows s).flatMap record) D.sites

/-- Cell report count followed by the public report address vectors. -/
def Directory.reportRows (D : Directory S Orig C) :=
  cellRows fun c => fieldList vector (D.reports c)

/-- Public geometry word payload in fixed raw ordinal order. -/
def Directory.words (D : Directory S Orig C) :=
  D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows

/-- Stable sorting by cell extracts exactly the natural-word input of the canonical
sparse packet, including its merged lengths, without any private site table. -/
theorem Directory.select_words (D : Directory S Orig C) (c : Fin C) :
    select c D.words = (plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c)
      (D.reports c)).flatMap CellSparse.Packet.Source.Part.publicBuffer := by
  simp only [Directory.words,Directory.headers,Directory.boxRows,Directory.counts,Directory.recordRows,
    Directory.reportRows,select_append,select_cells,select_sites,plan,List.flatMap_cons,List.flatMap_append,
    List.flatMap_nil,List.append_nil,CellSparse.Packet.Source.Part.publicBuffer]
  change [_,_] ++ _ ++ [_] ++ _ ++ _ = [_,_] ++ (boxWords _ ++ _)
  rw [Directory.cellBoxes,boxWords_flatMap]
  simp [Directory.cellRecords,List.flatMap_assoc,fieldList]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketSourceSize
section
/-! # Word, bit and instruction budgets for a mixed public and private packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket

/-- Each scheduled part emits one chunk descriptor, regardless of its source length. -/
theorem chunks_length {Site : Type} (slot : Site → ℕ) (H : ℕ) (fs : Site → List Factor)
    (parts : List (Part Site)) (base : ℕ) :
    (chunks slot H fs base parts).length = parts.length := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [chunks, ih]

/-- Public words are charged at their physical width. Every private body is charged
once to the width of the padded site description. -/
theorem chunks_bits_length_le {Site : Type} {w : ℕ} (m : Memory w) (slot : Site → ℕ)
    (H description : ℕ) (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description)
    (pub : WordsAt (readings m) base (parts.flatMap Part.publicBuffer)) :
    ((chunks slot H fs base parts).flatMap Chunk.bits).length ≤
      (2*w+2)*(parts.flatMap Part.publicBuffer).length + description*(privateKeys parts).length := by
  induction parts generalizing base with
  | nil => simp [chunks, privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      change WordsAt (readings m) base (xs ++ ps.flatMap Part.publicBuffer) at pub
      have bounded (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
        have h := pub.left ⟨i,hi⟩
        exact h.symm.trans_lt (m (base+i)).isLt
      have head := CellPacketEncode.packet_length_le xs bounded
      have tail := ih _ pub.right
      change (CellPacketEncode.packet xs ++
        (chunks slot H fs (base+xs.length) ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(xs ++ ps.flatMap Part.publicBuffer).length + description*(privateKeys ps).length
      rw [List.length_append,List.length_append,Nat.mul_add,Nat.add_assoc]
      exact Nat.add_le_add (by simpa only [Nat.mul_comm] using head) tail
    | original j =>
      have tail := ih base pub
      change (boxBody (fs j) ++ (chunks slot H fs base ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(ps.flatMap Part.publicBuffer).length + description*((privateKeys ps).length+1)
      rw [List.length_append,Nat.mul_add,Nat.mul_one]
      have head := room j
      omega

/-- Total reader work from the public word mass, the number of chunks and the
number of separately delivered private descriptions. -/
theorem chunks_work_total_le {Site : Type} (slot : Site → ℕ) (H description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description) :
    ((chunks slot H fs base parts).map (Chunk.work w)).sum ≤
      60*((w+1)*((parts.flatMap Part.publicBuffer).length+parts.length) +
        (description+1)*(privateKeys parts).length) := by
  apply (chunks_work_le slot H description w fs parts base room).trans
  induction parts with
  | nil => simp [privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.length_append,
        List.length_cons]
      change 60*(xs.length+1)*(w+1) + _ ≤
        60*((w+1)*(xs.length + (ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*(privateKeys ps).length)
      nlinarith only [ih]
    | original j =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.nil_append,
        List.length_cons]
      change 60*(description+1) + _ ≤
        60*((w+1)*((ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*((privateKeys ps).length+1))
      nlinarith only [ih,Nat.zero_le w]

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySiteOffsets
section
/-! # Stable source ordinals for the public parts of a sparse cell packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- A source ordinal accompanied by its cell tag and count of preceding local words.
The inverse stable sorting permutation sends this ordinal to the corresponding offset
in the cell's compact word interval. -/
structure Position (raw : List (Fin C × ℕ)) (c : Fin C) (prior : ℕ) where
  /-- Global ordinal in the unsorted public stream. -/
  ordinal : Fin raw.length
  /-- The row is routed to the stated cell. -/
  owner : raw[ordinal.val].1 = c
  /-- Earlier words of this cell count its local offset. -/
  rank : (select c (raw.take ordinal.val)).length = prior

/-- A public chunk, with the first and last word of its local interval selected
by their original source ordinals. -/
structure Span (raw : List (Fin C × ℕ)) (c : Fin C) (prior size : ℕ) where
  /-- First word at local offset `prior`. -/
  first : Position raw c prior
  /-- Last word at local offset `prior+size-1`. -/
  last : Position raw c (prior+size-1)

/-- Index one word of a contiguous raw group. Its local index adds the count of
earlier words with the same cell tag. -/
def position {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (i : Fin xs.length) : Position raw c ((select c pre).length+i.val) := by
  subst raw
  have ht : (tag c xs).length = xs.length := by simp [tag]
  let k : Fin (pre++tag c xs++post).length := ⟨pre.length+i.val,by simp only [List.length_append,ht]; have := i.isLt; omega⟩
  refine ⟨k,?_,?_⟩
  · have bound : pre.length+i.val < (pre++tag c xs).length := by
      simp only [List.length_append,ht]; have := i.isLt; omega
    change (((pre++tag c xs)++post)[pre.length+i.val]'(by simp only [List.length_append,ht]; have := i.isLt; omega)).1 = c
    simp only [List.getElem_append_left bound,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    simp [tag]
  · have upper : pre.length+i.val ≤ (pre++tag c xs).length := by simp only [List.length_append,ht]; have := i.isLt; omega
    have eq : (pre++tag c xs++post).take (pre.length+i.val) = pre++tag c (xs.take i.val) := by
      rw [List.take_append_of_le_length upper,List.take_append]
      simp [tag]
    change (select c ((pre++tag c xs++post).take (pre.length+i.val))).length = _
    rw [eq,select_append,select_tag]
    simp

/-- The two stable source ordinals for any nonempty contiguous public group. -/
def span {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (nonempty : 0 < xs.length) : Span raw c (select c pre).length xs.length := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_zero] using position c pre xs post split ⟨0,nonempty⟩
  · have eq : (select c pre).length+(xs.length-1) = (select c pre).length+xs.length-1 := by omega
    simpa only [eq] using position c pre xs post split ⟨xs.length-1,by omega⟩

/-- All site blocks preceding and following a selected original source index. -/
theorem siteRows_split (owner : S → Fin C) (emit : S → List ℕ) (ss : List S) (i : Fin ss.length) :
    siteRows owner emit ss = siteRows owner emit (ss.take i.val) ++
      tag (owner ss[i.val]) (emit ss[i.val]) ++ siteRows owner emit (ss.drop (i.val+1)) := by
  have h := congrArg (siteRows owner emit) (List.take_append_drop i.val ss)
  rw [List.drop_eq_getElem_cons i.isLt] at h
  simpa only [siteRows,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h.symm

theorem finRange_split (emit : Fin C → List ℕ) (c : Fin C) :
    cellRows emit = siteRows id emit ((List.finRange C).take c.val) ++ tag c (emit c) ++
      siteRows id emit ((List.finRange C).drop (c.val+1)) := by
  simpa [cellRows] using siteRows_split id emit (List.finRange C) ⟨c.val,by simp⟩

/-- Earlier scalar sections of other cells have zero contribution to this cell. -/
theorem cell_prefix_empty (emit : Fin C → List ℕ) (c : Fin C) :
    select c (siteRows id emit ((List.finRange C).take c.val)) = [] := by
  rw [select_sites]
  have eq : owned c id ((List.finRange C).take c.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [id_eq,decide_eq_true_eq]
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
    have less : j < c.val := by simpa [List.length_take,Nat.min_eq_left c.isLt.le] using hj
    have val : x.val = j := by rw [←he]; simp
    exact fun same => less.ne (val.symm.trans (congrArg Fin.val same))
  rw [eq]; rfl

/-- Positions of the two initial words, independent of all original box lengths. -/
def Directory.headerSpan (D : Directory S Orig C) (c : Fin C) : Span D.words c 0 2 := by
  let emit := fun a : Fin C => [D.privateWires a,(D.cellBoxes a).length]
  let pre := siteRows id emit ((List.finRange C).take c.val)
  let post := siteRows id emit ((List.finRange C).drop (c.val+1)) ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows
  have split : D.words = pre++tag c (emit c)++post := by
    simp only [Directory.words,Directory.headers,finRange_split emit c,pre,post,emit,List.append_assoc]
  have empty : (select c pre).length = 0 := by rw [cell_prefix_empty]; rfl
  exact empty ▸ span c pre (emit c) post split (by simp [emit])

/-- The source ordinal of a known box is obtained by summing only the public words
of earlier source sites and earlier boxes of this site. Original opaque boxes emit zero
public words and are addressed directly at their delivery slot. -/
def Directory.boxSpan (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (publicBox : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    let c := D.owner D.sites[i.val]
    let pre := D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i.val) ++
      tag c (boxWords ((D.boxes D.sites[i.val]).take j.val))
    Span D.words c (select c pre).length (fieldList factor fs).length := by
  intro c pre
  let boxes := D.boxes D.sites[i.val]
  let xs := fieldList factor fs
  let post := tag c (boxWords (boxes.drop (j.val+1))) ++
    siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.drop (i.val+1)) ++ D.counts ++ D.recordRows ++ D.reportRows
  have bs : boxWords boxes = boxWords (boxes.take j.val) ++ xs ++ boxWords (boxes.drop (j.val+1)) := by
    conv_lhs => rw [←List.take_append_drop j.val boxes,List.drop_eq_getElem_cons j.isLt]
    rw [show boxes[j.val] = Sum.inl fs from publicBox]
    simp [boxWords,boxPart,CellSparse.Packet.Source.Part.publicBuffer,xs,boxes,List.append_assoc]
  have split : D.words = pre++tag c xs++post := by
    rw [Directory.words,Directory.boxRows,siteRows_split _ _ _ i,bs]
    simp [pre,post,tag,c,boxes,List.append_assoc]
  exact span c pre xs post split (by simp [xs,fieldList])

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0281x1
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare
section
/-!
# Complete physical staging from the delivered advice and source bits

The deterministic prefix performs the actual literal-bit packing, header
reads and indirect gathers. Its post-state has the exact circuit and query
required by the fixed reader, independently of all initial scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Separated physical source and destination regions for a fixed payload.
The locations may be before or after either writable interval. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (v k w : ℕ) : Prop where
  /-- All valuation words precede the decoded literal region. -/
  valuation : gateBase base u v + k ≤ start
  /-- End of the packed word region, including the gather list. -/
  packed : start+(6+3*k+u) < 2^w
  /-- End of the source bit stream in the physical memory. -/
  denseFit : dense+(6+3*k+u)*w < 2^w
  /-- Packed output words cannot overwrite unread literal bits. -/
  denseSeparate : dense+(6+3*k+u)*w ≤ start ∨ start+(6+3*k+u) ≤ dense
  /-- Query source addresses fit the actual address bank. -/
  sourceFit : ∀ i, src i < 2^w
  /-- The query gather never overwrites an unread query source. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- The advice unpack never overwrites a query source. -/
  sourcePacked : ∀ i, src i < start ∨ start+(6+3*k+u) ≤ src i

/-- Precise instruction cost before the first verifier instruction. -/
def prepareTicks (u k w : ℕ) := 15 + DiagonalTallyBits.ticks (6+3*k+u) w + 12 + 11 + 7*u + 1

private theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

private theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMStagedCount
section
/-!
# The advised residue trace count on the delivered literal bits

The deterministic staging trace prefixes every accepting verifier trace
once. Splitting a returning path at the first verifier instruction recovers
both parts uniquely, including all previous-word probes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ}

/-- Accepting native event histories for the entry reader including all of its staging code. -/
def StagedPaths (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {es : List (TeamRAM.Event w) //
    TeamRAM.execute (stagedReader.program.fetch pub mac) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es}

/-- Removing the uniquely executed staging prefix preserves every native path. -/
noncomputable def prefixEquiv {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (prep : Runs pub mac prepare s m es t mt) :
    Paths pub mac t mt ≃ StagedPaths pub mac s m := by
  let f (z : Paths pub mac t mt) : StagedPaths pub mac s m := ⟨es++z.val,by
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := reader) (by decide)).mp z.property
    exact (show Runs pub mac stagedReader s m (es++z.val) q mq from .seq prep r).execute⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (List.append_cancel_left (congrArg Subtype.val he))
  · intro z
    obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp z.property
    obtain ⟨t',mt',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
    exact ⟨⟨tail,rest.execute⟩,Subtype.ext he.symm⟩

/-- The fully staged reader counts the Boolean verifier on its true query.
Only actually delivered individual literal bits and source words are required
in the initial memory. All ordinary scratch registers may be arbitrary. -/
theorem staged_count (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    (Nat.card (StagedPaths pub mac s m) : ℤ) =
      ∑ y : Fin v → Bool, if c.eval (Sum.elim x y) then (1 : ℤ) else 0 := by
  obtain ⟨z,mz,⟨_,prep,_⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  rw [← Nat.card_congr (prefixEquiv prep)]
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  exact native_count pub mac base (start+6) c x z mz hfit ready query advice

/-- Every accepted staged path has the exact clock, positive sign and
the same private binary choices as its verifier witness. -/
theorem staged_trace (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) (path : StagedPaths pub mac s m) :
    ∃ y : Fin v → Bool, c.eval (Sum.elim x y) = true ∧
      TraceOK path.val (List.ofFn y) (prepareTicks u k w + ticks k v) := by
  obtain ⟨z,mz,⟨ps,prep,tp⟩,ready,query,advice⟩ := prepare_runs pub mac s m base start dense src c x
    L hpub hframe hbits hsrc
  obtain ⟨⟨q,mq,r⟩,_⟩ := (Code.execute_iff_runs (c := stagedReader) (by decide)).mp path.property
  obtain ⟨z',mz',pre,tail,he,hr,rest⟩ := Runs.seq_iff.mp r
  obtain ⟨rfl,rfl,rfl⟩ := prep.unique_of_deterministic (by decide) hr
  have hfit : (frame base (start+6) c).fits w := by
    refine ⟨L.valuation.trans (Nat.le_add_right _ _),?_⟩
    have := L.packed
    change start+6+3*k < _; omega
  obtain ⟨y,hy,ht⟩ := reader_complete pub mac base (start+6) c x z mz hfit ready query advice rest.execute
  exact ⟨y,hy,he ▸ (tp.append ht)⟩

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAEvaluator
section
/-! # Linking the signed diagonal evaluator's word instructions

The header reader leaves the saved branch bit at the address in register 9.
The unit branch tests all exterior words and the advised distinguished pin.
The evaluation branch performs the public placement, delivery and routing
passes before preparing owned-cell arguments and tallying their exponents.
The residue entry circuit is invoked once by team zero.

The assembler takes static finite instruction fragments for the description
transforms. Each one is inserted into the single instruction table. The
lemmas in this file concern this linkage and its native branch semantics.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM

/-- Only the team holding the matrix pins evaluates the final entry. -/
def leadEntry : Code := .block [
  readFrame 59 62 63 0, .constant 58 0, .ifEq 59 58 DiagonalResidueRAM.stagedReader .nop]

/-- The unit has no private choices. The whole exterior assignment is zero
and the distinguished team's column pin must equal the advised column. -/
def unit : Code := .seq unitLinks checkIdentityPins

/-- Public intervals become physical table entries; each team checks its
unused positions and both relay legs before receiving its local bit inputs. -/
def route : Code := .block [scheduleTable, checkPadding, checkRelays, transmitRanges]

/-- The evaluation path, in order of the concrete read and write dependencies.
The instruction fragments compute epoch placements, cube groups and transmission
intervals, local packet and cell arguments, and the verified occurrence records. -/
def evaluate (epochs groups arguments occurrences : Code) : Code := .block [
  preparePins, epochs, Packing.Directory.ISA.program, groups, route, arguments,
  callOwnedCells, occurrences, DiagonalTallyRAM.complete, leadEntry]

/-- Load the branch word saved by the broadcast scan, then take its unique
branch. The preceding reference scan has already checked the word is Boolean. -/
def select (eval : Code) : Code := .seq (.load 10 9) (.ifEq 10 0 unit eval)

/-- Assemble all fixed code and the public initialization into one word program. -/
def assemble (frame epochs groups arguments occurrences : Code) : Code := .block [
  bootFrame, readLiteralAdvice, frame, readBroadcast, select (evaluate epochs groups arguments occurrences)]

/-- The one physical memory read preceding the branch, including its actual value. -/
def branchRead {w : ℕ} (addr : ℕ) (m : Memory w) : TeamRAM.Event w :=
  ⟨.ordinary (some (addr,none)), [m addr], [], .plus⟩

/-- On the saved broadcast, running the selector amounts to two fixed unsigned
ticks followed by precisely the selected branch. This preserves the full trace,
including every private choice made in the evaluation branch. -/
theorem select_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (eval : Code) (s : Bank w) (m : Memory w)
    (stable : f.Stable (readings s)) {es t mt} :
    Runs pub macros (select eval) s m es t mt ↔
      ∃ rest, es = branchRead f.dst m :: tick w :: rest ∧
        Runs pub macros (if (m f.dst).val = 0 then unit else eval)
          (Function.update s 10 (m f.dst)) m rest t mt := by
  have dst : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have zero : (s 0).val = 0 := stable.1
  have first := Runs.load pub macros 10 9 s m
  rw [dst] at first
  let z := Function.update s 10 (m f.dst)
  have guard : z 10 = z 0 ↔ (m f.dst).val = 0 := by
    simp only [z,Function.update_self,Function.update_of_ne (by decide : (0 : Reg) ≠ 10)]
    rw [←Fin.val_inj,zero]
  constructor
  · intro run
    obtain ⟨u,mu,fs,gs,rfl,load,branch⟩ := Runs.seq_iff.mp run
    obtain ⟨rfl,rfl,rfl⟩ := load.unique_of_deterministic rfl first
    obtain ⟨rest,rfl,body⟩ := CellDispatch.eq_split branch
    exact ⟨rest,rfl,by simpa only [←guard] using body⟩
  · rintro ⟨rest,rfl,run⟩
    exact first.seq (Runs.ifEq (by simpa only [←guard] using run))

/-- The linked table has no early accept instruction if all its static
description-transform fragments return normally. -/
theorem assemble_withoutAccept {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) :
    (assemble frame epochs groups arguments occurrences).withoutAccept = true := by
  have boot : bootFrame.withoutAccept = true := by decide
  have advice : readLiteralAdvice.withoutAccept = true := by decide
  have broadcast : readBroadcast.withoutAccept = true := by decide
  have pin : preparePins.withoutAccept = true := by decide
  have dirs : Packing.Directory.ISA.program.withoutAccept = true := by decide
  have routed : route.withoutAccept = true := by decide
  have cells : callOwnedCells.withoutAccept = true := by decide
  have tally : DiagonalTallyRAM.complete.withoutAccept = true := by decide
  have lead : leadEntry.withoutAccept = true := by decide
  have one : unit.withoutAccept = true := by decide
  simp only [assemble, select, evaluate, Code.block, Code.withoutAccept,
    boot,advice,broadcast,pin,dirs,routed,cells,tally,lead,one,hf,he,hg,ha,ho,Bool.and_self]

/-- Every accepting execution of the assembled fixed opcode table follows its
prescribed stages from program counter zero, with its exact choice tape. -/
theorem execute_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {frame epochs groups arguments occurrences : Code}
    (hf : frame.withoutAccept = true) (he : epochs.withoutAccept = true)
    (hg : groups.withoutAccept = true) (ha : arguments.withoutAccept = true)
    (ho : occurrences.withoutAccept = true) {s : Bank w} {m bits es} :
    let c := assemble frame epochs groups arguments occurrences
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros c s m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (assemble_withoutAccept hf he hg ha ho)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnit
section
/-! # The unit branch of the native diagonal evaluator

The branch first checks every incident exterior word and then, on team zero, compares
the true secondary pin with the advised distinguished column. It contributes one
positive accepting trace precisely when both physical tests hold.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Compose two actual read-only checks. The second starts in the registers returned
by the first and sees the same complete physical memory. -/
theorem NativeLinkCheck.seq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {ca cb : ℕ} {A B : Prop}
    (ha : NativeLinkCheck pub macros a s m ca A)
    (hb : ∀ t, NativeLinkCheck pub macros b t m cb B) :
    NativeLinkCheck pub macros (.seq a b) s m (ca+cb) (A ∧ B) := by
  constructor
  · rintro ⟨hA,hB⟩
    obtain ⟨fs,u,r,ct⟩ := ha.complete hA
    obtain ⟨gs,v,r',ct'⟩ := (hb u).complete hB
    exact ⟨_,v,r.seq r', (Transmission.cost_append fs gs).trans_le (Nat.add_le_add ct ct')⟩
  · intro es t mt r
    obtain ⟨u,mu,fs,gs,_,first,next⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,hA⟩ := ha.sound first
    obtain ⟨hm,hB⟩ := (hb u).sound next
    exact ⟨hm,hA,hB⟩

namespace Evaluator

open Pins

/-- The actual physical condition checked on the unit branch. -/
def UnitTest (f : BroadcastFrame) (L : Layout) (m : Memory w) : Prop :=
  (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) ∧ IdentityMatches L m

/-- Charged ticks for the exterior scan and the pin comparison. -/
def unitBudget (f : BroadcastFrame) (L : Layout) : ℕ :=
  f.linkCheckTicks (headerSetup.slots+1) 1 + (pinSetup.slots + 2 + L.width*(1+identityPinStep.slots))

/-- The entire unit branch validates the incident link blocks and the advised H* test in
the actual RAM image, with a concrete tick budget and exact memory preservation. -/
theorem unit_check (f : BroadcastFrame) (L : Layout) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (frame : Frame L (readings pub) (readings m)) (hframe : readings pub 0 + 24 < 2^w)
    (ht : 0 < L.teams) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (pins : L.team = 0 → IdentityFits L w) :
    NativeLinkCheck pub macros unit s m (unitBudget f L) (UnitTest f L m) := by
  apply (unitLinks_check f pub macros s m image fit).seq
  intro t
  constructor
  · exact checkIdentityPins_run L pub macros m t frame hframe ht hs hc pins
  · intro fs u mu r
    exact ⟨(checkIdentityPins_effects L pub macros m t frame hframe ht hs hc pins r).1,
      (checkIdentityPins_iff L pub macros m t frame hframe ht hs hc pins).mp ⟨fs,u,mu,r⟩⟩

/-- Actual accepting native paths, including the chronological word used by each fetch. -/
def NativeAccepts (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (List Bool) × List (TeamRAM.Event w) //
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m z.1 = some z.2}

/-- A deterministic table with a single final accepting continuation has at most
one actual accepting tape and event list at fixed input registers and memory. -/
theorem nativeAccepts_subsingleton {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Subsingleton (NativeAccepts c pub macros s m) := by
  constructor
  rintro ⟨⟨b,fs⟩,hb⟩ ⟨⟨b',fs'⟩,hb'⟩
  obtain ⟨⟨u,mu,rr⟩,be⟩ := (Code.execute_iff_runs ha).mp hb
  change fs.map TeamRAM.Event.choices = b at be
  obtain ⟨⟨v,mv,rr'⟩,be'⟩ := (Code.execute_iff_runs ha).mp hb'
  change fs'.map TeamRAM.Event.choices = b' at be'
  subst b; subst b'
  have same : fs = fs' := (rr.unique_of_deterministic det rr').1
  exact Subtype.ext (by simp only [same])

/-- The cardinality of a deterministic native check is its zero-one acceptance indicator. -/
theorem native_check_card {c : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (chk : NativeLinkCheck pub macros c s m bound test)
    (det : c.deterministic = true) (ha : c.withoutAccept = true) :
    Nat.card (NativeAccepts c pub macros s m) = if test then 1 else 0 := by
  have sub : Subsingleton (NativeAccepts c pub macros s m) := nativeAccepts_subsingleton det ha
  by_cases ht : test
  · rw [ite_eq_left ht, Nat.card_eq_one_iff_unique]
    obtain ⟨bs,es,run⟩ := (chk.execute_iff ha).mpr ht
    exact ⟨sub, ⟨⟨⟨bs,es⟩,run⟩⟩⟩
  · rw [ite_eq_right ht]
    have : IsEmpty (NativeAccepts c pub macros s m) :=
      ⟨fun z => ht ((chk.execute_iff ha).mp ⟨z.val.1,z.val.2,z.property⟩)⟩
    simp

/-- The returning unit trace carries no private choices and every event has positive sign. -/
theorem unit_trace {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros unit s m es t mt) :
    es.flatMap TeamRAM.Event.choices = [] ∧ ∀ e ∈ es, e.sign = .plus :=
  ⟨Pins.noChoices r (by decide),r.positive (by decide)⟩

/-- The native selector on a saved zero tag has exactly the returns of the unit branch.
The selected evaluation code is arbitrary. -/
theorem select_zero_check (f : BroadcastFrame) (eval : Code) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (stable : f.Stable (readings s))
    (zero : (m f.dst).val = 0) {b : ℕ} {ok : Prop}
    (h : NativeLinkCheck pub macros unit (Function.update s 10 (m f.dst)) m b ok) :
    NativeLinkCheck pub macros (select eval) s m (2+b) ok := by
  constructor
  · intro yes
    obtain ⟨es,t,r,ct⟩ := h.complete yes
    refine ⟨_,t,(select_iff f eval s m stable).mpr ⟨es,rfl, by simpa [zero] using r⟩,?_⟩
    change 1+(1+traceCost es) ≤ 2+b
    omega
  · intro es t mt r
    obtain ⟨fs,_,rr⟩ := (select_iff f eval s m stable).mp r
    simp only [zero, ite_true] at rr
    exact h.sound rr

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeValue
section
/-! # The signed native evaluator on the true processor initialization

Returning traces can be counted using either structured execution or the fetched opcode
table whenever the code has no early accepting halt. The input to the charged machine
is the actual concatenation of literal, exterior and secondary-pin segments of the
processors, followed in memory by zeros. The bijections retain every instruction event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Structured returns and native acceptances indexed by their actual per-instruction
choice tapes are in bijection when success occurs at the fall-through halt. -/
noncomputable def returnAcceptEquiv (hc : c.withoutAccept = true) :
    Returns c pub mac s m ≃ NativeAccepts c pub mac s m := by
  let f (x : Returns c pub mac s m) : NativeAccepts c pub mac s m :=
    ⟨(x.val.1.map TeamRAM.Event.choices,x.val.1),x.property.execute⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    have he : x.val.1 = y.val.1 := congrArg (fun z => z.val.2) eq
    obtain ⟨_,ht,hm⟩ := x.property.eq_of_shared_events y.property
      (tail := []) (tail' := []) (by simp only [List.append_nil,he])
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  · intro y
    obtain ⟨⟨z,mz,run⟩,ht⟩ := (Code.execute_iff_runs hc).mp y.property
    exact ⟨⟨(y.val.2,z,mz),run⟩,Subtype.ext (Prod.ext ht rfl)⟩

/-- The accepting history and its private choice tapes are exactly the recorded
history and its event-by-event choice projection. -/
theorem returnAcceptEquiv_val (hc : c.withoutAccept = true) (x : Returns c pub mac s m) :
    (returnAcceptEquiv c pub mac s m hc x).val = (x.val.1.map TeamRAM.Event.choices,x.val.1) := rfl

/-- Passing from returning traces with a final state to accepting traces preserves
the exact integer sum. -/
theorem nativeAccepts_eq_return_sum (hc : c.withoutAccept = true)
    [Fintype (Returns c pub mac s m)] [Fintype (NativeAccepts c pub mac s m)] :
    (∑ z : NativeAccepts c pub mac s m, pathWeight z.val.2) =
      ∑ x : Returns c pub mac s m, pathWeight x.val.1 := by
  rw [← (returnAcceptEquiv c pub mac s m hc).sum_comp (fun z => pathWeight z.val.2)]
  rfl

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

/-- Initial shared memory on the literal, exterior and pin input of the processors. -/
def processorMemory (w : ℕ) : Memory w :=
  RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header)

/-- The paper's charged machine input with the actual finite opcode table, entry PC
zero, live registers and full physical processor header. -/
def processorMachine : MachineInput w (TeamOpcode.State w (c.slots+1) 64) where
  program := c.program.fetch pub mac
  start := ⟨0,s⟩
  inputSize := fields.header.length
  header := TeamTapeInputEmit.headerWord w fields.header

variable (ticks burst clock : ℕ)

/-- The native paths at any cutoff are exactly the accepting traces that obey all
three physical budgets, even for a code with an early accepting instruction. -/
def boundedAcceptEquiv :
    {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock where
  toFun z := ⟨z.val.val.2,(TeamRAM.execute_spec z.val.property).2.2.symm ▸ z.val.property,z.property⟩
  invFun p := ⟨⟨(p.val.map TeamRAM.Event.choices,p.val),p.property.1⟩,p.property.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (TeamRAM.execute_spec z.val.property).2.2 rfl))
  right_inv _ := rfl

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

/-- When each returning trace fits the charged budgets, dropping the redundant
tape and inserting its budget proof is an equivalence to the genuine RAM paths. -/
noncomputable def acceptNativePathEquiv :
    NativeAccepts c pub mac s (processorMemory fields w) ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock := by
  let e : NativeAccepts c pub mac s (processorMemory fields w) ≃
      {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} :=
    { toFun z := ⟨z,by
        obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs hc).mp z.property
        exact budget ⟨(z.val.2,t,mt),run⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (boundedAcceptEquiv c pub mac s fields ticks burst clock)

/-- The signed history itself is unchanged by passing to the native bounded path. -/
theorem acceptNativePathEquiv_events (z : NativeAccepts c pub mac s (processorMemory fields w)) :
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget z).val = z.val.2 := rfl

include hc budget

/-- The charged finite-path theorem also makes the unrestricted returning family
finite on this input once all of its traces satisfy the cutoff. -/
theorem processorReturns_finite : Finite (Returns c pub mac s (processorMemory fields w)) :=
  Finite.of_equiv _ ((returnAcceptEquiv c pub mac s (processorMemory fields w) hc).trans
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget)).symm

/-- The actual charged native value equals the unrestricted signed sum over accepting
traces on the very same physical processor input. -/
theorem nativeValue_eq_accept_sum [Fintype (NativeAccepts c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ z : NativeAccepts c pub mac s (processorMemory fields w), pathWeight z.val.2 := by
  classical
  unfold nativeValue
  let := Fintype.ofFinite (NativePath (processorMachine c pub mac s fields) ticks burst clock)
  exact ((acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget).sum_comp
    (fun z => pathWeight z.val)).symm

/-- The charged machine value is the signed sum of structured returns with their
true chronological trace, post-registers and post-memory. -/
theorem nativeValue_eq_return_sum [Fintype (Returns c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ x : Returns c pub mac s (processorMemory fields w), pathWeight x.val.1 := by
  let := Fintype.ofEquiv _ (returnAcceptEquiv c pub mac s (processorMemory fields w) hc)
  exact (nativeValue_eq_accept_sum c pub mac s fields ticks burst clock hc budget).trans
    (nativeAccepts_eq_return_sum c pub mac s _ hc)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeSelection
section
/-! # The signed path value of the native evaluator selector

The saved broadcast bit determines one branch. The selector preserves every accepted
choice tape, final outcome and path sign, charging only its load and conditional jump.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TeamContraction
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem tape_eq {c : Code} {s : Bank w} {m : Memory w} (z : NativeAccepts c pub macros s m) :
    z.val.2.map TeamRAM.Event.choices = z.val.1 := (TeamRAM.execute_spec z.property).2.2

theorem eq_of_events {c : Code} {s : Bank w} {m : Memory w}
    {a b : NativeAccepts c pub macros s m} (h : a.val.2 = b.val.2) : a = b :=
  Subtype.ext (Prod.ext ((tape_eq a).symm.trans (by rw [h, tape_eq b])) h)

/-- The body selected by the word actually read at the first position of the saved prefix. -/
def selected (f : BroadcastFrame) (eval : Code) (m : Memory w) : Code :=
  if (m f.dst).val = 0 then unit else eval

theorem selected_fallsThrough (f : BroadcastFrame) {eval : Code} (m : Memory w)
    (he : eval.withoutAccept = true) : (selected f eval m).withoutAccept = true := by
  unfold selected
  split <;> first | decide | exact he

theorem select_fallsThrough {eval : Code} (he : eval.withoutAccept = true) :
    (select eval).withoutAccept = true := by
  simp only [select,Code.withoutAccept,show unit.withoutAccept = true by decide,he,Bool.and_self]

/-- The actual two unsigned dispatch events followed by the original branch history. -/
def dispatchEvents (f : BroadcastFrame) (m : Memory w) (es : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := branchRead f.dst m :: tick w :: es

def enterSelector (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    NativeAccepts (select eval) pub macros s m := by
  let es := dispatchEvents f m z.val.2
  refine ⟨⟨es.map TeamRAM.Event.choices,es⟩,?_⟩
  obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (selected_fallsThrough f m he)).mp z.property
  exact ((select_iff f eval s m h).mpr ⟨_,rfl,r⟩).execute

/-- The complete selector and its genuinely chosen branch have the same accepting paths
including all private choice blocks. Only two initial deterministic events are added. -/
noncomputable def selectorEquiv (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true) :
    NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m ≃
      NativeAccepts (select eval) pub macros s m := by
  refine Equiv.ofBijective (enterSelector f h he) ⟨?_,?_⟩
  · intro a b eq
    apply eq_of_events
    have same : dispatchEvents f m a.val.2 = dispatchEvents f m b.val.2 :=
      congrArg (fun z => z.val.2) eq
    simpa only [dispatchEvents,List.cons.injEq,true_and] using same
  · intro z
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (select_fallsThrough he)).mp z.property
    obtain ⟨fs,eq,next⟩ := (select_iff f eval s m h).mp r
    exact ⟨⟨⟨_,fs⟩,next.execute⟩,eq_of_events eq.symm⟩

/-- The event-list projection of the dispatch bijection. -/
theorem selectorEquiv_events (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    ((selectorEquiv f h he) z).val.2 = dispatchEvents f m z.val.2 := rfl

/-- Dispatch preserves all per-path signs even if the selected branch contains private calls. -/
theorem selector_signed (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    [Fintype (NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m)]
    [Fintype (NativeAccepts (select eval) pub macros s m)] :
    (∑ z : NativeAccepts (select eval) pub macros s m, pathWeight z.val.2) =
      ∑ z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m, pathWeight z.val.2 := by
  rw [← (selectorEquiv f h he).sum_comp (fun z => pathWeight z.val.2)]
  apply Finset.sum_congr rfl
  intro z _
  rw [selectorEquiv_events]
  simp [dispatchEvents,pathWeight,branchRead,tick,TeamRAM.Sign.value]

/-- Every actually accepted unit history has path weight one. -/
theorem unit_weight {s : Bank w} {m : Memory w} (z : NativeAccepts unit pub macros s m) :
    pathWeight z.val.2 = 1 := by
  obtain ⟨⟨_,_,r⟩,_⟩ := (Code.execute_iff_runs (c := unit) (by decide)).mp z.property
  have plus := (unit_trace r).2
  generalize he : z.val.2 = es at plus ⊢
  clear he
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (a.sign.value * pathWeight es) = 1
    rw [plus a (by simp)]
    exact (one_mul _).trans (ih (fun e h => plus e (by simp [h])))

/-- The total signed unit contribution is the Boolean indicator of the physical test. -/
theorem unit_signed {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (h : NativeLinkCheck pub macros unit s m bound test) [Fintype (NativeAccepts unit pub macros s m)] :
    (∑ z : NativeAccepts unit pub macros s m, pathWeight z.val.2) = if test then 1 else 0 := by
  simp only [unit_weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card,native_check_card h (by decide) (by decide)]
  split <;> rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBroadcastUnit
section
/-! # Actual broadcast dispatch on the unit branch

The branch bit is read from the reference incident block and copied into scratch.
Both the exterior zero test and the live-column comparison refer to the original
physical input. The only array which may be after the copy is the advised column.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Pins
variable {w : ℕ}

theorem copied_pinFrame (f : BroadcastFrame) (L : Layout) {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (p : Frame L pub m) : Frame L pub (f.copied m f.header) := by
  have before (j : ℕ) (hj : j ≤ 24) : frameField pub (f.copied m f.header) j = frameField pub m j :=
    f.copied_before m _ _ (by have := fit.frame; omega)
  exact ⟨(before _ (by decide)).trans p.team,(before _ (by decide)).trans p.teams,
    (before _ (by decide)).trans p.processors,(before _ (by decide)).trans p.literal,
    (before _ (by decide)).trans p.link,(before _ (by decide)).trans p.ibase,
    (before _ (by decide)).trans p.hbase,(before _ (by decide)).trans p.width,
    (before _ (by decide)).trans p.starbase⟩

private theorem copied_unit_iff (f : BroadcastFrame) (L : Layout) {base : ℕ} (fit : f.Fits w base)
    (m mu : Memory w) (copied : readings mu = f.copied (readings m) f.header)
    (live : L.processors*L.stride ≤ f.dst) (room : L.width ≤ L.count)
    (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase) :
    UnitTest f L mu ↔ UnitTest f L m := by
  have atAddr (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.capacity) :
      readings mu (f.addr v j) = readings m (f.addr v j) := by
    rw [copied]
    exact f.copied_before _ _ _ ((f.addr_lt_input fit hv hd hj).trans_le (fit.input.trans
      (by have := fit.frame; omega)))
  have match_iff (i : ℕ) (hi : i < L.width) : pinMatch L mu i ↔ pinMatch L m i := by
    unfold pinMatch
    rw [←Fin.val_inj,←Fin.val_inj]
    change (readings mu _ = readings mu _) ↔ (readings m _ = readings m _)
    rw [copied, f.copied_before _ _ _ ((livePinAddress_lt L (hi.trans_le room)).trans_le live)]
    have preserved : f.copied (readings m) f.header (L.starbase+i) = readings m (L.starbase+i) := by
      unfold BroadcastFrame.copied
      split_ifs with h <;> first | rfl | omega
    rw [preserved]
  exact and_congr (forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hd =>
    forall_congr' fun j => forall_congr' fun _ => forall_congr' fun hj => by rw [atAddr v hv hd j hj])
    (forall_congr' fun _ => forall_congr' fun i => forall_congr' fun hi => match_iff i hi)

private theorem agrees_of_unit (f : BroadcastFrame) {w base} (fit : f.Fits w base) {L : Layout} {m : Memory w}
    (yes : UnitTest f L m) : f.Agrees (readings m) := by
  intro v hv hd j hj
  have partner := f.partner_spec fit.three
  rw [yes.1 _ hv hd j (Nat.zero_le _) (hj.trans_le fit.cap),
    yes.1 _ partner.2 partner.1 j (Nat.zero_le _) (hj.trans_le fit.cap)]

/-- On the physical reference tag zero, the broadcast and full selector accept precisely
the original all-zero incident blocks and the original distinguished column. Both
tests use the actual input bank, and the only memory effect is the public header copy. -/
theorem broadcast_unit (f : BroadcastFrame) (L : Layout) (eval : Code)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (zero : readings m (f.addr f.partner 0) = 0)
    (frame : Frame L (readings pub) (readings m)) (hs : L.stride < 2^w) (hc : L.count < 2^w)
    (room : L.width ≤ L.count) (apart : L.starbase+L.width ≤ f.dst ∨ f.dst+f.header ≤ L.starbase)
    (pins : L.team = 0 → IdentityFits L w) :
    TestRun pub macros (.seq readBroadcast (select eval)) s m (f.readTicks+(2+unitBudget f L))
      (UnitTest f L m) (fun z => z.mem = f.copied (readings m) f.header) := by
  have ht : 0 < L.teams := by
    have e := frame.teams.symm.trans image.2.1
    rw [e]; exact (by have := fit.three; omega)
  have live : L.processors*L.stride ≤ f.dst := by
    have np := frame.processors.symm.trans image.2.2.1
    have nl := frame.literal.symm.trans image.2.2.2.1
    have nt := frame.teams.symm.trans image.2.1
    have nk := frame.link.symm.trans image.2.2.2.2.1
    have stride : L.stride = f.stride := by simp [Layout.stride,Layout.offset,BroadcastFrame.stride,nl,nt,nk]; omega
    rw [np,stride]
    exact fit.input.trans (by have := fit.frame; omega)
  have hf : readings pub 0 + 24 < 2^w := by have h := fit.frame; have ho := fit.out; change (pub 0).val + 24 < _; omega
  have bcast := readBroadcast_test f pub macros s m image fit bits
  have stage (t : Bank w) (mu : Memory w)
      (post : f.Stable (readings t) ∧ readings mu = f.copied (readings m) f.header) :
      TestRun pub macros (select eval) t mu (2+unitBudget f L) (UnitTest f L m)
        (fun z => z.mem = f.copied (readings m) f.header) := by
    have at0 : (mu f.dst).val = 0 := by
      change readings mu f.dst = _
      rw [post.2,←Nat.add_zero f.dst,f.copied_at _ fit.branch,zero]
    have check := unit_check f L pub macros (Function.update t 10 (mu f.dst)) mu
      (post.2 ▸ f.copied_image fit image _) fit (post.2 ▸ copied_pinFrame f L fit frame) hf ht hs hc pins
    have selected := select_zero_check f eval pub macros t mu post.1 at0 check
    have same := copied_unit_iff f L fit m mu post.2 live room apart
    constructor
    · intro yes
      obtain ⟨fs,z,r,cap⟩ := selected.complete (same.mpr yes)
      exact ⟨fs,z,mu,r,cap,post.2⟩
    · intro fs z mz r
      obtain ⟨rfl,test⟩ := selected.sound r
      exact ⟨same.mp test,post.2⟩
  have full := bcast.seq stage
  exact ⟨fun yes => full.complete ⟨agrees_of_unit f fit yes,yes⟩,
    fun r => ⟨(full.sound r).1.2,(full.sound r).2⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeUnitWiring
section
/-! # The unit column on actual wired inputs

All teams inspect their incident blocks in the single exterior assignment. Their product
therefore has only one surviving exterior assignment. Its contribution is the standard
basis column selected by the stored distinguished pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- One team's unit test on the original exterior assignment and the live pin. -/
def LocalUnit (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) : Prop :=
  (∀ v : Fin (R+1), ∀ hv : u ≠ v, ∀ a : Fin r, ∀ b : Fin link, ext (blockOf u v hv,a,b) = false) ∧
    (u = 0 → pin = advised)

/-- All local tests refer to the same exterior wires and the same distinguished column. -/
theorem forall_localUnit (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool) :
    (∀ u, LocalUnit u pin advised ext) ↔ ext = (fun _ => false) ∧ pin = advised := by
  constructor
  · intro h
    refine ⟨?_,(h 0).2 rfl⟩
    funext i
    obtain ⟨⟨⟨u,v⟩,lt⟩,a,b⟩ := i
    simpa only [blockOf, dite_eq_left lt] using (h u).1 v lt.ne a b
  · rintro ⟨rfl,rfl⟩ u
    exact ⟨fun _ _ _ _ => rfl,fun _ => rfl⟩

/-- Contracting the exact zero-one contributions over all exterior wires gives the
distinguished unit column, including the case of a zero-bit live pin. -/
theorem unit_column (pin advised : Fin d → Bool) :
    (∑ ext : Exterior R r link → Bool, ∏ u : Fin (R+1), if LocalUnit u pin advised ext then (1 : ℤ) else 0) =
      if pin = advised then 1 else 0 := by
  simp_rw [Fintype.prod_boole,forall_localUnit]
  by_cases eq : pin = advised <;> simp [eq,Finset.sum_ite_eq']

variable (G : Wiring R r t d link inner n Edge)

/-- On actual processor fields, the combined native unit test sees exactly the shared
incident wires and the advised pin. The two endpoint orders of a block share its bits. -/
theorem Wiring.unitTest_iff (u : Fin (R+1)) (pin advised : Fin d → Bool) (ext : Exterior R r link → Bool)
    (header dst ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (reference : ∀ i : Fin d, m (starbase+i.val) = TeamTapeInputEmit.word w (advised i).toNat)
    (hw : 0 < w) (room : d ≤ r*(G.program.length+t)) :
    UnitTest (G.transferFrame u header dst) (G.pinLayout u ibase hbase starbase) m ↔ LocalUnit u pin advised ext := by
  refine and_congr ?_ (G.identityMatches_iff u pin advised ext ibase hbase starbase m physical reference
    (Nat.one_lt_pow hw.ne' (by decide)) room)
  let f := G.transferFrame u header dst
  have read (v : Fin (R+1)) (hd : u ≠ v) (pos : Fin (r*link)) :
      readings m (f.addr v pos.val) = (ext (blockOf u v hd,finProdFinEquiv.symm pos)).toNat :=
    G.read_exterior_val hw u v hd pin ext ibase hbase starbase m physical pos
  constructor
  · intro zero v hd a b
    let pos := finProdFinEquiv (a,b)
    have cap : pos.val < f.capacity := by simp [f,Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm]
    have z := zero v.val v.isLt (fun e => hd (Fin.ext e.symm)) pos.val (Nat.zero_le _) cap
    change readings m (f.addr v pos.val) = 0 at z
    rw [read v hd pos,show finProdFinEquiv.symm pos = (a,b) from finProdFinEquiv.symm_apply_apply _] at z
    cases h : ext (blockOf u v hd,a,b) <;> simp_all
  · intro zero v hv hd j _ hj
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hd (congrArg Fin.val eq.symm)
    let pos : Fin (r*link) := ⟨j,by simpa [Wiring.transferFrame,BroadcastFrame.capacity,Nat.mul_comm] using hj⟩
    change readings m (f.addr v' pos.val) = 0
    rw [read v' ne pos,show ext (blockOf u v' ne,finProdFinEquiv.symm pos) = false from zero _ ne _ _]
    rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireRelay
section
/-! # The native relay test on the two physical message positions

Each routed data bit occurs once on each side of its relay. Reading the two
computed addresses in the relay's own RAM gives exactly the pair compared by
the global message check. Both words are genuine Boolean values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Reading a routed address at the relay gives the appropriate physical message
variable, even though the leg is indexed by its logical endpoint. -/
theorem TransferBank.read_relay_hop (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  have hd := hop_ne_relay p
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  have neq : v.val ≠ u.val := fun he => hd (Fin.ext he.symm)
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_eq_right neq]
  exact G.read_message_leg L v u hd.symm pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p (blockOf_swap ..) (readings A.pub) A.schedule.table f5

/-- Equality of the two initialized physical words at the checked quotient is
equivalent to equality of the two legs of this bit in the abstract routing message. -/
theorem TransferBank.relay_hop_iff (hw : 0 < w) {v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header v) {u : Fin (R+1)}
    (p : Hop L.three L.width u v) :
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val / ((R+1)-2)) ↔
      (L.exteriorEquiv ext).hop u v p =
        (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  let p' := otherHop L.three L.width p
  have hr := A.read_relay_hop hw p'
  change readings A.mem (routedAddress (readings A.pub) (readings A.mem) p.1 v u (p.2.val/((R+1)-2))) = _ at hr
  rw [RelayWordAgrees,A.read_relay_hop hw p,hr]
  have inj : Function.Injective Bool.toNat := by decide
  exact ⟨fun h => inj h.1,fun h => ⟨congrArg Bool.toNat h,Bool.toNat_lt _⟩⟩

/-- On all relays together, the individual native tests impose precisely the
relay clause of the global physical-assignment check. -/
theorem transfer_relays_iff (hw : 0 < w) (A : ∀ v, TransferBank G pin ext L.width w L.header v) :
    (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
      RelayWordAgrees (readings (A v).pub) (readings (A v).mem) u v p.1 (p.2.val / ((R+1)-2))) ↔
      ∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
        (L.exteriorEquiv ext).hop u v p = (L.exteriorEquiv ext).hop p.1 v (otherHop L.three L.width p) := by
  exact forall_congr' fun u => forall_congr' fun v => forall_congr' fun p => (A v).relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireBroadcast
section
/-! # Equivalence of the physical broadcast comparison and the message check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

private theorem incident_block {R : ℕ} (u v : Fin (R+1)) (h : u ≠ v) :
    Incident u (blockOf u v h) := by unfold blockOf; split <;> simp [Incident]

theorem exists_partner {R : ℕ} {u : Fin (R+1)} {b : Block (R+1)} (hu : Incident u b) :
    ∃ (v : Fin (R+1)) (h : u ≠ v), blockOf u v h = b := by
  obtain ⟨⟨x,y⟩,hxy⟩ := b
  rcases hu with rfl | rfl
  · exact ⟨y,hxy.ne,by simp [blockOf,hxy]⟩
  · exact ⟨x,hxy.ne.symm,by simp [blockOf,not_lt_of_gt hxy]⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The concrete header check in one team compares precisely the broadcasts
of its incident blocks. The reference partner is the one selected by the native code. -/
theorem TransferBank.broadcast_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) :
    (G.transferFrame u L.header A.dst).Agrees (readings A.mem) ↔
      ∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c := by
  let f := G.transferFrame u L.header A.dst
  have hv := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,hv.2⟩
  have hp : u ≠ partner := fun h => hv.1 (congrArg Fin.val h.symm)
  have read (v : Fin (R+1)) (h : u ≠ v) (i : Fin L.header) :
      readings A.mem (f.addr v i) = ((L.exteriorEquiv ext).broadcast (blockOf u v h) i).toNat :=
    G.read_message_header L u v h pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  constructor
  · intro h b c hb hc
    obtain ⟨v,hd,rfl⟩ := exists_partner hb
    obtain ⟨z,he,rfl⟩ := exists_partner hc
    funext i
    have hr (v : Fin (R+1)) (hd : u ≠ v) :
        ((L.exteriorEquiv ext).broadcast (blockOf u v hd) i).toNat =
          ((L.exteriorEquiv ext).broadcast (blockOf u partner hp) i).toNat :=
      (read v hd i).symm.trans ((h v v.isLt (fun he => hd (Fin.ext he.symm)) i i.isLt).trans (read partner hp i))
    have hx := (hr v hd).trans (hr z he).symm
    have inject : Function.Injective Bool.toNat := by decide
    exact inject hx
  · intro h v hv hd j hj
    let z : Fin (R+1) := ⟨v,hv⟩
    have hz : u ≠ z := fun he => hd (congrArg Fin.val he.symm)
    let i : Fin L.header := ⟨j,hj⟩
    have he := congrFun (h _ _ (incident_block u z hz) (incident_block u partner hp)) i
    exact (read z hz i).trans ((congrArg Bool.toNat he).trans (read partner hp i).symm)

/-- Running the physical header comparison at all teams is precisely the common
broadcast condition of the global message check. -/
theorem transfer_broadcasts_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u, (G.transferFrame u L.header (A u).dst).Agrees (readings (A u).mem)) ↔
      LocalBroadcast (L.exteriorEquiv ext).broadcast :=
  forall_congr' (fun u => (A u).broadcast_iff hw)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWirePadding
section
/-! # Padding scans of the physical routing blocks

The scan begins immediately after both directed legs. Its endpoint is the actual
processor count times the link width. In either orientation these are exactly
the padding components of the corresponding unordered block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- Scanning one partner's physical suffix is equivalent to requiring all padding
variables in the associated unordered message block to be zero. -/
theorem TransferBank.padding_iff (hw : 0 < w) {u : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (v : Fin (R+1)) (hd : u ≠ v) :
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v ↔
      ∀ i : Fin (L.slack (blockOf u v hd)), (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false := by
  intro f
  let b := blockOf u v hd
  let start := L.header + (legLoad L.three L.width b.val.1 b.val.2 + legLoad L.three L.width b.val.2 b.val.1)
  have hs : f.usedPrefix A.schedule.fit L.width v = start := by
    change L.header + legLoad L.three L.width u v + legLoad L.three L.width v u = _
    by_cases huv : u < v <;> simp [start,b,blockOf,huv,Nat.add_assoc,Nat.add_comm]
  have cap : f.capacity = r*link := Nat.mul_comm ..
  have room : start ≤ r*link := by simpa only [start,Nat.add_assoc] using L.fits b
  have len : L.slack b = r*link-start := by simp only [WireLayout.slack,start,Nat.add_assoc]
  have read (i : Fin (L.slack b)) : readings A.mem (f.addr v (start+i.val)) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat := by
    simpa only [start,b,f,BroadcastFrame.addr,Wiring.transferFrame,Nat.add_assoc] using
      G.read_message_padding L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical hw i
  rw [hs]
  constructor
  · intro h i
    apply Bool.toNat_eq_zero.mp
    rw [← read i]
    apply h _ (Nat.le_add_right ..)
    have hi : i.val < r*link-start := len ▸ i.isLt
    omega
  · intro h j hstart hj
    let i : Fin (L.slack b) := ⟨j-start,by rw [len]; omega⟩
    have he : start+i.val = j := Nat.add_sub_of_le hstart
    exact he ▸ (read i).trans (Bool.toNat_eq_zero.mpr (h i))

/-- All teams' actual suffix scans check exactly all global padding bits. -/
theorem transfer_padding_iff (hw : 0 < w)
    (A : ∀ u, TransferBank G pin ext L.width w L.header u) :
    (∀ u v : Fin (R+1), u ≠ v →
      let f := G.transferFrame u L.header (A u).dst
      f.ZeroFrom (readings (A u).mem) (f.usedPrefix (A u).schedule.fit L.width v) v) ↔
      ∀ i, (L.exteriorEquiv ext).padding i = false := by
  constructor
  · intro h i
    obtain ⟨⟨⟨u,v⟩,huv⟩,i⟩ := i
    have hp := ((A u).padding_iff hw v huv.ne).mp (h u v huv.ne)
    have hb : blockOf u v huv.ne = ⟨(u,v),huv⟩ := by simp [blockOf,huv]
    rw [hb] at hp
    exact hp i
  · intro h u v hd
    exact ((A u).padding_iff hw v hd).mpr fun _ => h _

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireChecks
section
/-! # Reading the complete routing condition in the actual team memories

The fixed header is read at one block. A source reads the payload at its
oriented leg, the intermediate team reads both addressed copies, and the
remaining slots are checked at the physical padding positions. These five
families of memory conditions have exactly one shared exterior assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- The source end of the directed leg reads its own initialized RAM word at the
actual frame and table address. -/
theorem TransferBank.read_source_hop (hw : 0 < w) {u v : Fin (R+1)}
    (A : TransferBank G pin ext L.width w L.header u) (p : Hop L.three L.width u v) :
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      ((L.exteriorEquiv ext).hop u v p).toNat := by
  obtain ⟨f0,f1,_,f3,f4,f5,_⟩ := A.schedule.frame
  simp only [routedAddress,f0,f1,f3,f4,Wiring.transferFrame,ite_true]
  exact G.read_message_leg L u v (hop_ne_relay p) pin ext A.ibase A.hbase A.starbase A.mem
    A.physical hw p rfl (readings A.pub) A.schedule.table f5

/-- The successive native snapshots, each preserving its own processor input and
scheduling table. Every used leg may be read at a different instant. -/
structure WireSnapshots (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Input to the header check at each team. -/
  header : ∀ u, TransferBank G pin ext L.width w L.header u
  /-- Memory from which the source bit is read. -/
  source : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header u
  /-- Memory used in each comparison of two routed positions. -/
  relay : ∀ u v, Hop L.three L.width u v → TransferBank G pin ext L.width w L.header v
  /-- Memory at the beginning of a complete suffix scan. -/
  padding : ∀ u, TransferBank G pin ext L.width w L.header u

/-- Validity of all five physical predicates at their own snapshots. -/
def WireSnapshots.Passes (S : WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (∀ u, (G.transferFrame u L.header (S.header u).dst).Agrees (readings (S.header u).mem)) ∧
  (∀ i : Fin L.header, readings (S.header b.val.1).mem
    (physicalBitAddress b.val.1 (R+1) (G.program.length+t) link b.val.2 i) = (header i).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v), u = sourceTeam high u p.1 p.2.val →
    let A := S.source u v p
    readings A.mem (routedAddress (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) =
      (payload (min u p.1) (max u p.1) p.2.val).toNat) ∧
  (∀ (u v : Fin (R+1)) (p : Hop L.three L.width u v),
    let A := S.relay u v p
    RelayWordAgrees (readings A.pub) (readings A.mem) u v p.1 (p.2.val/((R+1)-2))) ∧
  (∀ u v : Fin (R+1), u ≠ v →
    let A := S.padding u
    let f := G.transferFrame u L.header A.dst
    f.ZeroFrom (readings A.mem) (f.usedPrefix A.schedule.fit L.width v) v)

/-- Different native scratch states give the same five predicates on the one
shared exterior assignment. -/
theorem WireSnapshots.passes_iff (hw : 0 < w) (S : WireSnapshots G pin ext L w)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    S.Passes fixed header high payload ↔ Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) := by
  have inj : Function.Injective Bool.toNat := by decide
  have hf : blockOf fixed.val.1 fixed.val.2 fixed.property.ne = fixed := by
    obtain ⟨⟨u,v⟩,h⟩ := fixed
    simp [blockOf,h]
  let B := S.header fixed.val.1
  have hheader (i : Fin L.header) := G.read_message_header L fixed.val.1 fixed.val.2 fixed.property.ne
    pin ext B.ibase B.hbase B.starbase B.mem B.physical hw i
  simp only [hf] at hheader
  rw [WireSnapshots.Passes, Checks, transfer_broadcasts_iff hw S.header, transfer_padding_iff hw S.padding]
  constructor
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,funext fun i => inj ((hheader i).symm.trans (atFixed i)),
      fun u v p hs => inj (((S.source u v p).read_source_hop hw p).symm.trans (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mp (relays u v p),padding⟩
  · rintro ⟨broadcast,atFixed,atSource,relays,padding⟩
    exact ⟨broadcast,fun i => (hheader i).trans (congrArg Bool.toNat (congrFun atFixed i)),
      fun u v p hs => ((S.source u v p).read_source_hop hw p).trans (congrArg Bool.toNat (atSource u v p hs)),
      fun u v p => ((S.relay u v p).relay_hop_iff hw p).mpr (relays u v p),padding⟩

/-- A single team-bank snapshot for all the physical checks. -/
def WireSnapshots.common (A : ∀ u, TransferBank G pin ext L.width w L.header u) : WireSnapshots G pin ext L w :=
  ⟨A,fun u _ _ => A u,fun _ v _ => A v,A⟩

/-- Validity of the physical tests when each team uses one common bank snapshot. -/
abbrev PhysicalWireChecks (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Prop :=
  (WireSnapshots.common A).Passes fixed header high payload

/-- At a common bank snapshot the physical RAM checks are equivalent to the
abstract message predicates. -/
theorem physicalWireChecks_iff (hw : 0 < w) (A : ∀ u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    PhysicalWireChecks A fixed header high payload ↔
      Checks L.three L.width fixed header high payload (L.exteriorEquiv ext) :=
  (WireSnapshots.common A).passes_iff hw fixed header high payload

/-- Even when the initialized banks and scratch states depend on the proposed physical
bits, exactly one exterior assignment passes all word-RAM checks for a fixed term. -/
theorem existsUnique_physicalWireChecks (hw : 0 < w)
    (A : ∀ (ext : Exterior R r link → Bool) u, TransferBank G pin ext L.width w L.header u)
    (fixed : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∃! ext, PhysicalWireChecks (A ext) fixed header high payload := by
  obtain ⟨e,pass,unique⟩ := L.existsUnique_exterior fixed header high payload
  refine ⟨e,(physicalWireChecks_iff hw _ ..).mpr pass,fun ext h => ?_⟩
  exact unique ext ((physicalWireChecks_iff hw _ ..).mp h)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireSnapshots
section
/-! # Exterior multiplicity during a sequence of native checks

Scratch memory can change between the source, relay, and padding instructions.
Each snapshot records the currently initialized input and scheduling table. The
same exterior assignment is therefore read throughout all of these checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- In a finite sum over the actual processor-by-partner exterior variables, the
unique passing histories contribute the selected term once, in any additive monoid. -/
theorem sum_physical_snapshots {M : Type*} [AddCommMonoid M] (hw : 0 < w)
    (S : ∀ ext : Exterior R r link → Bool, WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (value : M) :
    (∑ ext : Exterior R r link → Bool, if (S ext).Passes b header high payload then value else 0) = value := by
  obtain ⟨chosen,pass,unique⟩ := L.existsUnique_exterior b header high payload
  have h (ext : Exterior R r link → Bool) : (S ext).Passes b header high payload ↔ ext = chosen :=
    ((S ext).passes_iff hw ..).trans ⟨unique ext, fun he => he ▸ pass⟩
  simp only [h]
  simp

/-- Summing over all original exterior assignments and over the fully assigned
expansion terms returns exactly the original sum. Each term may have its own
leg widths, broadcast payload, and scratch snapshots throughout the checks. -/
theorem sum_expansion_snapshots {M ι : Type*} [AddCommMonoid M] [Fintype ι] (hw : 0 < w)
    (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → M) :
    (∑ ext : Exterior R r link → Bool, ∑ i : ι,
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0) = ∑ i, value i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_physical_snapshots hw (S i) (b i) (header i) (high i) (payload i) (value i)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireNative
section
/-! # Native success and soundness at the logical message coordinates

The compiled header, relay and padding instruction fragments return on exactly
their local clauses of the exterior assignment. Their original time bounds
and final memory properties are retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
  {u : Fin (R+1)} (A : TransferBank G pin ext L.width w L.header u)

/-- Native header-copy and comparison on an actual processor input, at its proved
clock, return exactly when the incident messages have one common broadcast. -/
theorem TransferBank.native_broadcast (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    TestRun A.pub macros readBroadcast s A.mem f.readTicks
      (∀ b c : Block (R+1), Incident u b → Incident u c →
        (L.exteriorEquiv ext).broadcast b = (L.exteriorEquiv ext).broadcast c)
      (fun z => f.Stable z.reg ∧ z.mem = f.copied (readings A.mem) f.header) := by
  intro f
  have hp := f.partner_spec L.three
  let v : Fin (R+1) := ⟨f.partner,hp.2⟩
  have hd : u ≠ v := fun he => hp.1 (congrArg Fin.val he.symm)
  have bits : f.ReferenceBits (readings A.mem) := by
    intro j hj
    exact (G.read_message_header L u v hd pin ext A.ibase A.hbase A.starbase A.mem A.physical
      hw ⟨j,hj⟩).trans_lt (Bool.toNat_lt _)
  exact (readBroadcast_test f A.pub macros s A.mem A.schedule.frame A.schedule.fit bits).mono
    le_rfl (A.broadcast_iff hw) (fun _ h => h)

/-- Native scan over all incident padding positions. Every return validates the typed
padding bits, and zero padding supplies a returning run within the same cost. -/
theorem TransferBank.native_padding (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    let f := G.transferFrame u L.header A.dst
    NativeLinkCheck A.pub macros checkPadding s A.mem
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ (v : Fin (R+1)) (hd : u ≠ v) (i : Fin (L.slack (blockOf u v hd))),
        (L.exteriorEquiv ext).padding ⟨blockOf u v hd,i⟩ = false) := by
  intro f
  have h := checkPadding_schedule f A.pub macros s A.mem A.schedule.frame A.schedule.fit L.width
    A.schedule.table A.schedule.pair A.schedule.capacity
  constructor
  · intro good
    exact h.complete (fun v hv => ((A.padding_iff hw v (fun h => hv (congrArg Fin.val h.symm)))).mpr (good v _))
  · intro es q m run
    obtain ⟨hm,pass⟩ := h.sound run
    exact ⟨hm, fun v hd => (A.padding_iff hw v hd).mp (pass v (fun eq => hd (Fin.ext eq.symm)))⟩

/-- On an initialized public scheduling table the actual relay code tests the two
copies of every oriented message bit. The frame bounds apply at the real RAM word width. -/
theorem TransferBank.native_relays (hw : 0 < w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (l : TableLayout) (row : ℕ → TableRow) (hcount : l.teams = R+1)
    (hwidth : L.width = fun a b => l.widthMatrix row (Fin.cast hcount.symm a) (Fin.cast hcount.symm b))
    (al : l.Allocated w) (fit : l.RowsFit w row) (base : (A.pub 0).val = l.frame)
    (fields : l.frameFields (readings A.mem))
    (widths : ∀ i < l.teams^2, readings A.mem (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun x y => l.partnerLength row x u.val y)
      (readings A.pub) (readings A.mem) u.val) :
    let len := fun x y => l.partnerLength row x u.val y
    TestRun A.pub macros checkRelays s A.mem (relayCheckCost l.teams len)
      (∀ (x : Fin (R+1)) (p : Hop L.three L.width x u),
        (L.exteriorEquiv ext).hop x u p = (L.exteriorEquiv ext).hop p.1 u (otherHop L.three L.width p))
      (RelayState l (readings A.mem) u.val l.teams) := by
  intro len
  obtain ⟨frame,teams,count,records,widthsBase,offsets,used,ordinals⟩ := l
  change teams = R+1 at hcount
  subst teams
  let l : TableLayout := ⟨frame,R+1,count,records,widthsBase,offsets,used,ordinals⟩
  have hmat : L.width = l.widthMatrix row := hwidth
  have chk := checkRelays_test A.pub macros al row s A.mem fit base fields A.schedule.frame.1 u.isLt widths space
  apply chk.mono le_rfl _ (fun _ h => h)
  refine (relayChecks_iff_hops l row L.three u (readings A.pub) (readings A.mem)).trans ?_
  rw [← hmat]
  exact forall_congr' fun x => forall_congr' fun p => A.relay_hop_iff hw p

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0283x0
section


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputLoad
section
/-! # Load the output references of the geometry circuit

Five shared frame words locate the reference stream, temporary bit array,
packed result array, word count, and width. The first reference names the
validity bit. Remaining references are supplied in low-to-high bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Shared output-frame operands, with the source pointer addressing the validity reference. -/
structure Layout where
  /-- Address of the validity reference followed by all word-bit references. -/
  refs : ℕ
  /-- Address of the temporary bit stream. -/
  temp : ℕ
  /-- First address of the result word array. -/
  dest : ℕ
  /-- Number of result words. -/
  count : ℕ
  /-- Number of significant bits in each result word. -/
  width : ℕ

/-- The five addresses and sizes are read from the public geometry frame. -/
def Layout.loaded {w : ℕ} (l : Layout) (pub : Arg → Word w) (m : Memory w) : Prop :=
  let b := (pub 0).val
  m (b+104) = word w l.refs ∧ m (b+105) = word w l.temp ∧
    m (b+106) = word w l.dest ∧ m (b+107) = word w l.count ∧ m (b+108) = word w l.width

/-- The gather loop's persistent registers also retain the operands for packing. -/
def Layout.gatherFrame (l : Layout) (valid : Bool) : Frame :=
  ⟨l.temp,l.count,l.width,l.dest,valid.toNat,l.count*l.width⟩

/-- Read the fields and dereference the validity wire, then advance past it. -/
def loadFields : Code := .block [
  readField 42 104, readField 32 105, readField 35 106, readField 33 107, readField 34 108,
  .constant 38 1, .constant 39 0, .copy 40 32, .copy 41 39,
  .binary .mul 37 33 34, .load 43 42, .load 36 43, .binary .add 42 42 38]

/-- Find the shared frame and load the output-stage operands. -/
def loadOutput : Code := .seq (.publicWord 47 0) loadFields

variable {w : ℕ}

/-- Native effects of the header reads, including a constant, input, or gate
selected by the first reference. The initial bank may be arbitrary. -/
theorem loadOutput_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (a : ℕ) (valid : Bool)
    (h : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : a < 2^w)
    (href : m l.refs = word w a) (hv : m a = wordBit w valid) :
    ∃ z, Exact pub mac loadOutput s m [] 24 z m ∧
      (l.gatherFrame valid).stable z ∧ z 40 = word w l.temp ∧ z 41 = 0 ∧
      z 42 = word w (l.refs+1) := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m loadFields
  have first : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep m rfl rfl, by simp [TraceOK,tick]⟩
  have rest : Exact pub mac loadFields t m [] 23 e.bank m :=
    ⟨_,effect_runs pub mac false t m loadFields (by decide),
      by simp [loadFields,readField,Code.block,effect,TraceOK,tick]⟩
  refine ⟨e.bank,first.seq rest,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have val (n : ℕ) (hn : n ≤ 108) : ((pub 0)+word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [e,loadFields,readField,Code.block,effect,Frame.stable,Frame.loaded,Layout.gatherFrame]
  simp [BinaryOp.eval,t,Function.update]
  change ((m ((pub 0)+word w 105).val = word w l.temp ∧
    m ((pub 0)+word w 107).val = word w l.count ∧
    m ((pub 0)+word w 108).val = word w l.width ∧
    m ((pub 0)+word w 106).val = word w l.dest ∧
    m (m (m ((pub 0)+word w 104).val).val).val = word w valid.toNat ∧
    m ((pub 0)+word w 107).val * m ((pub 0)+word w 108).val = word w (l.count*l.width)) ∧ (1 : Word w) = 1) ∧
    m ((pub 0)+word w 105).val = word w l.temp ∧ m ((pub 0)+word w 104).val + 1 = word w l.refs+1
  rw [val 104 (by decide),val 105 (by decide),val 106 (by decide),val 107 (by decide),
    val 108 (by decide),h₀,h₁,h₂,h₃,h₄,word_val _ _ hr,href,word_val _ _ ha,hv,word_mul]
  simp [wordBit,word]

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutput
section
/-! # Scatter a shared Boolean geometry circuit's selected outputs

The interpreter checks the circuit's validity bit, gathers arbitrary wire
references, and packs each word in its allocated result array. Its linear cost
counts both indirect probes per gathered bit. All loops use native ISA guards.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- After gathering, move the persistent header words into the packing ABI. -/
def packOperands : Code := .block [
  .copy 50 32, .copy 51 33, .copy 52 34, .copy 53 35, .copy 63 38]

/-- Scan the advised outputs into the temporary array, then pack the result. -/
def scatter : Code :=
  .seq (.whileLt 41 37 gatherBody) (.seq packOperands DiagonalTallyBits.pack)

/-- The geometry instruction path rejects when its dereferenced validity bit is zero. -/
def code : Code := .seq loadOutput (.ifEq 36 38 scatter .reject)

/-- Exact number of ticks on a valid geometry output. -/
def ticks (count width : ℕ) : ℕ :=
  24 + (7*(count*width)+1 + (5 + DiagonalTallyBits.ticks count width) + 1)

/-- The entire deterministic output pass has linear word-and-bit cost. -/
theorem ticks_le (count width : ℕ) : ticks count width ≤ 15*count*(width+1)+39 := by
  have := DiagonalTallyBits.ticks_le count width
  unfold ticks
  nlinarith

private theorem bitsAt_of_get (m : Memory w) (p : ℕ) (bs : List Bool)
    (h : ∀ i : Fin bs.length, (m (p+i.val)).val = bs[i.val].toNat) : BitsAt m p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨by simpa using h ⟨0,by simp⟩,ih (p+1) ?_⟩
    intro i
    simpa [Nat.add_assoc,Nat.add_comm 1] using h ⟨i.val+1,by simp⟩

/-- Coordinate reads of the flattened bit stream supply every consecutive output word. -/
theorem wordsAt_of_get (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = xs.flatten[i.val].toNat) :
    WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bitsAt_of_get _ _ _ (fun i => ?_), ih (p+b.length) ?_⟩
    · simpa [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩
    · intro i
      simpa [Nat.add_assoc,List.getElem_append_right] using h ⟨b.length+i.val, by simpa only [List.flatten_cons,List.length_append,Nat.add_lt_add_iff_left] using i.isLt⟩

/-- The concrete memory image of the bit gather followed by the word stores. -/
def resultMemory (m : Memory w) (l : Layout) (xs : List (List Bool)) : Memory w :=
  outputMemory (putBits m l.temp xs.flatten) l.dest xs

/-- The decoded output word in the specified result array. -/
theorem resultMemory_word (m : Memory w) (l : Layout) (xs : List (List Bool))
    (i : Fin xs.length) : resultMemory m l xs (l.dest+i.val) = word w (VPVNP.TapeWord.value xs[i.val]) :=
  DiagonalTallyBits.outputMemory_word _ _ _ _ i.isLt

/-- Both writes have disjoint explicit footprints. -/
theorem resultMemory_outside (m : Memory w) (l : Layout) (xs : List (List Bool)) (a : ℕ)
    (h₁ : a < l.dest ∨ l.dest+xs.length ≤ a) (h₂ : a < l.temp ∨ l.temp+xs.flatten.length ≤ a) :
    resultMemory m l xs a = m a :=
  (DiagonalTallyBits.outputMemory_outside _ _ _ _ h₁).trans (putBits_outside _ _ _ _ h₂)

/-- Width, address, and non-overlap requirements for the two output loops. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Requested output bits fit one native word. -/
  width : l.width ≤ w
  /-- The source-list sentinel is a valid address. -/
  refsEnd : l.refs+1+l.count*l.width < 2^w
  /-- The temporary output stream precedes the address list. -/
  tempEnd : l.temp+l.count*l.width ≤ l.refs+1
  /-- The result-array sentinel is a valid address. -/
  destEnd : l.dest+l.count < 2^w
  /-- Packing leaves all unread bits intact. -/
  separated : l.temp+l.count*l.width ≤ l.dest ∨ l.dest+l.count ≤ l.temp

private theorem packOperands_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (valid : Bool)
    (hs : (l.gatherFrame valid).stable s) :
    ∃ z, Exact pub mac packOperands s m [] 5 z m ∧ z 50 = word w l.temp ∧
      z 51 = word w l.count ∧ z 52 = word w l.width ∧ z 53 = word w l.dest ∧ z 63 = 1 := by
  let e := effect false s m packOperands
  refine ⟨e.bank,⟨_,effect_runs pub mac false s m packOperands (by decide),?_⟩,?_⟩
  · simp [packOperands,Code.block,effect,TraceOK,tick]
  · simp [e,packOperands,Code.block,effect,Function.update]
    exact ⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,hs.1.2.2.2.1,hs.2.1⟩

/-- A valid gate table supplies the actual source-address stream and the words
at those sources. The fixed machine produces exactly the packed array. -/
theorem code_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (sources : List (ℕ × Bool)) (xs : List (List Bool))
    (hf : l.Fits w) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (ha : validAddr < 2^w) (href : m l.refs = word w validAddr) (hv : m validAddr = wordBit w true)
    (hsrc : sourcesAt m (l.refs+1) sources)
    (hdis : ∀ t ∈ sources, t.1 < l.temp ∨ l.temp+l.count*l.width ≤ t.1)
    (hbits : sources.map Prod.snd = xs.flatten) (hcount : xs.length = l.count)
    (hwords : ∀ b ∈ xs, b.length = l.width) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l xs) := by
  have limit := hf.refsEnd
  have sep := hf.tempEnd
  have dest := hf.destEnd
  have hw : 1 < 2^w := by omega
  have len (ys : List (List Bool)) (hy : ∀ b ∈ ys, b.length = l.width) :
      ys.flatten.length = ys.length*l.width := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hy b (by simp),ih (fun t ht => hy t (by simp [ht])), Nat.add_comm]
  have hlen : sources.length = l.count*l.width := by
    simpa [len xs hwords,hcount] using congrArg List.length hbits
  obtain ⟨u,first,hu,h40,h41,h42⟩ :=
    loadOutput_runs pub mac s m l validAddr true hframe hb (by omega) ha href hv
  obtain ⟨t,gather,ht⟩ := gather_loop pub mac (l.gatherFrame true) u m l.temp (l.refs+1) 0 sources
    hu h40 h41 h42 (by simpa [Layout.gatherFrame] using hlen)
    (by change l.count*l.width < _; omega) hsrc (by omega) (by omega)
    (fun a ha => by simpa only [hlen] using hdis a ha)
  rw [hbits,hlen] at gather
  let mt := putBits m l.temp xs.flatten
  obtain ⟨p,install,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := packOperands_runs pub mac t mt l true ht
  have bits : WordsAt mt l.temp xs := wordsAt_of_get _ _ _ fun i => by
    rw [show mt (l.temp+i.val) = _ from putBits_get m l.temp xs.flatten i,wordBit_val hw]
  obtain ⟨es,z,packed,tr,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac p mt xs
    (p := l.temp) (d := l.dest) (width := l.width)
    (hp₀ ▸ word_val _ _ (by omega)) (hp₃ ▸ word_val _ _ (by omega))
    (by rw [hp₁,word_val _ _ (by omega),hcount])
    (hp₂ ▸ word_val _ _ (hf.width.trans_lt (Nat.lt_pow_self (by decide))))
    (hp₄ ▸ word_val w 1 hw) hf.width hwords (by rw [hcount]; omega)
    (by rw [hcount]; exact dest) (by rw [hcount]; exact hf.separated) bits
  have packRun : Exact pub mac DiagonalTallyBits.pack p mt [] (DiagonalTallyBits.ticks l.count l.width) z
      (resultMemory m l xs) := ⟨es,packed,hcount ▸ tr⟩
  obtain ⟨fs,body,ticksBody⟩ := gather.seq (install.seq packRun)
  have ok : u 36 = u 38 := hu.1.2.2.2.2.1.trans hu.2.1.symm
  have branch : Exact pub mac (.ifEq 36 38 scatter .reject) u m []
      (7*(l.count*l.width)+1 + (5+DiagonalTallyBits.ticks l.count l.width)+1) z (resultMemory m l xs) :=
    ⟨_,.ifEq (by simpa only [ite_eq_left ok,scatter] using body),ticksBody.cons_tick⟩
  exact ⟨z,first.seq branch⟩

/-- A zero validity bit prevents any returning execution on any choice tape. -/
theorem invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : validAddr < 2^w) (href : m l.refs = word w validAddr)
    (hv : m validAddr = wordBit w false) {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨u,⟨ds,first,_⟩,hu,_,_,_⟩ := loadOutput_runs pub mac s m l validAddr false hframe hb hr ha href hv
  have zero : u 36 = 0 := hu.1.2.2.2.2.1
  have ne : u 36 ≠ u 38 := by
    rw [zero,hu.2.1]
    intro h
    have hh := congrArg Fin.val h
    rw [show (1 : Word w).val = 1 from word_val w 1 (by omega)] at hh
    simp at hh
  intro r
  cases r with
  | atom h => cases h
  | seq a b =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) a
    cases b with
    | atom h => cases h
    | ifEq branch =>
      rw [ite_eq_right ne] at branch
      cases branch with
      | atom _ h => cases h

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceLiteral
section
/-! # Installing the shared gate payload in the physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A finite, canonical Boolean serialization of the descriptor words in low-bit-first
order, as expected by the ordinary physical word decoder. -/
def serialized {w : ℕ} (xs : List (Word w)) : List Bool := (xs.map wordBits).flatten

/-- Serialization has exactly the native word width times the payload word count. -/
theorem serialized_length {w : ℕ} (xs : List (Word w)) : (serialized xs).length = xs.length*w := by
  induction xs with
  | nil => simp [serialized]
  | cons x xs ih => simp [serialized,wordBits,List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Fill the occupied part of a processor's literal stripe, retaining the original
literal outside that part. This permits the validator, public header, residue advice
and the private tail to be chosen independently. -/
def Stripe.literal (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) : List Bool :=
  List.ofFn fun j : Fin old.length =>
    let i := p*a.width+(j.val-a.offset)
    if h : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ i < bits.length then bits[i]'h.2.2 else old[j.val]

/-- Updating the geometry stripe preserves every processor's fixed literal length. -/
theorem Stripe.literal_length (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) :
    (a.literal bits p old).length = old.length := List.length_ofFn

/-- Original bit reads outside the reserved stripe, including the residue advice
in the prefix and the bottom-bundle description in the literal suffix. -/
theorem Stripe.literal_outside (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool)
    (j : Fin old.length) (out : j.val < a.offset ∨ a.offset+a.width ≤ j.val) :
    (a.literal bits p old)[j.val]? = old[j.val]? := by
  have h : ¬ (a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p*a.width+(j.val-a.offset)<bits.length) := by omega
  simp [literal,j.isLt,h]

/-- The physical geometry payload installs a literal of the same size on every actual
processor, preserving the separate exterior and secondary pin fields. -/
def Stripe.install (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L) (bits : List Bool) :
    Pins.ProcessorFields L :=
  { P with literal := fun p => a.literal bits p.val (P.literal p)
           literal_length := fun p => (a.literal_length ..).trans (P.literal_length p) }

/-- Each serialized bit can be read at its precise physical address in the RAM initialized
from the installed processor fields. The final processor may carry a partial stripe. -/
theorem Stripe.installed_bit {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (bits : List Bool) (m : Memory w) (image : (a.install P bits).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal)
    (capacity : bits.length ≤ L.processors*a.width) (i : Fin bits.length) :
    m (a.src L.stride i.val) = DiagonalResidueRAM.word w (bits[i.val].toNat) := by
  let p : Fin L.processors := ⟨i.val/a.width,(Nat.div_lt_iff_lt_mul widthPos).mpr (i.isLt.trans_le capacity)⟩
  have ht := Nat.mod_lt i.val widthPos
  let j : Fin L.literal := ⟨a.offset+i.val%a.width,by omega⟩
  have hp := image.literal p j
  rw [src,Nat.add_assoc]
  change m (p.val*L.stride+j.val) = _
  rw [hp]
  have hj : j.val < (P.literal p).length := (P.literal_length p).symm ▸ j.isLt
  have hindex : p.val*a.width+(j.val-a.offset) = i.val := by
    dsimp only [p,j]
    rw [Nat.add_sub_cancel_left,Nat.div_add_mod']
  have guard : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p.val*a.width+(j.val-a.offset)<bits.length :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ht _,hindex ▸ i.isLt⟩
  simp [TeamTapeInputEmit.headerWord,install,literal,hj,guard,hindex,i.isLt]
  rfl

/-- After the native deinterleaver, the contiguous bit words satisfy the exact
little-endian input relation of the physical payload decoder. -/
theorem Stripe.dense_words {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (xs : List (Word w)) (m : Memory w) (installed : (a.install P (serialized xs)).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal) (count : xs.length = a.words)
    (capacity : a.words*w ≤ L.processors*a.width) (hw : 0<w) :
    DiagonalTallyBits.WordsAt (a.image L.stride m (a.words*w)) a.dense (xs.map wordBits) := by
  apply GeometryOutput.wordsAt_of_get
  intro i
  have size : (serialized xs).length = a.words*w := (serialized_length xs).trans (congrArg (· *w) count)
  have hfit : i.val < a.words*w := size ▸ i.isLt
  rw [a.image_at m hfit]
  have hx := a.installed_bit P (serialized xs) m installed widthPos headRoom (size ▸ capacity) i
  rw [hx]
  apply DiagonalResidueRAM.word_val
  cases (serialized xs)[i.val] <;> simp [Nat.one_lt_two_pow hw.ne']

end GeometryAdvice

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section
/-! # Physical operands for unpacking a team's geometry circuit

Four public directory words specify the delivered bit array, the packed array,
its full length (including the output-reference directory), and the physical word
width. The packet uses the same six-word circuit header as the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Geometry advice directory fields for dense bits, packed words, word count and width. -/
def frame98 (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+98) = word w dense ∧ m (b+99) = word w start ∧
    m (b+100) = word w count ∧ m (b+101) = word w w

def registers : Code := .block [
  readField 50 98, readField 53 99, readField 51 100, readField 52 101,
  .copy 48 53, .constant 63 1]

/-- Load the four geometry-frame operands and retain the header pointer. -/
def beginPack : Code := .seq (.publicWord 47 0) registers

/-- Fixed instruction sequence unpacking the entire payload and gathering the query. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- Evaluate the packed Boolean gate table after its physical operands are ready. -/
def stage : Code := .seq prepare evaluate

/-- Instruction count through header loading and query gathering. -/
def prepareTicks (u count w : ℕ) : ℕ := 15 + DiagonalTallyBits.ticks count w + 12 + 11 + 7*u + 1

/-- Instruction count through the last shared gate and the validity load. -/
def stageTicks (u k count w : ℕ) : ℕ := prepareTicks u count w + (14*k+11)

/-- Memory layout for the whole packet and the gate valuation, including each query source. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (k w count : ℕ) : Prop where
  /-- The gate valuation ends before the packed advice starts. -/
  valuation : gateBase base u 0 + k ≤ start
  /-- One past the packed advice fits in an address word. -/
  packed : start+count < 2^w
  /-- One past the source stream fits in an address word. -/
  denseFit : dense+count*w < 2^w
  /-- Packed stores preserve every unread advice bit. -/
  denseSeparate : dense+count*w ≤ start ∨ start+count ≤ dense
  /-- The public query addresses fit. -/
  sourceFit : ∀ i, src i < 2^w
  /-- Gathering query bits preserves the remaining query sources. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- Unpacking the packet preserves all query sources. -/
  sourcePacked : ∀ i, src i < start ∨ start+count ≤ src i

/-- Reading the geometry directory sets all pack operands, without modifying memory. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : frame98 pub m dense start count)
    (hb : (pub 0).val+101 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m registers
  have rd : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep _ rfl rfl, by simp [TraceOK,tick]⟩
  have tr : TraceOK e.trace [] 14 := by simp [e,registers,readField,Code.block,effect,TraceOK,tick]
  have rs : Exact pub mac registers t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m registers (by decide),tr⟩
  refine ⟨e.bank,rd.seq rs,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 101) : ((pub 0) + word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val w n (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [e,registers,readField,Code.block,effect]
  simp [BinaryOp.eval,t,Function.update]
  change m ((pub 0)+word w 98).val = _ ∧ m ((pub 0)+word w 99).val = _ ∧
    m ((pub 0)+word w 100).val = _ ∧ m ((pub 0)+word w 101).val = _ ∧ _ ∧ _
  rw [val 98 (by decide),val 99 (by decide),val 100 (by decide),val 101 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 99).val = _
  rw [val 99 (by decide)]
  exact h₁

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
section
/-! # Reading the packed geometry header and gathering the input wires

The native gather dereferences the addresses following the gate records.
Its only writes are the constants and the query bits at the valuation base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

private theorem constants_outside (m : Memory w) {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

/-- Memory obtained by setting the two constant cells and gathering the public input. -/
def queryMemory (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Memory w :=
  putBits (setConstants m base) (base+2) (List.ofFn x)

/-- Gathered cells realize the query and both constants, including an empty query. -/
theorem queryMemory_loaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (queryMemory m base x) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [queryMemory, putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa [queryMemory] using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

/-- The writes leave all cells outside the constant/query interval untouched. -/
theorem queryMemory_outside (m : Memory w) (base : ℕ) (x : Fin u → Bool) (a : ℕ)
    (h : a<base ∨ base+2+u ≤ a) : queryMemory m base x a = m a := by
  rw [queryMemory, putBits_outside _ _ _ _ (by simp; omega)]
  exact constants_outside _ (by omega)

/-- The six header probes and indirect input gathers preserve all gate records and the
output-reference suffix. This contract gives the complete post-gather memory. -/
theorem headerGather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool)
    (hp : s 48 = word w start) (hone : s 63 = 1)
    (hv : gateBase base u 0 + k ≤ start) (hf : start+(6+3*k+u) < 2^w)
    (srcFit : ∀ i, src i < 2^w) (srcQuery : ∀ i, src i < base ∨ base+2+u ≤ src i)
    (hsrc : ∀ i, m (src i) = wordBit w (x i))
    (hwords : Words m start (payload w base start c src)) :
    ∃ z, Exact pub mac (.seq loadHeader gather) s m [] (12+(11+(7*u+1))) z (queryMemory m base x) ∧
      (frame base (start+6) c).loaded z := by
  let d := frame base (start+6) c
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  obtain ⟨head,_,whereAt⟩ := payload_parts hwords
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac s m start d hp hone (by omega) head
  let e := effect false q m gatherSetup
  let m₁ := setConstants m base
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m hload (by change base+1 < _; omega)
  have rs : Exact pub mac gatherSetup q m [] 11 e.bank m₁ := by
    have eqm : (effect false q m gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m _ from constants_outside _ (.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have hsep := srcQuery i
      exact ⟨srcFit i, (constants_outside m (by omega : src i < base ∨ base+2 ≤ src i)).trans (hsrc i)⟩
  obtain ⟨z,rl,hz⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u < _; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := srcQuery i; rw [hxs]; dsimp; omega)
  rw [hb,hxs] at rl
  exact ⟨z,rh.seq (rs.seq rl),hz.1⟩

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdvicePrepare
section
/-! # Full geometry-advice staging and gate valuation on physical RAM

The prefix of the bit stream encodes the ordinary six-word header, shared
AND/NOT program and input-address list. Any remaining words are packed in
the same loop and retained for the output reader. The evaluator makes no
private choices, since all geometry inputs are public.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Native preparation produces the circuit register frame and query bank, preserves
the entire packed packet, and leaves all memory outside its two write intervals intact. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u (6+3*k+u+suffix.length) w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ base+2+u ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  let words := payload w base start c src ++ suffix
  let data := words.map BurstRAM.wordBits
  let count := 6+3*k+u+suffix.length
  have hlen : data.length = count := by simp [data,words,count,payload_length]
  have hp : start+count < 2^w := L.packed
  have hd : dense+count*w < 2^w := L.denseFit
  have hv : gateBase base u 0+k ≤ start := L.valuation
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start count hframe hpub
  obtain ⟨es,b,rb,tb,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro bits h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp [BurstRAM.wordBits])
    (hlen ▸ hd) (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let packed := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks count w) b packed :=
    ⟨es,rb,hlen ▸ tb⟩
  have allWords : Words packed start words := words_after_pack m start words
  have headWords := (Words.append allWords).1
  have sources (i : Fin u) : packed (src i) = wordBit w (x i) :=
    (DiagonalTallyBits.outputMemory_outside m start _ data (hlen ▸ L.sourcePacked i)).trans (hsrc i)
  obtain ⟨z,rg,hload⟩ := headerGather_runs pub mac b packed base start src c x
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) hv
    (by dsimp [count] at hp; omega) L.sourceFit L.sourceQuery sources headWords
  refine ⟨z, queryMemory packed base x, ?_, hload, queryMemory_loaded .., ?_, ?_⟩
  · have run := rt.seq (packRun.seq rg)
    simpa only [prepare,prepareTicks,count,Nat.add_assoc,List.nil_append] using run
  · intro i
    rw [queryMemory_outside packed base x _ (.inr (by unfold gateBase at hv; omega))]
    exact allWords i
  · intro a hval hpack
    rw [queryMemory_outside packed base x a hval]
    exact DiagonalTallyBits.outputMemory_outside _ _ _ _ (hlen ▸ hpack)

/-- Running the staged geometry evaluator materializes every shared gate and returns
the validity bit. The packed references and all memory outside the valuation and
packed regions survive the whole run. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac stage s m [] (stageTicks u k (6+3*k+u+suffix.length) w) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x Fin.elim0)) ∧ z 38 = 1 ∧
      Knows base x Fin.elim0 (c.program.run (Sum.elim x Fin.elim0)) mz ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ gateBase base u 0+k ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  obtain ⟨t,mt,rp,hload,hx,hw,hkeep⟩ := prepare_runs pub mac s m base start dense src c x suffix
    L hpub hframe hbits hsrc
  have hv := L.valuation
  have hp := L.packed
  have hf : (frame base (start+6) c).fits w := ⟨by change gateBase base u 0+k ≤ start+6; omega,
    by change start+6+3*k < _; omega⟩
  obtain ⟨z,mz,rv,hbit,hone,hknows,hstable⟩ :=
    evaluate_stores_preserves pub mac base (start+6) c x Fin.elim0 t mt hf hload hx
      (payload_parts (Words.append hw).1).2.1
  refine ⟨z,mz,?_,hbit,hone,hknows,?_,?_⟩
  · simpa [stage,stageTicks] using rp.seq rv
  · intro i
    rw [hstable _ (.inr (by omega))]
    exact hw i
  · intro a hval hpack
    rw [hstable a (by unfold gateBase at hval ⊢; omega)]
    exact hkeep a (by unfold gateBase at hval; omega) hpack

/-- Staging and evaluation cost linearly many ticks in the serialized bit count,
the query length, and the number of shared gates. -/
theorem stageTicks_le (u k count w : ℕ) :
    stageTicks u k count w ≤ 8*count*(w+1)+7*u+14*k+58 := by
  have h := DiagonalTallyBits.ticks_le count w
  unfold stageTicks prepareTicks
  omega

/-- An empty private tape in one returning geometry execution fixes the entire
native execution, including the final registers and memory. -/
theorem stage_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz fs t mt n} (run : Runs pub mac stage s m es z mz) (h : TraceOK es [] n)
    (other : Runs pub mac stage s m fs t mt) : es = fs ∧ z = t ∧ mz = mt :=
  unique_returns (c := stage) (by decide) run other
    (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [h.2.1])

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteWideBoot
section
/-! # Deinterleaving the first finite-field startup frame for any batch size

The small-batch proof needs the 81 extended-frame words even when there is
only one processor in a team. Three initialized boot-frame fields suffice to
read the occupied bits in consecutive literal stripes. The width is computed
from the actual bit count and processor count by one division.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteBoot

open GeometryAdvice RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of occupied positions per processor, allowing a final partial stripe. -/
def width (count processors : ℕ) := (count-1)/processors + 1

/-- At every positive team size, all bits fit, including the entire frame
on the single processor when the batch size is one. -/
theorem capacity (count processors : ℕ) (hp : 0 < processors) : count ≤ processors * width count processors := by
  have h : (count-1)/processors < width count processors := Nat.lt_succ_self _
  have hh := (Nat.div_lt_iff_lt_mul hp).mp h
  rw [Nat.mul_comm] at hh
  omega

/-- Any interval large enough in aggregate also fits the rounded local stripe. -/
theorem width_le {count processors bound : ℕ} (hc : 0 < count) (hp : 0 < processors)
    (h : count ≤ processors*bound) : width count processors ≤ bound := by
  unfold width
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.mul_comm]
  omega

/-- The literal address, bit count, and dense destination from the original
31-word boot frame. The memory word length fixes the serialized field length. -/
def bootStripe (a : AdviceLayout) (f : BroadcastFrame) (words : ℕ) : Stripe :=
  ⟨a.offset,width a.count f.processors,a.dst,words⟩

/-- Compute the real stripe width, processor stride, and loop bounds solely
from initial frame fields 1–4 and 26–28. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 17 2,
  readFrame 2 62 63 1,readFrame 3 62 63 2,readFrame 4 62 63 3,readFrame 5 62 63 4,
  readFrame 6 62 63 26,readFrame 12 62 63 27,readFrame 8 62 63 28,
  .binary .sub 11 2 1,.binary .mul 11 11 5,.binary .mul 16 4 17,.binary .add 11 16 11,
  .binary .sub 7 12 1,.binary .div 7 7 3,.binary .add 7 7 1,.copy 13 0]

/-- The fixed all-batch startup loop uses the same native bit-copy table as the
later geometry reader, at its own initialized frame addresses. -/
def readWideLiteralAdvice : Code := .seq setup (.whileLt 13 12 copyStripeBit)

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Actual startup instructions set the bit-copy loop registers. The computation
needs no previously installed extended-frame word. -/
theorem setup_run {w : ℕ} (a : AdviceLayout) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (frame : f.At (readings pub) (readings m)) (layout : a.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (hc : 0 < a.count) (bound : a.dst + a.count < 2^w) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      readings t 1 = 1 ∧ readings t 6 = a.offset ∧ readings t 7 = width a.count f.processors ∧
      readings t 8 = a.dst ∧ readings t 11 = f.stride ∧ readings t 12 = a.count ∧ readings t 13 = 0 := by
  obtain ⟨_,R,procs,lit,link,_,_⟩ := frame
  obtain ⟨o,count,dest⟩ := layout
  have room : readings pub 0 + 31 < 2^w := fit.frame.trans_lt ((Nat.le_add_right f.dst f.header).trans_lt fit.out)
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at room
  have widthFit : (a.count-1)/f.processors + 1 < 2^w := by
    have h := Nat.div_le_self (a.count-1) f.processors
    omega
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,procs,lit,link,count,hw]
    have := fit.three
    have := fit.procs
    omega
  obtain ⟨es,z,run,ct,hz⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,z,run,ct,?_⟩
  rw [hz]
  simp (config := {decide := true}) [setup,Code.block,Code.evalNat,readFrameFixed,addressOp,
    BroadcastFrame.stride,width,R,procs,lit,link,o,dest,count,Nat.mul_comm]

end FiniteBoot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionHeaderFields
section
/-! # The mode bit, auxiliary bits and subtotal fields in a common transmission header

Evaluation carries fixed-width little-endian subtotal claims in row-major order.
The unit branch uses the all-zero header of the same physical length. The copied
words, including a possible zero padding suffix, supply the actual native tally
reader at the address immediately following the mode and auxiliary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- Evaluation-mode spelling for a candidate list of subtotal fields. -/
def spelling (aux : List Bool) (fields : List (List Bool)) : List Bool :=
  true :: (aux ++ fields.flatten)

/-- Canonical evaluation header carrying each team's actual subtotal words. -/
def evaluation (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) : List Bool :=
  spelling aux (DiagonalTallyRAM.broadcast b claims)

/-- The all-zero unit-mode header occupies the same reserved range. -/
def unit (length : ℕ) : List Bool := List.replicate length false

/-- Append exactly the unused zero bits of a fixed-width transmission header. -/
def padded (header : List Bool) (extra : ℕ) := header ++ List.replicate extra false

/-- The canonical claim bank has exactly one field per team and coordinate. -/
theorem field_count (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).length = R*d := by simp [DiagonalTallyRAM.broadcast]

/-- Every canonical subtotal word has the public field width, including zero-width words. -/
theorem field_width (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    ∀ xs ∈ DiagonalTallyRAM.broadcast b claims, xs.length = b := by
  intro xs h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_wordBits _

/-- Number of literal subtotal bits broadcast in row-major order. -/
theorem flat_length (claims : Fin R → Fin d → ℕ) (b : ℕ) :
    (DiagonalTallyRAM.broadcast b claims).flatten.length = R*d*b := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr (field_width claims b),
    List.sum_replicate_nat, field_count]

/-- One mode bit, the auxiliary bit string, and the full common subtotal bank. -/
theorem evaluation_length (aux : List Bool) (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    (evaluation aux b claims).length = 1+aux.length+R*d*b := by
  simp only [evaluation,spelling,List.length_cons,List.length_append,flat_length]; omega

/-- Equal physical lengths of the canonical unit and zero-padded evaluation spellings. -/
theorem unit_length (aux : List Bool) (b extra : ℕ) (claims : Fin R → Fin d → ℕ) :
    (unit (1+aux.length+R*d*b+extra)).length = (padded (evaluation aux b claims) extra).length := by
  simp [unit,padded,evaluation_length]

/-- Every bit occupies one shared-memory word, with its literal Boolean value. -/
def FlatAt (m : Memory w) (base : ℕ) (xs : List Bool) : Prop :=
  ∀ i : Fin xs.length, m (base+i.val) = word w xs[i].toNat

/-- Read the initial segment of a copied physical bit bank. -/
theorem FlatAt.left {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m base xs := by
  intro i
  have hi : i.val < (xs++ys).length := by simp; omega
  have k := h ⟨i.val,hi⟩
  change m (base+i.val) = word w (xs++ys)[i.val].toNat at k
  rwa [List.getElem_append_left i.isLt] at k

/-- Read the suffix at the physical address following the initial segment. -/
theorem FlatAt.right {m : Memory w} {base : ℕ} {xs ys : List Bool} (h : FlatAt m base (xs++ys)) :
    FlatAt m (base+xs.length) ys := by
  intro i
  have hi : xs.length+i.val < (xs++ys).length := by simp
  have k := h ⟨xs.length+i.val,hi⟩
  change m (base+(xs.length+i.val)) = word w (xs++ys)[xs.length+i.val].toNat at k
  change m ((base+xs.length)+i.val) = word w ys[i.val].toNat
  simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left,Nat.add_assoc] using k

private theorem bitsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List Bool)
    (read : FlatAt m base xs) : DiagonalTallyBits.BitsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    have h := read ⟨0,by simp⟩
    change m (base+0) = word w x.toNat at h
    have fit : x.toNat < 2^w := by have one := Nat.one_lt_two_pow hw.ne'; cases x <;> simp_all
    refine ⟨by rw [Nat.add_zero] at h; rw [h,word_val w _ fit],?_⟩
    exact ih (base+1) (FlatAt.right (xs := [x]) (ys := xs) read)

/-- Turn actual contiguous Boolean words into the nested native reader's per-field input.
At positive machine width both bit values have their ordinary natural readings. -/
theorem fieldsFromFlat {m : Memory w} (hw : 0 < w) (base : ℕ) (xs : List (List Bool))
    (read : FlatAt m base xs.flatten) : DiagonalTallyBits.WordsAt m base xs := by
  induction xs generalizing base with
  | nil => trivial
  | cons x xs ih =>
    change FlatAt m base (x++xs.flatten) at read
    exact ⟨bitsFromFlat hw base x read.left, ih (base+x.length) read.right⟩

/-- The first subtotal field begins immediately after the copied mode bit and auxiliary string. -/
theorem fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (read : FlatAt m copyBase (spelling aux xs)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := by
  have tail : FlatAt m (copyBase+1) (aux++xs.flatten) :=
    FlatAt.right (xs := [true]) (ys := aux++xs.flatten) read
  exact fieldsFromFlat hw _ xs tail.right

/-- The same absolute field addresses are read from a header whose reservation ends in zeros. -/
theorem fieldsAt_padded {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (xs : List (List Bool)) (extra : ℕ) (read : FlatAt m copyBase (padded (spelling aux xs) extra)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) xs := fieldsAt hw copyBase aux xs read.left

/-- Specialization to the exact field values used to construct an evaluation run. -/
theorem evaluation_fieldsAt {m : Memory w} (hw : 0 < w) (copyBase : ℕ) (aux : List Bool)
    (b : ℕ) (claims : Fin R → Fin d → ℕ) (read : FlatAt m copyBase (evaluation aux b claims)) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (DiagonalTallyRAM.broadcast b claims) :=
  fieldsAt hw copyBase aux _ read

/-- The native reader interprets a flat claim bank in consecutive fields of the public width. -/
def splitFields (width count : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.replicate count width).splitLengths bits

/-- Splitting at the public field boundaries consumes all bits of a correctly sized bank. -/
theorem splitFields_flatten (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    (splitFields width count bits).flatten = bits :=
  List.flatten_splitLengths _ _ (by rw [List.sum_replicate_nat,h])

/-- Every interpreted field has the public width, also when that width is zero. -/
theorem splitFields_width (width count : ℕ) (bits : List Bool) (h : bits.length = count*width) :
    ∀ s ∈ splitFields width count bits, s.length = width := by
  have eq := List.map_splitLengths_length bits (List.replicate count width) (by rw [List.sum_replicate_nat,h])
  intro s hs
  have mem := List.mem_map_of_mem (f := List.length) hs
  change s.length ∈ ((List.replicate count width).splitLengths bits).map List.length at mem
  rw [eq] at mem
  exact (List.mem_replicate.mp mem).2

private theorem split_flatten (xs : List (List Bool)) :
    (xs.map List.length).splitLengths xs.flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Reading the canonical flat bit bank restores the exact original subtotal fields. -/
theorem splitFields_broadcast (b : ℕ) (claims : Fin R → Fin d → ℕ) :
    splitFields b (R*d) (DiagonalTallyRAM.broadcast b claims).flatten =
      DiagonalTallyRAM.broadcast b claims := by
  have lengths := List.map_eq_replicate_iff.mpr (field_width claims b)
  rw [field_count] at lengths
  rw [splitFields,← lengths,split_flatten]

/-- An arbitrary correctly sized copied claim string directly supplies the native
reader's consecutive fixed-width fields. -/
theorem splitFieldsAt {m : Memory w} (hw : 0 < w) (copyBase width count : ℕ) (aux raw : List Bool)
    (size : raw.length = count*width) (read : FlatAt m copyBase (true :: (aux++raw))) :
    DiagonalTallyBits.WordsAt m (copyBase+1+aux.length) (splitFields width count raw) := by
  apply fieldsAt hw copyBase aux
  rwa [spelling,splitFields_flatten width count raw size]

/-- Exactly one literal flat claim string decodes to a given bounded table of counts.
Fixed-width splitting and flattening are inverse even for empty banks or zero-width fields. -/
theorem unique_claim_bits (claims : Fin R → Fin d → ℕ) (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) :
    ∃! raw : List Bool, raw.length = R*d*b ∧
      ∀ i j, DiagonalTallyRAM.fieldWord w (splitFields b (R*d) raw) i j = word w (claims i j) := by
  let fields := DiagonalTallyRAM.broadcast b claims
  refine ⟨fields.flatten,⟨flat_length claims b,?_⟩,?_⟩
  · intro i j
    rw [show splitFields b (R*d) fields.flatten = fields from splitFields_broadcast ..]
    exact DiagonalTallyRAM.fieldWord_broadcast claims fits i j
  · rintro raw ⟨n,h⟩
    have hu := DiagonalTallyRAM.unique_broadcast claims hb fits
    have eq := hu.unique (y₁ := splitFields b (R*d) raw) (y₂ := fields)
      ⟨by simp [splitFields],splitFields_width b (R*d) raw n,h⟩
      ⟨field_count claims b,field_width claims b,DiagonalTallyRAM.fieldWord_broadcast claims fits⟩
    rw [← eq,splitFields_flatten b (R*d) raw n]

/-- Every evaluation header whose interpreted claims pass the actual native tally checks
is the canonical spelling of the checked local counts. The auxiliary bits are fixed here. -/
theorem evaluation_of_complete_runs (aux bits : List Bool) (claims : Fin R → Fin d → ℕ)
    (hb : b ≤ w) (fits : ∀ i j, claims i j < 2^b) (count : bits.length = R*d*b)
    (f : Fin R → DiagonalTallyRAM.Frame) (pub : Fin R → Arg → Word w)
    (mac : Fin R → TeamOpcode.Macros w 8) (s : Fin R → Bank w) (m : Fin R → Memory w)
    (rs : Fin R → List (ℕ × ℕ)) (hf : ∀ i, (f i).dim = d ∧ (f i).team = i.val)
    (input : ∀ i, DiagonalTallyRAM.Input (f i) (pub i) (m i) (rs i) (splitFields b (R*d) bits))
    (localCounts : ∀ i (j : Fin d), DiagonalTallyScatter.after (f i).localBase (rs i) (m i)
      ((f i).localBase+j.val) = word w (claims i j))
    (accepted : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.complete (s i) (m i) es t mt) :
    true :: (aux++bits) = evaluation aux b claims := by
  have eq := DiagonalTallyRAM.broadcast_of_complete_runs claims hb fits (splitFields b (R*d) bits)
    (by simp [splitFields]) (splitFields_width b (R*d) bits count) f pub mac s m rs hf input localCounts accepted
  rw [evaluation,spelling,← eq,splitFields_flatten b (R*d) bits count]

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionImageDirectory
section
/-! # Reading the scheduler's physical directory throughout transmission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM


variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

private theorem frame_slot (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) {j : ℕ} (hj : j < 21) :
    (directoryFrame pub m (Fin.ofNat _ j)).val = before (l.frame + j) := by
  have inside := l.contains_offset (a := .frame) hj
  have hfit : l.frame + j < 2^w := al.address inside
  have addr := addFieldVal (pub 0) j (hf ▸ hfit)
  change readings m (pub 0 + Fin.ofNat _ j).val = _
  rw [addr,hf]
  exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
    (al.separate .frame .ordinals _ (by decide) inside)
    (al.separate .frame .offsets _ (by decide) inside) (al.separate .frame .used _ (by decide) inside)

/-- The count read by the transmission setup is the actual scheduler's record count. -/
theorem image_count (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    (directoryFrame pub m 13).val = l.count :=
  (frame_slot image al pub hf (j := 13) (by decide)).trans loaded.2.2.1

/-- The descriptor cursor starts at the base of the allocated seven-word records. -/
theorem image_records (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 12 = Fin.ofNat _ l.records := by
  have h : (directoryFrame pub m 12).val = l.records :=
    (frame_slot image al pub hf (j := 12) (by decide)).trans loaded.2.1
  rw [← h, Fin.ofNat_val_eq_self]

/-- The separate ordinal cursor starts at its allocated base. -/
theorem image_ordinals (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 20 = Fin.ofNat _ l.ordinals := by
  have h : (directoryFrame pub m 20).val = l.ordinals :=
    (frame_slot image al pub hf (j := 20) (by decide)).trans loaded.2.2.2.2.2.2
  rw [← h, Fin.ofNat_val_eq_self]

/-- Each local destination interval fits a machine word and excludes the descriptor
and ordinal arrays. A pure sender has no destination to check. -/
def Range.directorySeparated (r : Range w) (self : Word w) (l : TableLayout) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧ ∀ a, l.contains .records a ∨ l.contains .ordinals a →
      a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

private theorem prefix_at (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (bits : ℕ → ℕ → Bool) (k : ℕ) (a : ℕ) (inside : l.contains .records a ∨ l.contains .ordinals a)
    (sep : ∀ i < k, (rows i).directorySeparated self l) :
    tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tableMemory,Range.apply]
    have prior := ih (fun i hi => sep i (hi.trans k.lt_succ_self))
    cases sel : (rows k).selected self with
    | none => exact prior
    | some role =>
      cases role with
      | none => exact prior
      | some mode =>
        let r := rows k
        have h := sep k k.lt_succ_self mode sel
        exact (rangeMemory_eq_of_outside mode pub (r.bank self) _ _ r.width.val a
          (fun d hd => (h d hd).1) (fun d hd => (h d hd).2 a inside)).trans prior

/-- At every iteration the physical load from the current memory reads the original
seven record words and the ordinal installed by the scheduler. -/
theorem image_directory (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (sep : ∀ j < l.count, (tableRange l m j).directorySeparated (directoryFrame pub m 0) l)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (hi : i < (directoryFrame pub m 13).val) :
    rangeAt (tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i)
      (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = tableRange l m i := by
  rw [image_count image al pub hf loaded] at hi
  rw [image_records image al pub hf loaded, image_ordinals image al pub hf loaded]
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  let M := tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i
  have stay (a : ℕ) (h : l.contains .records a ∨ l.contains .ordinals a) : M a = m a :=
    prefix_at _ _ _ bits i a h (fun j hj => sep j (hj.trans hi))
  have fieldAddr (k : Fin 7) : l.contains .records (7*i+l.records+k.val) := l.contains_record hi k.isLt
  have baseVal : base.val = 7*i+l.records := by
    have room := al.address (fieldAddr 0)
    have bound : l.records+i*7 < 2^w := by omega
    exact (cursorVal l.records 7 i bound).trans (by omega)
  have first : M base.val = m base.val := by
    rw [baseVal]
    exact stay _ (Or.inl (by simpa using fieldAddr 0))
  have field (k : Fin 7) : M (base + Fin.ofNat _ k.val).val = m (base + Fin.ofNat _ k.val).val := by
    have addr := fieldAddr k
    have bound := al.address addr
    rw [addFieldVal base k.val (baseVal ▸ bound),baseVal]
    exact stay _ (Or.inl addr)
  have ordinal : M ord.val = m ord.val := by
    have inside := l.contains_offset (a := .ordinals) hi
    have bound : l.ordinals+i*1 < 2^w := by simpa only [TableLayout.base, Nat.mul_one] using al.address inside
    have val : ord.val = l.ordinals+i := (cursorVal l.ordinals 1 i bound).trans (by rw [Nat.mul_one])
    rw [val]
    exact stay _ (Or.inr inside)
  change rangeAt M base ord = rangeAt m base ord
  unfold rangeAt
  congr 1
  · exact field 1
  · exact field 2
  · exact field 3
  · exact field 4
  · exact field 5
  · exact field 6

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegCapacity
section
/-! # Capacity of the two-hop schedule of the actual descriptor table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset Filter VPVNP.BurstRAM

/-- Bit width charged to this team's exterior budget by one descriptor. A
co-located pair is processed locally, and hence has zero exterior width. -/
def TableRow.exteriorWidth (r : TableRow) (u : ℕ) : ℕ :=
  if r.first ≠ r.second ∧ (r.first = u ∨ r.second = u) then r.width else 0

private theorem index_injective {R a b c d : ℕ} (hb : b < R) (hd : d < R)
    (h : a*R+b = c*R+d) : a = c ∧ b = d := by
  have smaller {x y p q : ℕ} (hxy : x < y) (hp : p < R) : x*R+p < y*R+q := by
    have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at h
    omega
  have eq : a = c := by
    rcases lt_trichotomy a c with hlt | eq | hgt
    · exact False.elim ((smaller (q := d) hlt hb).ne h)
    · exact eq
    · exact False.elim ((smaller (q := b) hgt hd).ne h.symm)
  subst c
  exact ⟨rfl,by omega⟩

/-- A valid row-major pair key identifies precisely one unordered pair. -/
theorem TableLayout.pairKey_eq_iff (l : TableLayout) {a b c d : ℕ}
    (ha : a < l.teams) (hb : b < l.teams) (hc : c < l.teams) (hd : d < l.teams) :
    l.pairKey a b = l.pairKey c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨lo,hi⟩ := index_injective (max_lt ha hb) (max_lt hc hd) h
    change min a b = min c d at lo
    omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · simp only [TableLayout.pairKey, min_comm, max_comm]

private theorem demand_rows (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u v : Fin l.teams) :
    Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count,
      if (row i).first ≠ (row i).second ∧
        ((row i).first = u.val ∧ (row i).second = v.val ∨ (row i).first = v.val ∧ (row i).second = u.val)
      then (row i).width else 0 := by
  by_cases e : u = v
  · subst v
    rw [Routing.demand, ite_eq_left rfl]
    symm
    apply sum_eq_zero
    intro i _
    split
    next h => exact False.elim (h.1 ((h.2.elim id id).1.trans (h.2.elim id id).2.symm))
    next => rfl
  · have mono : Monotone (@Fin.val l.teams) := fun _ _ h => h
    simp only [Routing.demand, ite_eq_right e, TableLayout.widthMatrix, TableLayout.pairWidth,
      mono.map_min, mono.map_max]
    apply sum_congr rfl
    intro i hi
    obtain ⟨ha,hb⟩ := labels i (mem_range.mp hi)
    simp only [← show l.pairKey u.val v.val = min u.val v.val*l.teams+max u.val v.val from rfl,
      l.pairKey_eq_iff ha hb u.isLt v.isLt]

private theorem row_width_sum {R : ℕ} (r : TableRow) (u : Fin R) (ha : r.first < R) (hb : r.second < R) :
    (∑ v : Fin R, if r.first ≠ r.second ∧
      (r.first = u.val ∧ r.second = v.val ∨ r.first = v.val ∧ r.second = u.val)
      then r.width else 0) = r.exteriorWidth u := by
  by_cases eq : r.first = r.second
  · simp [eq, TableRow.exteriorWidth]
  simp only [TableRow.exteriorWidth, ne_eq, eq, not_false_eq_true, true_and]
  by_cases a : r.first = u.val
  · have b : r.second ≠ u.val := fun h => eq (a.trans h.symm)
    let t : Fin R := ⟨r.second,hb⟩
    have partner (v : Fin R) : r.second = v.val ↔ v = t :=
      ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
    simp [a, b, partner]
  · by_cases b : r.second = u.val
    · let t : Fin R := ⟨r.first,ha⟩
      have partner (v : Fin R) : r.first = v.val ↔ v = t :=
        ⟨fun e => Fin.ext e.symm,fun e => (congrArg Fin.val e).symm⟩
      simp [a, b, partner]
    · simp [a, b]

/-- Summing the table-driven demand over all partners counts every incident
nonlocal descriptor once, with its entire width, and counts local rows zero times. -/
theorem TableLayout.demand_sum_eq (l : TableLayout) (row : ℕ → TableRow)
    (labels : ∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) (u : Fin l.teams) :
    ∑ v, Routing.demand (l.widthMatrix row) u v = ∑ i ∈ range l.count, (row i).exteriorWidth u := by
  simp_rw [demand_rows l row labels]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact row_width_sum _ _ (labels i (mem_range.mp hi)).1 (labels i (mem_range.mp hi)).2

/-- At the manuscript's rounded link scale, the actual per-team widths of the
descriptor table guarantee room for the common prefix and both directions of
every physical block. The threshold precedes the team count and table. -/
theorem eventually_table_leg_capacity {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (l : TableLayout) (row : ℕ → TableRow),
      (∀ i < l.count, (row i).first < l.teams ∧ (row i).second < l.teams) → ∀
      (hR : 2 < l.teams) (f : BroadcastFrame), 1 ≤ f.processors →
      (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) → (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) →
      f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      ∀ u v, f.header + Routing.legLoad hR (l.widthMatrix row) u v +
        Routing.legLoad hR (l.widthMatrix row) v u ≤ f.capacity := by
  filter_upwards [Routing.eventually_fit_block hξ gap] with n h
  intro l row labels hR f procs teams header link budget u v
  have widthBudget (x : Fin l.teams) := (l.demand_sum_eq row labels x).le.trans (budget x)
  simpa only [BroadcastFrame.capacity, link, Nat.mul_comm f.processors] using
    h f.processors l.teams f.header hR procs teams header (l.widthMatrix row) widthBudget u v

/-- At every sufficiently large length, the actual memory image supplies the endpoint
schedule, both addresses of the relay traversal, and the fitted span of every native
row. Only the descriptor widths enter the incident exterior budget. -/
theorem eventually_table_schedule {α ξ : ℝ} (hξ : 0 ≤ ξ) (gap : ξ+2*α < 1/25) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : ℕ) (l : TableLayout) (row : ℕ → TableRow)
      (before : ℕ → ℕ) (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame)
      (teams : f.teams = l.teams),
      l.Image row before (readings m) → l.Allocated w → l.RowsFit w row → l.recordsMatch row before →
      (pub 0).val = l.frame → l.frameFields before → f.At (readings pub) (readings m) →
      f.Fits w (pub 0).val → (l.teams : ℝ) ≤ (n : ℝ) ^ (2*α) →
      (f.header : ℝ) ≤ f.processors * (n : ℝ) ^ (24/25 : ℝ) → f.link = TeamScales.link ξ l.teams n →
      (∀ u : Fin l.teams, ∑ i ∈ range l.count, (row i).exteriorWidth u ≤
        TeamScales.exterior ξ f.processors n / 64) →
      Transmission.Schedule f (Transmission.tableWidth l row teams) pub m ∧
      RelayRooms w l.teams (fun u y => l.partnerLength row u f.team y) (readings pub) (readings m) f.team ∧
      ∀ i < l.count, Transmission.ScheduledRange f (Transmission.tableWidth l row teams)
        (Transmission.tableRange l m i) := by
  filter_upwards [eventually_table_leg_capacity hξ gap] with n cap
  intro w l row before pub m f teams image al rowsFit initial hf loaded im fit scale head link budget
  have capacity := cap l row (fun i hi => (rowsFit.labels i hi).2) al.teamCount f fit.procs scale head link budget
  exact ⟨Transmission.Schedule.of_table image al pub hf loaded f im fit teams capacity,
    image.relayRooms al (readings pub) hf loaded f im fit capacity,
    fun _ hi => Transmission.ScheduledRange.of_table image al rowsFit initial f teams hi⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionMultiplicity
section
/-! # Multiplicity of the physical transmission program

An assignment consists of exactly one bit for each locally shared slot. Every
permitted assignment gives one returning native history, and every such history
has a permitted assignment. Remote sends are checked against the actual source
word along the memory trajectory of that assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Two chronological streams agree exactly when their assignments agree at every
locally shared slot. There are no spurious choices from padding or other teams. -/
theorem tableChoiceBits_eq_iff_slot_eq (rows : ℕ → Range w) (self : Word w) (a b : ℕ → ℕ → Bool) (k : ℕ) :
    tableChoiceBits rows self a k = tableChoiceBits rows self b k ↔
      ∀ i < k, (rows i).selected self = some (some .sharedHere) →
        ∀ j < (rows i).width.val, a i j = b i j := by
  simp only [tableChoiceBits_eq_iff, Range.choiceBits_eq_iff]

/-- Admitted words have one position per locally shared slot and pass every physical
role check on the actual successive memories. -/
def PermittedWords (rows : ℕ → Range w) (pub : Arg → Word w) (m : Memory w) :=
  {b : Fin (choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val) → Bool //
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val = List.ofFn b}

/-- A native return, retaining the complete chronological trace, final registers and memory. -/
def TableReturn (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros transmitRanges s m z.1 z.2.1 z.2.2}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Every opcode of the entire transmit-ranges traversal is native. -/
theorem transmitRanges_native : ∀ pc, transmitRanges.program.tag pc = .native := by decide

/-- Replaying any admitted representative of a returned choice word gives the actual
final memory, the incident-only cost bound and positive sign at every transmission event. -/
theorem table_return_effects (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i))
    (r : TableReturn pub macros s m)
    (word : r.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits rows
      (directoryFrame pub m 0) bits (directoryFrame pub m 13).val) :
    r.val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      traceCost r.val.1 ≤ setup.slots + (20 + decision.depth)*(directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 ∧
      ∀ e ∈ r.val.1, e.sign = .plus := by
  obtain ⟨fs,u,canon,cb,cost⟩ := table_runs_bits rows pub macros m s bits table allowed
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = r.val.1.flatMap TeamRAM.Event.choices ++ [] :=
    congrArg (· ++ []) (cb.trans word.symm)
  obtain ⟨et,_,em⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native canon r.property he
  exact ⟨em.symm,et ▸ cost,r.property.positive (by decide)⟩

/-- A guess-preserving bijection between the finite permitted slot assignments and the
actual returning execution histories of the sparse transmission program. -/
theorem table_return_equiv (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i)) :
    ∃ e : PermittedWords rows pub m ≃ TableReturn pub macros s m,
      ∀ b, (e b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
  classical
  have make (b : PermittedWords rows pub m) : ∃ r : TableReturn pub macros s m,
      r.val.1.flatMap TeamRAM.Event.choices = List.ofFn b.val := by
    obtain ⟨bits,ok,h⟩ := b.property
    obtain ⟨es,t,run,stream,_⟩ := table_runs_bits rows pub macros m s bits (table bits) ok
    exact ⟨⟨⟨es,t,_⟩,run⟩,stream.trans h⟩
  choose f hf using make
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, hf⟩
  · intro a b he
    apply Subtype.ext
    exact List.ofFn_injective ((hf a).symm.trans (he ▸ hf b))
  · intro r
    obtain ⟨bits,ok,_,he⟩ := table_sound rows pub macros m s table safe r.property
    let xs := tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val
    let k := choiceOffset rows (directoryFrame pub m 0) (directoryFrame pub m 13).val
    have hk : xs.length = k := tableChoiceBits_length ..
    let b (j : Fin k) := xs[j.val]'(j.isLt.trans_eq hk.symm)
    have hx : List.ofFn b = xs := by
      apply List.ext_getElem (by simp [hk])
      intro i _ _
      simp [b]
    let a : PermittedWords rows pub m := ⟨b,bits,ok,hx.symm⟩
    refine ⟨a, ?_⟩
    have hstream : (f a).val.1.flatMap TeamRAM.Event.choices ++ [] =
        r.val.1.flatMap TeamRAM.Event.choices ++ [] := by rw [hf, he]; exact congrArg (· ++ []) hx
    obtain ⟨het,heb,hem⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native (f a).property r.property hstream
    exact Subtype.ext (Prod.ext het (Prod.ext heb hem))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATransmissionTicks
section
/-! # Native cost of copying or checking assigned transmission bits

A team scans every public row once. An interval contributes per-bit work only
when the team is an endpoint. This includes co-located shared intervals whose
bits are guessed once, and co-located data copied directly to their cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Finset

variable {w : ℕ}

/-- The payload work of any active mode costs at most 107 native ticks per
bit, including its cursor and loop guard. -/
theorem Range.teamCost_le_roleBits (r : Range w) (self : Word w) :
    r.teamCost self ≤ 107*(if self = r.teamA ∨ self = r.teamB then r.width.val else 0) := by
  by_cases h : self = r.teamA ∨ self = r.teamB
  · rw [ite_eq_left h]
    unfold Range.teamCost
    cases r.selected self with
    | none => simp
    | some role =>
      cases role with
      | none => simp [payloadCost]
      | some mode =>
        change r.width.val*(mode.bitCode.slots+2) ≤ 107*r.width.val
        rw [Nat.mul_comm 107]
        exact Nat.mul_le_mul_left _ (by cases mode <;> decide)
  · obtain ⟨ha,hb⟩ := not_or.mp h
    simp [Range.teamCost,Range.selected,decision,Decision.role,Range.bank,ha,hb,payloadCost]
    split <;> (try split) <;> rfl

/-- Bit charge on the sending and receiving ends can be bounded by the four
actual counters used in the cube allocation. Co-located intervals are charged
at most twice in the upper bound. -/
theorem sum_teamCost_le {N R : ℕ} (rows : ℕ → Range w) (self : Word w) (u : Fin R)
    (src dst : Fin N → Fin R) (data : Fin N → Bool)
    (ends : ∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧
      (self = (rows i).teamB ↔ dst i = u)) :
    ∑ i ∈ range N, (rows i).teamCost self ≤
      107*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u +
        Routing.teamBits src (fun i ↦ (rows i).width.val) data u) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Routing.teamBits, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  apply ((rows i).teamCost_le_roleBits self).trans
  simp only [(ends i).1,(ends i).2]
  apply Nat.mul_le_mul_left
  by_cases ha : src i = u <;> by_cases hb : dst i = u <;> cases data i <;> simp [ha,hb]

/-- With the allocated shared and incoming data widths and the literal-source
budget of §7, the concrete bound for the entire native transmission pass
is linear in the public descriptor count and the exterior budget. -/
theorem eventually_transmitTicks {ξ α : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (r N R : ℕ) (rows : ℕ → Range w) (self : Word w) (u : Fin R)
      (src dst : Fin N → Fin R) (data : Fin N → Bool),
      (∀ i : Fin N, (self = (rows i).teamA ↔ src i = u) ∧ (self = (rows i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (rows i).width.val) data u) ≤ TeamScales.exterior ξ r n →
      Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤ 3*r*TeamScales.literal α n →
      setup.slots+(20+decision.depth)*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤
        24*(N+1)+TeamScales.exterior ξ r n := by
  filter_upwards [TeamScales.eventually_literals_le gap 768] with n hn
  intro r N R rows self u src dst data ends assigned outgoing
  have large := hn r
  have outer : 256*Routing.teamBits src (fun i ↦ (rows i).width.val) data u ≤
      TeamScales.exterior ξ r n := by
    have h := Nat.mul_le_mul_left 256 outgoing
    have eq : 256*(3*r*TeamScales.literal α n) = 768*r*TeamScales.literal α n := by ring
    exact (h.trans_eq eq).trans large
  have cost := sum_teamCost_le rows self u src dst data ends
  change 19+24*N+(∑ i ∈ range N, (rows i).teamCost self)+1 ≤ _
  omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0287x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionLastWrite
section
/-! # Final consumer words after all transmission rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The bank at a bit offset of the selected row, with its cursor in register 16. -/
def Range.bitBank (r : Range w) (team : Word w) (j : ℕ) : Bank w :=
  Function.update (r.bank team) 16 (Fin.ofNat _ j)

/-- Memory just before the bit handler reads its source, after all preceding rows
and the already processed slots of the current row. -/
def bitMemory (rows : ℕ → Range w) (team : Word w) (pub : Arg → Word w) (m : Memory w)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (mode : Role) (j : ℕ) : Memory w :=
  rangeMemory mode pub ((rows i).bank team) (tableMemory rows team pub m bits i) (bits i) j

/-- A bit is the last physical writer of one consumer address in a table prefix. -/
structure LastWrite (rows : ℕ → Range w) (team : Word w) (count i : ℕ)
    (mode : Role) (j a : ℕ) : Prop where
  /-- The nominated writer belongs to the executed prefix. -/
  row_lt : i < count
  /-- The nominated offset is processed by its row. -/
  slot_lt : j < (rows i).width.val
  /-- The nominated role is the one selected on the executing team. -/
  selected : (rows i).selected team = some (some mode)
  /-- The nominated handler writes this address. -/
  hit : mode.writes ((rows i).bitBank team j) a
  /-- Later offsets of this row leave the address alone. -/
  laterBits : ∀ k, j < k → k < (rows i).width.val → ¬mode.writes ((rows i).bitBank team k) a
  /-- No selected role in any remaining row writes the address. -/
  laterRows : ∀ later, i < later → later < count → ∀ nextMode,
    (rows later).selected team = some (some nextMode) → ∀ k < (rows later).width.val,
      ¬nextMode.writes ((rows later).bitBank team k) a

private theorem row_preserves (r : Range w) (team : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → Bool) (a : ℕ)
    (apart : ∀ mode, r.selected team = some (some mode) → ∀ j < r.width.val,
      ¬mode.writes (r.bitBank team j) a) : r.apply team pub m bits a = m a := by
  unfold Range.apply
  cases sel : r.selected team with
  | none => rfl
  | some role =>
    cases role with
    | none => rfl
    | some mode =>
      have keep (k : ℕ) (hk : k ≤ r.width.val) : rangeMemory mode pub (r.bank team) m bits k a = m a := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have miss := apart mode sel k hk
          unfold Range.bitBank at miss
          rw [rangeMemory,Role.output_at,ite_eq_right miss]
          exact ih (Nat.le_of_succ_le hk)
      exact keep r.width.val le_rfl

/-- The final consumer word equals the payload read by its last writer from the
true intermediate memory of that physical row and bit. -/
theorem LastWrite.readback {rows : ℕ → Range w} {team : Word w} {count i : ℕ}
    {mode : Role} {j a : ℕ} (h : LastWrite rows team count i mode j a) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) :
    tableMemory rows team pub m bits count a =
      mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
  have after (t : ℕ) (ht : i < t) (endAt : t ≤ count) :
      tableMemory rows team pub m bits t a =
        mode.payload pub ((rows i).bitBank team j) (bitMemory rows team pub m bits i mode j) (bits i j) := by
    induction t with
    | zero => omega
    | succ k ih =>
      rw [tableMemory]
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with earlier | rfl
      · rw [row_preserves (rows k) team pub _ (bits k) a (h.laterRows k earlier endAt)]
        exact ih earlier (Nat.le_of_succ_le endAt)
      · exact (rows i).readback team pub _ _ h.selected h.slot_lt h.hit h.laterBits
  exact after count h.row_lt le_rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionDataImage
section
/-! # Reading a compiled data row from the scheduled transmission directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission.DataWriter

open VPVNP.BurstRAM Packing.Directory
open Packing.Directory.ISA (putWords putWords_append putWords_outside putWords_read)
open DiagonalResidueRAM (word)



variable {w : ℕ}

private theorem prefix_read (d : Layout) (m : Memory w) {i k : ℕ} (hi : i < k) (j : Fin 7) :
    putWords m d.output (emittedPrefix d m k) (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [emittedPrefix,putWords_append,prefix_length]
    by_cases h : i = k
    · subst k; exact putWords_read _ _ (encoded d m i) ⟨j.val,j.isLt⟩
    · rw [putWords_outside _ _ _ _ (Or.inl (by have := j.isLt; omega))]
      exact ih (by omega)

/-- The published count and every column of every populated data transfer record are
present in the addressed memory handed to the shared-row append phase. -/
theorem publish_read (d : Layout) (pub : Arg → Word w) (m : Memory w)
    (separate : (pub 0).val+13 < d.output ∨ d.output+d.count*7 ≤ (pub 0).val+13) :
    publish d pub m ((pub 0).val+13) = word w d.count ∧ ∀ i < d.count, ∀ j : Fin 7,
      publish d pub m (d.output+i*7+j.val) = (encoded d m i)[j.val]'j.isLt := by
  refine ⟨Function.update_self ..,fun i hi j => ?_⟩
  have neq : d.output+i*7+j.val ≠ (pub 0).val+13 := by rcases separate with a | a <;> have := j.isLt <;> omega
  rw [publish,Function.update_of_ne neq,prefix_read d m hi]

/-- Data semantics of the complete seven words in a physical scheduler record. The
scheduler computes the extra ordinal in its separate table and leaves the source,
owner and both slot words intact. -/
theorem range_fields {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ} {after : Memory w}
    (image : l.Image row before (readings after)) (al : l.Allocated w) {i : ℕ} (hi : i < l.count)
    (d : Layout) (m : Memory w) (r : Row)
    (recorded : ∀ j : Fin 7, before (l.records+i*7+j.val) =
      (record d (readings m) r)[j.val]'j.isLt) :
    let v := tableRange l after i
    v.kind.val = 1 ∧ v.teamA.val = r.team ∧
      v.teamB.val = readings m (d.owners+r.cell*2) ∧ v.width.val = r.width ∧
      v.source.val = r.sourceBase d.pins ∧ v.dstA.val = 0 ∧
      v.dstB.val = readings m (d.owners+r.cell*2+1) + r.slot := by
  let base := cursorAt (Fin.ofNat _ l.records : Word w) 7 i
  have cap : l.records+i*7+6 < 2^w := by
    have := al.address (l.contains_record hi (by decide : 6 < 7)); omega
  have bv : base.val = l.records+i*7 := cursorVal l.records 7 i (by omega)
  have column (j : Fin 7) : readings after (base + Fin.ofNat _ j.val).val =
      (record d (readings m) r)[j.val]'j.isLt := by
    have h := l.contains_record hi j.isLt
    have inside : l.contains .records (l.records+i*7+j.val) := by
      convert h using 1; omega
    rw [addFieldVal _ _ (by have := j.isLt; omega),bv,
      image.outside _ (al.separate .records .widths _ (by decide) inside)
        (al.separate .records .ordinals _ (by decide) inside)
        (al.separate .records .offsets _ (by decide) inside)
        (al.separate .records .used _ (by decide) inside),recorded]
  refine ⟨?_,column 1,column 2,column 3,column 4,column 5,column 6⟩
  change readings after base.val = 1
  simpa [record] using column 0

end RoutingISA.Transmission.DataWriter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteWiring
section


/-! # The signed contraction for the real team processor's instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The public values and reserved literal bits of one physical installation. -/
structure SiteData (R r reg k w a : ℕ) where
  /-- Team-local public ISA operand bank. -/
  publicWords : Fin (R+1) → Fin k → Word w
  /-- Logical block tick cap H, supplied to the RAM meter independently of the sorting bucket. -/
  block : Word w
  /-- Public elapsed-tick cap. -/
  limit : Word w
  /-- Public burst-size cap. -/
  burst : Word w
  /-- The prescribed initial registers on each team's first processor. -/
  registers : Fin (R+1) → Fin reg → Word w
  /-- One distributed advice bit in the common literal position of each processor. -/
  advice : Fin (R+1) → Fin r → Bool
  /-- Remaining free literal bits, e.g. the local site descriptions. -/
  free : Fin (R+1) → Fin r → Fin a → Bool

variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Public initial frame, including the actual entry PC and zero elapsed ticks. -/
def SiteData.start (u : Fin (R+1)) : Frame w reg :=
  initial (TeamTapeInputEmit.word w P.base.entry.val) (S.registers u)

/-- All free bits following the four compact input/record fields in one physical literal. -/
def SiteData.siteBits (n e : ℕ) (u : Fin (R+1)) (j : Fin r) :
    Fin (prefixCapacity r k reg w n+1+a) → Bool :=
  payloadBits (S.publicWords u) S.block S.limit S.burst (S.start P u)
    j e n (S.advice u j) (S.free u j)

/-- Bit budget for a physical interpreter prefix, including its actual serialized table. -/
def fitsWith (physical : UniversalMachine.Program) (reg k r w a R link n e : ℕ) : Prop :=
  entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- Physical slots for an arbitrary fixed interpreter table and the stated RAM template.
The complete prefix of that very interpreter is part of the initialized memory. -/
noncomputable def wiringWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring physical (S.siteBits P n e) Wires.ownerSlots d link n (w+1) (2^e) fit

/-- The actual site table's program prefix and its three memory fields, together with
all owner handoff and sorting slots, fit in the common processor length. -/
def Fits (r w a R link n e : ℕ) : Prop :=
  entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link +
    Wires.innerWidth r reg w e (w+1) ≤ n

/-- The contraction uses the concrete fixed processor program, the actual fixed-width owner
wiring, and all finite input and record parameters pinned in the literal itself. -/
noncomputable def wiring (d link n e : ℕ) (fit : Fits P lib r w a R link n e) :
    Wiring R r (cutWidth n+(setupWidth (w+1) n+(prefixCapacity r k reg w n+1+a))) d link
      (Wires.innerWidth r reg w e (w+1)) n (Wires.Edge r reg w e (w+1)) :=
  entryWiring (TeamSite.Processor.machine P lib) (S.siteBits P n e) Wires.ownerSlots d link n
    (w+1) (2^e) fit

/-- The interior stream presented by a real signed input consists of the two existing
register handoffs, the assigned virtual sorter streams and their fixed zero padding. -/
def ownerStream {e : ℕ} (int : Wires.Edge r reg w e (w+1) → Bool) (j : Fin r) : List Bool :=
  Wires.frameInput (Wires.edgeEquiv int).1 true j ++ Wires.frameInput (Wires.edgeEquiv int).1 false j ++
    TeamTapeInputRoute.ownerBits (Wires.edgeEquiv int).2 (Wires.primary j) (Wires.secondary j) ++
    List.replicate (Wires.innerWidth r reg w e (w+1) -
      (Wires.activeSlots j : List (Option (Wires.Edge r reg w e (w+1)))).length) false

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem wordEqWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false := by
  intro G F
  have h := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = F.row j ++
    List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) ++ _ at h
  rw [Wires.ownerSlots_read] at h
  exact h

set_option maxRecDepth 3000 in
/-- The complete physical word begins with the actual initialized RAM row and presents the
named owner frames and sorter exchange bits in the order used by the processor table. -/
theorem word_eq (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    List.ofFn (G.word pin ext int u j) = F.row j ++ ownerStream int j ++
      List.replicate (n-(entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link+
        Wires.innerWidth r reg w e (w+1))) false :=
  wordEqWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext int ibase hbase starbase

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entryReadyWith (physical : UniversalMachine.Program) (P : TeamOpcode.Program p reg k routines)
    (S : SiteData R r reg k w a) (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride physical (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true := by
  intro G F data stride base pad more room cap
  have result := entryWiring_start_full physical (S.siteBits P n e)
    Wires.ownerSlots d link n (w+1) (2^e) (by omega) hH fit u j pin ext int ibase hbase starbase room cap
  obtain ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩ := result
  have route : List.ofFn (fun i => (Wires.ownerSlots j i).elim false int) = ownerStream int j :=
    Wires.ownerSlots_read int j
  have moreEq : List.ofFn (S.siteBits P n e u j) = more := ofFn_payloadBits ..
  rw [route] at inc
  rw [route, moreEq] at peek
  exact ⟨ticks,out,clock,run,ready,inc,addr,peek,workspace⟩

set_option maxRecDepth 3000 in
/-- The real processor's empty-workspace entry reads the pinned public words and flags
from its residual literal, leaves the handoffs and sorter on the incident stack, and
initializes its buffer at the globally addressed start. All scratch remains as required
by the public-word and sorter decoders. -/
theorem entry_ready (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (hw : 0 < w)
    (hH : 2^e ≤ n) (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Wires.Edge r reg w e (w+1) → Bool)
    (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    let data := F.row j
    let stride := entryStride (TeamSite.Processor.machine P lib) (w+1) n (prefixCapacity r k reg w n+1+a) R link
    let base := j.val*stride
    let pad := List.replicate (n-(stride+Wires.innerWidth r reg w e (w+1))) false
    let more := payload (S.publicWords u) S.block S.limit S.burst
      (S.start P u) j e n (S.advice u j) (S.free u j)
    2*(base+data.length) ≤ 2^(w+1) → 2*data.length ≤ 4*(2^e) →
    ∃ ticks out,
      ticks ≤ 46*n+19 + (3*(w+1)+9*Nat.clog 2 (n+1)+7*(2^e)+4) +
        (10*(w+1)+20*(2^e)+13 + TeamTapeInputEmit.budget (w+1) data.length) ∧
      TeamTapeInput.Entry.program.Runs ticks
        (Sum.elim (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready (by omega : 2 ≤ w+1) (2^e) (base+data.length) []
        (TeamTapeInputEmit.records (w+1) base data)
        (out ∘ TeamTapeInput.Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧
      out (.inl (.cut .incident)) = ownerStream int j ∧
      out (.inr .start) = wordBits (TeamTapeInputEmit.word (w+1) base) ∧
      out (.inl (.peek .input)) = more ++ (F.exterior j).flatten ++ F.pins j ++ ownerStream int j ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate (2^e) true :=
  entryReadyWith (TeamSite.Processor.machine P lib) P S d link n e fit hw hH u j pin ext int ibase hbase starbase

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0294x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionHeaderNative
section
/-! # The physical block and native copy of the whole common header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable {G : Wiring R r t d link inner n Edge} {L : WireLayout (R+1) r link}

/-- The list of field bits viewed as one full physical block header. -/
def headerBits {H : ℕ} (bits : List Bool) (fit : bits.length = H) (j : Fin H) : Bool :=
  bits[j.val]'(fit ▸ j.isLt)

/-- The exterior bit assignment for a completely specified common header and demand
payloads. Both legs use the same payload, and every unused exterior wire is zero. -/
noncomputable def exterior (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) : Exterior R r link → Bool :=
  L.exteriorEquiv.symm ⟨fun _ => headerBits bits fit,
    fun u _ p => payload (min u p.1) (max u p.1) p.2.val,fun _ => false⟩

/-- Every unordered block actually contains the entire same list, including its branch bit. -/
theorem exterior_header (L : WireLayout (R+1) r link) (bits : List Bool) (fit : bits.length = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) (k : Block (R+1)) :
    (L.exteriorEquiv (exterior L bits fit payload)).broadcast k = headerBits bits fit := by
  simp [exterior]

/-- All physical routing, padding and header clauses hold, and they force this exterior
bit assignment uniquely. This includes an all-zero unit header and payload. -/
theorem exterior_unique (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (bits : List Bool)
    (fit : bits.length = L.header) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool) :
    ∀ ext, Checks L.three L.width fixed (headerBits bits fit) high payload (L.exteriorEquiv ext) ↔
      ext = exterior L bits fit payload := by
  have valid : Checks L.three L.width fixed (headerBits bits fit) high payload
      (L.exteriorEquiv (exterior L bits fit payload)) := by
    unfold exterior
    rw [Equiv.apply_symm_apply]
    unfold Checks
    exact ⟨fun _ _ _ _ _ => rfl,rfl,fun _ _ _ _ => rfl,
      fun _ _ p => by simp [otherHop,min_comm,max_comm],fun _ => rfl⟩
  obtain ⟨x,_,unique⟩ := L.existsUnique_exterior fixed (headerBits bits fit) high payload
  exact fun ext => ⟨fun h => (unique ext h).trans (unique _ valid).symm,fun h => h ▸ valid⟩

/-- Read and compare the common bit list from the actual processor fields after
startup. No populated routing-table assumption is needed before these instructions. -/
theorem native_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (bits : List Bool)
    (length : bits.length = L.header) (common : ∀ k, (L.exteriorEquiv ext).broadcast k = headerBits bits length)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (image : (G.transferFrame u L.header dst).At (readings pub) (readings m))
    (fit : (G.transferFrame u L.header dst).Fits w (pub 0).val) :
    let f := G.transferFrame u L.header dst
    BoundedRun pub mac readBroadcast s m f.readTicks (fun z =>
      f.Stable z.reg ∧ z.mem = f.copied (readings m) L.header ∧
      ∀ j : Fin bits.length, z.mem (dst+j.val) = bits[j.val].toNat) := by
  intro f
  have h := f.partner_spec L.three
  let partner : Fin (R+1) := ⟨f.partner,h.2⟩
  have hp : u ≠ partner := fun he => h.1 (congrArg Fin.val he.symm)
  have read (v : Fin (R+1)) (hv : u ≠ v) (i : Fin L.header) :
      readings m (f.addr v i) = (headerBits bits length i).toNat := by
    have got := G.read_message_header L u v hv pin ext ibase hbase starbase m physical hw i
    rw [common] at got
    exact got
  have agree : f.Agrees (readings m) := by
    intro v hv hd j hj
    exact (read ⟨v,hv⟩ (fun he => hd (congrArg Fin.val he.symm)) ⟨j,hj⟩).trans (read partner hp ⟨j,hj⟩).symm
  have source : f.ReferenceBits (readings m) := fun i hi => (read partner hp ⟨i,hi⟩).trans_lt (Bool.toNat_lt _)
  apply ((readBroadcast_test f pub mac s m image fit source).complete agree).mono le_rfl
  rintro z ⟨stable,stored⟩
  refine ⟨stable,stored,?_⟩
  intro j
  have bound : j.val < L.header := length ▸ j.isLt
  change z.mem (f.dst+j.val) = _
  rw [stored,f.copied_at (readings m) (show j.val < f.header from bound)]
  exact read partner hp ⟨j.val,bound⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionJointHeader
section
/-! # The copied public branch, auxiliary and tally fields on the native evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA DiagonalResidueRAM

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- Recover the actual bit words at the destination of the native common-prefix read. -/
theorem flatAt_of_values (hw : 0 < w) (m : Memory w) (dst : ℕ) (bits : List Bool)
    (values : ∀ i : Fin bits.length, readings m (dst+i.val) = bits[i.val].toNat) : FlatAt m dst bits := by
  intro i
  apply Fin.ext
  rw [word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow hw.ne' (by decide)))]
  exact values i

/-- Starting from the real processor input and a populated scalar frame, the
evaluation header is read from the physical exterior blocks. Its mode, auxiliary
and subtotal fields occupy separate fixed offsets in the native copy. -/
theorem evaluation_copy {h labels : ℕ} (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (aux : List Bool) (b extra : ℕ)
    (claims : Fin (R+1) → Fin (h+labels) → ℕ)
    (length : 1+aux.length+(R+1)*(h+labels)*b+extra = L.header)
    (payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (ibase hbase starbase dst : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := padded (evaluation aux b claims) extra
    let fits : bits.length = L.header := by simpa [bits,padded,evaluation_length] using length
    let ext := exterior L bits fits payload
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      readings mq = f.copied (readings m) L.header ∧ FlatAt mq dst bits ∧
      mq dst = word w 1 ∧ FlatAt mq (dst+1) aux ∧
      DiagonalTallyBits.WordsAt mq (dst+1+aux.length) (DiagonalTallyRAM.broadcast b claims) := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,mem,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits payload) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have fields : FlatAt mq dst (spelling aux (DiagonalTallyRAM.broadcast b claims)) := flat.left
  have mode := fields (⟨0,by simp [spelling]⟩)
  have aux' := (FlatAt.right (xs := [true]) (ys := aux++(DiagonalTallyRAM.broadcast b claims).flatten) fields).left
  exact ⟨es,q,mq,run,cost,mem,flat,by simpa [spelling] using mode,aux',fieldsAt_padded hw dst aux _ extra flat⟩

/-- Supply all tally-stage input hypotheses from scalar layout, stored increment
records and a genuine copied evaluation header. The local scatter preserves those
raw words by the disjoint half-open ranges, giving the stage's required `bitsAt`. -/
theorem tally_input {teams h labels b : ℕ} (claims : Fin teams → Fin (h+labels) → ℕ)
    (aux : List Bool) (extra dst : ℕ) (f : DiagonalTallyRAM.Frame)
    (pub : Arg → Word w) (m : Memory w) (rs : List (ℕ × ℕ)) (hw : 0 < w)
    (copy : FlatAt m dst (padded (evaluation aux b claims) extra))
    (rawBase : f.rawBits = dst+1+aux.length) (nTeams : f.teams = teams)
    (nDim : f.dim = h+labels) (width : f.width = b)
    (fit : f.addressesFit w (pub 0).val) (resident : f.resident pub m)
    (records : DiagonalTallyScatter.RecordsAt m f.records rs) (count : rs.length = f.count)
    (coords : ∀ r ∈ rs, r.1 < f.dim)
    (valuesFit : ∀ a, (m a).val + DiagonalTallyScatter.incrementAt f.localBase a rs < 2^w)
    (recordsDisjoint : DiagonalTallyRAM.separated f.records (2*f.count) f.localBase f.dim)
    (localDir : DiagonalTallyRAM.separated f.localBase f.dim ((pub 0).val+32) 12)
    (claimDir : DiagonalTallyRAM.separated f.claims (f.teams*f.dim) ((pub 0).val+32) 12)
    (rawLocal : DiagonalTallyRAM.separated f.localBase f.dim f.rawBits ((f.teams*f.dim)*f.width))
    (rawClaim : DiagonalTallyRAM.separated f.rawBits ((f.teams*f.dim)*f.width) f.claims (f.teams*f.dim))
    (claimLocal : DiagonalTallyRAM.separated f.localBase f.dim f.claims (f.teams*f.dim))
    (claimBeforeTotal : f.claims+f.dim*f.teams ≤ f.totals) :
    DiagonalTallyRAM.Input f pub m rs (DiagonalTallyRAM.broadcast b claims) := by
  apply DiagonalTallyRAM.Input.of_disjoint f pub m rs _ fit resident records count coords valuesFit
    _ _ _ recordsDisjoint localDir claimDir rawLocal rawClaim claimLocal claimBeforeTotal
  · rw [rawBase]
    exact fieldsAt_padded hw dst aux _ extra copy
  · rw [nTeams,nDim]
    exact field_count claims b
  · rw [width]
    exact field_width claims b

/-- The all-zero branch has the same physical header capacity. Its unique exterior
also zeros every transmission and padding bit, and the copied native branch is zero. -/
theorem unit_copy (L : WireLayout (R+1) r link) (G : Wiring R r t d link inner n Edge)
    (u : Fin (R+1)) (pin : Fin d → Bool) (ibase hbase starbase dst : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (hw : 0 < w) :
    let bits := unit L.header
    let fits : bits.length = L.header := List.length_replicate
    let ext := exterior L bits fits (fun _ _ _ => false)
    let f := G.transferFrame u L.header dst
    (G.processorFields u pin ext ibase hbase starbase).ContainsInput m →
    f.At (readings pub) (readings m) → f.Fits w (pub 0).val →
    ∃ es q mq, Runs pub mac readBroadcast s m es q mq ∧ traceCost es ≤ f.readTicks ∧
      FlatAt mq dst bits ∧ mq dst = word w 0 := by
  intro bits fits ext f physical resident room
  obtain ⟨es,q,mq,run,cost,_,_,vals⟩ := native_copy L G u pin ext bits fits
    (exterior_header L bits fits _) ibase hbase starbase dst pub mac s m hw physical resident room
  have flat := flatAt_of_values hw mq dst bits vals
  have h : 0 < bits.length := fits ▸ room.branch
  exact ⟨es,q,mq,run,cost,flat,by simpa [bits,unit] using flat ⟨0,h⟩⟩

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionSiteAdvice
section


/-! # Reading the distributed reference index from the physical signed processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM UniversalMachine TeamTapeHandoff RoutingISA RoutingISA.Pins

variable {p reg k routines m g R r w a : ℕ} {Q Γ : Type} [Fintype Q]
variable (physical : VPVNP.UniversalMachine.Program)
variable (P : TeamOpcode.Program p reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Absolute literal offset of the distributed advice bit on every processor, after its
program prefix, four compact startup parameters, and padded control metadata. -/
noncomputable def adviceOffset (r w n : ℕ) : ℕ :=
  (programPrefix (TeamSite.Processor.machine P lib)).length + cutWidth n + setupWidth (w+1) n +
    prefixCapacity r k reg w n

/-- Absolute advice-bit offset of an arbitrary physically installed interpreter. -/
noncomputable def adviceOffsetWith (r k reg w n : ℕ) : ℕ :=
  (programPrefix physical).length + cutWidth n + setupWidth (w+1) n + prefixCapacity r k reg w n

/-- The actual word loaded from the common literal offset encodes this processor's chosen
advice bit, including at the first owner and at sites with a second virtual block. -/
theorem literal_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiringWith physical P S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffsetWith physical r k reg w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat := by
  intro G F
  let pr := physical
  let stride := entryStride pr (w+1) n (prefixCapacity r k reg w n+1+a) R link
  let interior := Wires.innerWidth r reg w e (w+1)
  let first := programPrefix pr ++ TeamTapeInput.parameters (TeamTapeInput.digits n stride)
    (TeamTapeInput.digits n interior) ++ TeamTapeInput.Entry.setupBits (w+1) n (j.val*stride) (2^e)
  let last := payload (S.publicWords u) S.block S.limit S.burst
    (S.start P u) j e n (S.advice u j) (S.free u j)
  have split : F.literal j = first ++ last := by
    change programPrefix pr ++ List.ofFn (cutTail n stride interior
      (entryTail (w+1) n (j.val*stride) (2^e) (S.siteBits P n e u j))) = _
    rw [ofFn_cutTail,ofFn_entryTail,SiteData.siteBits,ofFn_payloadBits]
    simp only [first,last,List.append_assoc]
  have length : adviceOffsetWith physical r k reg w n = first.length + prefixCapacity r k reg w n := by
    simp [first,adviceOffsetWith,pr,cutWidth,length_setupBits,TeamTapeInput.length_parameters,Nat.add_assoc]
  have bit : last[prefixCapacity r k reg w n]? = some (S.advice u j) := payload_advice ..
  simp only [TeamTapeInputEmit.headerWord, split, length, List.getElem?_append_right (by omega :
    first.length ≤ first.length+prefixCapacity r k reg w n), Nat.add_sub_cancel_left,bit,Option.getD_some]

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem literal_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    let G := wiring P lib S d link n e fit
    let F := G.processorFields u pin ext ibase hbase starbase
    TeamTapeInputEmit.headerWord w (F.literal j) (adviceOffset P lib r w n) =
      TeamTapeInputEmit.word w (S.advice u j).toNat :=
  literal_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u j pin ext ibase hbase starbase

/-- After the real native gather, all addressed words of the copied packet have the
actual assigned literal bits; outside the packet the original memory is retained. -/
theorem gather_adviceWith (d link n e : ℕ) (fit : fitsWith physical reg k r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiringWith physical P S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffsetWith physical r k reg w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) := by
  intro G L F broadcast pins input fields frameRoom room off
  have lit : f.literal = L.literal := broadcast.2.2.2.1.symm.trans pins.literal
  have literal : A.offset < L.literal := lit ▸ room.literal
  have result := readLiteralAdvice_processorFields mac s F broadcast pins input fields frameRoom room
  apply result.mono le_rfl Iff.rfl
  rintro z ⟨image,_,copied⟩
  refine ⟨image, fun i hi => ?_⟩
  let j : Fin L.literal := ⟨A.offset,literal⟩
  have loaded := copied i hi j rfl
  have bit := literal_adviceWith physical P S d link n e fit u i pin ext ibase hbase starbase
  change z.mem (A.dst+i.val) = (TeamTapeInputEmit.headerWord w (F.literal i) A.offset).val at loaded
  rw [off] at loaded
  exact loaded.trans (congrArg Fin.val bit)

/-- The ordinary signed processor instance of the program-indexed result. -/
theorem gather_advice (d link n e : ℕ) (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib S d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin r, i.val < A.count → z.mem (A.dst+i.val) = (TeamTapeInputEmit.word w (S.advice u i).toNat).val) :=
  gather_adviceWith (TeamSite.Processor.machine P lib) P S d link n e fit u pin ext ibase hbase starbase pub mac s mem f A

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TransmissionReferencePacket
section


/-! # The advised reference index in the literal packet of §11 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins


/-- The three consecutive parts of the physical advice packet. The frame extension
has one word for each field from 31 through 111 inclusive. -/
structure ReferencePacket (w d : ℕ) where
  /-- Header, gates and input addresses of the signed residue-entry routine. -/
  entry : List (Word w)
  /-- The 81 scalar words installed after the fixed boot frame. -/
  extension : Fin 81 → Word w
  /-- The chosen matrix-index coordinate H*. -/
  reference : Fin d → Bool

variable {w d : ℕ}

/-- Number of packed bits preceding the reference index. -/
def ReferencePacket.offset (p : ReferencePacket w d) : ℕ := w * (p.entry.length+81)

/-- The entry data and extension words precede the unmodified reference-index bits. -/
def ReferencePacket.bits (p : ReferencePacket w d) : List Bool :=
  (p.entry ++ List.ofFn p.extension).flatMap wordBits ++ List.ofFn p.reference

private theorem packetPrefix_length (p : ReferencePacket w d) :
    ((p.entry ++ List.ofFn p.extension).flatMap wordBits).length = p.offset := by
  rw [TeamTapeHandoff.wordData_length, List.length_append, List.length_ofFn, ReferencePacket.offset, Nat.mul_comm]

/-- The reference field occupies exactly the last `d` bits. -/
theorem ReferencePacket.bits_length (p : ReferencePacket w d) : p.bits.length = p.offset+d := by
  rw [ReferencePacket.bits,List.length_append,packetPrefix_length,List.length_ofFn]

/-- Reading the addressed advice bit in the reference field returns its genuine index bit. -/
theorem ReferencePacket.reference_at (p : ReferencePacket w d) (i : Fin d) :
    p.bits[p.offset+i.val]? = some (p.reference i) := by
  rw [ReferencePacket.bits,List.getElem?_append_right (by rw [packetPrefix_length]; omega),
    packetPrefix_length,Nat.add_sub_cancel_left]
  simp

variable {pc reg k routines m g R r a : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a)

/-- Pin one real literal bit per processor to the corresponding packet position.
Outside the packet the designated position is canonically zero. -/
def SiteData.withPacket (pack : Fin (R+1) → ReferencePacket w d) : SiteData R r reg k w a :=
  { S with advice := fun u j => (pack u).bits[j.val]?.getD false }

/-- The native gather installs every reference bit of H* at the frame's starbase.
The reference contents are derived from the actual pinned literal assignments. -/
theorem gather_reference (pack : Fin (R+1) → ReferencePacket w d) (link n e : ℕ)
    (fit : Fits P lib r w a R link n e) (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (f : BroadcastFrame) (A : AdviceLayout) :
    let G := wiring P lib (S.withPacket pack) d link n e fit
    let L := G.pinLayout u ibase hbase starbase
    let F := G.processorFields u pin ext ibase hbase starbase
    f.At (readings pub) (readings mem) → Frame L (readings pub) (readings mem) → F.ContainsInput mem →
    A.At (readings pub) (readings mem) → f.Fits w (pub 0).val → A.Fits f w (pub 0).val →
    A.offset = adviceOffset P lib r w n → (pack u).offset+d ≤ A.count →
    starbase = A.dst + (pack u).offset →
    TestRun pub mac readLiteralAdvice s mem (literalAdviceSetup.slots+A.count*(literalAdviceBit.slots+1)+1)
      True (fun z => z.mem = A.copied f (readings mem) A.count ∧
        ∀ i : Fin d, z.mem (starbase+i.val) = (TeamTapeInputEmit.word w ((pack u).reference i).toNat).val) := by
  intro G L F broadcast pins physical fields room fits off count star
  have installed := gather_advice P lib (S.withPacket pack) d link n e fit u pin ext ibase hbase starbase
    pub mac s mem f A broadcast pins physical fields room fits off
  have procs : f.processors = r := broadcast.2.2.1.symm.trans pins.processors
  have enough : A.count ≤ r := procs ▸ fits.count
  apply installed.mono le_rfl Iff.rfl
  rintro z ⟨image, allBits⟩
  refine ⟨image, fun i => ?_⟩
  have hval := i.isLt
  have hi : (pack u).offset+i.val < A.count := by omega
  let j : Fin r := ⟨(pack u).offset+i.val, hi.trans_le enough⟩
  have atSite := allBits j hi
  rw [star,Nat.add_assoc]
  change z.mem (A.dst+j.val) = _
  rw [atSite]
  change (TeamTapeInputEmit.word w ((pack u).bits[(pack u).offset+i.val]?.getD false).toNat).val = _
  rw [(pack u).reference_at, Option.getD_some]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end
end
