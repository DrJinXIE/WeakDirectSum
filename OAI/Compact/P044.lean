module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G009
public import OAI.Grouped.G006
public import OAI.Grouped.G010
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Compact.P004
public import OAI.Grouped.G007
public import OAI.Compact.P007
public import OAI.Compact.P017
public import Mathlib.Data.List.OfFn
public import OAI.Fused.B0076x4
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases
public import OAI.Compact.P002

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0236x3
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISACheckLoop
section
/-! # Exact tests with nonuniform per-iteration costs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- A checked fragment returns precisely when its stated test succeeds. Every
returned path satisfies the postcondition, and successful tests have a path
within the specified tick allowance. -/
structure TestRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (cost : ℕ) (ok : Prop)
    (post : NatState → Prop) : Prop where
  /-- Completeness with the actual traced cost. -/
  complete : ok → BoundedRun pub macros c s m cost post
  /-- Converse on arbitrary returning runs. -/
  sound {es t mt} : Runs pub macros c s m es t mt → ok ∧ post (.ofWords t mt)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISARelayProof
section
/-! # Native comparison of the two legs at a relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- One iteration of the actual compiled relay comparison. -/
def relayBody : Code := .block [
  .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
  .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
  requireEq 17 14, requireLt 17 2, .binary .add 16 16 1]

/-- At this physical quotient, both addressed copies of the transmission are
Boolean and agree. -/
def RelayWordAgrees (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop :=
  let x := mem (routedAddress pub mem u v y q)
  x = mem (routedAddress pub mem y v u q) ∧ x < 2

private theorem legLow (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg) (hi : i.val < 30) :
    legAddress.evalNat pub mem s i = s i := legAddress.evalNat_protected _ _ _ (by decide) i hi

private theorem eval_requireEq (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat pub mem s = s := by simp [requireEq, Code.evalNat]
private theorem eval_requireLt (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).evalNat pub mem s = s := by simp [requireLt, Code.evalNat]

/-- An iteration increments the quotient and preserves every other low register
except for the two actual loaded words. -/
theorem relayBody_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    relayBody.evalNat pub mem s 16 = s 16 + s 1 ∧
    ∀ i : Reg, i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → relayBody.evalNat pub mem s i = s i := by
  constructor
  · simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, legLow, addressOp]
  · intro i hi h14 h16 h17
    have hn (j : Reg) (hj : 30 ≤ j.val) : i ≠ j := fun he => by subst i; omega
    simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, hi, legLow, h14, h16, h17, hn 32 (by decide), hn 33 (by decide),
      hn 34 (by decide), hn 35 (by decide)]

private theorem relaxLeg : legAddress.relaxReject = legAddress := rfl

private theorem safe_requireEq {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w pub mem s ↔ s x = s y := by simp [requireEq, Code.safeReadOnly]
private theorem safe_requireLt {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).safeReadOnly w pub mem s ↔ s x < s y := by simp [requireLt, Code.safeReadOnly]

private def relayReg (s : Reg → ℕ) (u v y q : ℕ) : Reg → ℕ :=
  Function.update (Function.update (Function.update (Function.update s 32 u) 33 v) 34 y) 35 q

private theorem legFit {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (s : Reg → ℕ)
    {u v y q : ℕ} (room : LegRoom w pub mem u v y q) :
    legAddress.safeReadOnly w pub mem (relayReg s u v y q) := by
  apply legAddress_safe
  simpa (config := {decide := true}) [relayReg] using room

private theorem relayBody_safeIff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (two : s 2 = 2) (inc : s 16 + s 1 < 2^w) :
    relayBody.safeReadOnly w pub mem s ↔ RelayWordAgrees pub mem (s 21) (s 22) (s 23) (s 16) := by
  simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt, safe_requireEq,
    safe_requireLt, Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, legAddress_evalNat, inc, two,
    RelayWordAgrees]
  exact ⟨fun h => h.2.2, fun h => ⟨legFit _ a,legFit _ b,h⟩⟩

private theorem relayBody_room {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (inc : s 16 + s 1 < 2^w) :
    relayBody.relaxReject.safeReadOnly w pub mem s := by
  have reqEq (t : Reg → ℕ) : (requireEq 17 14).relaxReject.safeReadOnly w pub mem t := by
    simp [requireEq, Code.relaxReject, Code.safeReadOnly]
  have reqLt (t : Reg → ℕ) : (requireLt 17 2).relaxReject.safeReadOnly w pub mem t := by
    simp [requireLt, Code.relaxReject, Code.safeReadOnly]
  simp (config := {decide := true}) [relayBody, Code.block, Code.relaxReject, relaxLeg,
    Code.evalNat_relaxReject, eval_requireEq, eval_requireLt, reqEq, reqLt,
    Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, inc]
  exact ⟨legFit _ a,legFit _ b⟩

/-- The copy-check loop leaves its source table, low registers other than the
quotient and two loaded words, and the entire physical memory intact. -/
structure RelayScanState (bank : Reg → ℕ) (mem : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  /-- The two sides have been compared through every quotient smaller than the cursor. -/
  cursor : z.reg 16 = q
  /-- The shared memory has not been modified. -/
  memory : z.mem = mem
  /-- Registers used by the enclosing pair-table enumeration are preserved. -/
  keep (i : Reg) : i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → z.reg i = bank i

/-- Exact comparison and Booleanity test of every occupied position for this
endpoint pair and relay. The cost is constant per quotient, including both
nontrivial physical address calculations and the two loads. -/
theorem compareRelayPositions_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (zero : (s 0).val = 0) (one : (s 1).val = 1)
    (two : (s 2).val = 2)
    (room : ∀ q < (s 28).val,
      LegRoom w (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q ∧
      LegRoom w (readings pub) (readings m) (s 23).val (s 22).val (s 21).val q) :
    TestRun pub macros compareRelayPositions s m ((s 28).val * (relayBody.slots + 1) + 2)
      (∀ q < (s 28).val, RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q)
      (RelayScanState (readings s) (readings m) (s 28).val) := by
  let I := RelayScanState (readings s) (readings m)
  let good q := RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q
  have keep {i : ℕ} {z : NatState} (hz : I i z) (r : Reg) (h : r.val < 30) (h' : r ≠ 14)
      (h'' : r ≠ 16) (h''' : r ≠ 17) : z.reg r = (s r).val := hz.keep r h h' h'' h'''
  have regs : ∀ i z, I i z → z.reg 16 = i ∧ z.reg 28 = (s 28).val :=
    fun i z hz => ⟨hz.cursor,keep hz 28 (by decide) (by decide) (by decide) (by decide)⟩
  have step : ∀ i < (s 28).val, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros relayBody t mt relayBody.slots (good i) (I (i+1)) := by
    intro i hi t mt h
    have mem : readings mt = readings m := h.memory
    have r16 : readings t 16 = i := h.cursor
    have r21 := keep h 21 (by decide) (by decide) (by decide) (by decide)
    have r22 := keep h 22 (by decide) (by decide) (by decide) (by decide)
    have r23 := keep h 23 (by decide) (by decide) (by decide) (by decide)
    change readings t 21 = (s 21).val at r21
    change readings t 22 = (s 22).val at r22
    change readings t 23 = (s 23).val at r23
    have r1 : readings t 1 = 1 := (keep h 1 (by decide) (by decide) (by decide) (by decide)).trans one
    have r2 : readings t 2 = 2 := (keep h 2 (by decide) (by decide) (by decide) (by decide)).trans two
    have inc : readings t 16 + readings t 1 < 2^w := by rw [r16,r1]; have := (s 28).isLt; omega
    have both := room i hi
    rw [← mem, ← r21, ← r22, ← r23, ← r16] at both
    have test : relayBody.safeReadOnly w (readings pub) (readings mt) (readings t) ↔ good i := by
      simpa only [good,mem,r16,r21,r22,r23] using relayBody_safeIff _ _ _ both.1 both.2 r2 inc
    have exec (hgood : good i) : BoundedRun pub macros relayBody t mt relayBody.slots (I (i+1)) := by
      obtain ⟨es,z,r,cap,vals⟩ := relayBody.runReadOnly pub macros mt t (test.mpr hgood)
      have ⟨cur,kept⟩ := relayBody_evalNat (readings pub) (readings mt) (readings t)
      refine ⟨_,z,mt,r,cap,⟨(congrFun vals 16).trans (cur.trans (by rw [r16,r1])),mem,?_⟩⟩
      intro k hlo h₁ h₂ h₃
      exact (congrFun vals k).trans ((kept k hlo h₁ h₂ h₃).trans (h.keep k hlo h₁ h₂ h₃))
    refine ⟨exec,?_⟩
    intro es z mz r
    have ok := test.mp (r.checked (by decide) (relayBody_room _ _ _ both.1 both.2 inc))
    exact ⟨ok,((exec ok).asTest (by decide)).sound r |>.2⟩
  let t := Function.update s (16 : Reg) (s 0)
  have copy : Runs pub macros (.copy 16 0) s m [tick w] t m := .localStep m rfl rfl
  have init : I 0 (.ofWords t m) := by
    refine ⟨by simpa [t, NatState.ofWords, readings] using zero,rfl,?_⟩
    intro i _ _ h _
    simp [t, NatState.ofWords, readings, h]
  have first : BoundedRun pub macros (.copy 16 0) s m 1 (I 0) := ⟨_,_,_,copy,le_rfl,init⟩
  have next t' mt (h : I 0 (.ofWords t' mt)) :=
    test_counted_loop 16 28 relayBody (s 28).val (fun _ => relayBody.slots) good I regs step
      0 (Nat.zero_le _) t' mt h
  apply ((first.asTest rfl).seq next).mono
  · simp [Finset.sum_const, Nat.add_comm]
    omega
  · simp [good]
  · exact fun _ h => h

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALengthCode
section
/-! # Native row and coordinate checks for cube length declarations

Frame word 63 points to six secondary words, in order: the computed and declared
row-array bases, the number of entries, the column-total base, the number of
coordinates, and the declared coordinate. The two read-only scans use registers
56 through 63. All arithmetic is unsigned word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Layout read from the six words of the secondary header. -/
structure Layout where
  /-- Base of the row entries recomputed from the selectors. -/
  actual : ℕ
  /-- Base of the claimed row entries. -/
  claimed : ℕ
  /-- Number of row entries compared by this team. -/
  entries : ℕ
  /-- Base of the directional width totals. -/
  totals : ℕ
  /-- Number of coordinate directions. -/
  coordinates : ℕ
  /-- Raw decoded coordinate claim, prior to checking its range. -/
  chosen : ℕ

/-- Read the secondary header through the addressed primary frame. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let h := frameField pub mem 63
  ⟨mem (h+0), mem (h+1), mem (h+2), mem (h+3), mem (h+4), mem (h+5)⟩

/-- All physical header and array addresses used by the two scans fit the word width. -/
structure Fits (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Address of the primary pointer. -/
  primary : pub 0 + 63 < 2^w
  /-- Address of the last secondary word. -/
  header : frameField pub mem 63 + 5 < 2^w
  /-- Exclusive end of the computed row array. -/
  actual : (layout pub mem).actual + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the declaration array. -/
  claimed : (layout pub mem).claimed + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the column array. -/
  totals : (layout pub mem).totals + (layout pub mem).coordinates ≤ 2^w

/-- Read a secondary header field. The two scratch registers carry real addresses. -/
def field (dst : Reg) (offset : Word 8) : Code := .block [
  readFrame 62 62 63 63, .constant 63 offset, .binary .add 62 62 63, .load dst 62]

/-- Registers loaded at the start of the row-equality scan. -/
def rowSetup : Code := .block [field 58 0, field 59 1, field 57 2,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Compare the two addressed entries and advance one position. -/
def rowBody : Code := .block [
  .binary .add 62 58 56, .load 62 62, .binary .add 63 59 56, .load 63 63,
  requireEq 62 63, .binary .add 56 56 60]

/-- Reject any difference in the computed and declared contiguous row entries. -/
def rows : Code := .seq rowSetup (.whileLt 56 57 rowBody)

/-- Read the base of the totals, the number of coordinates and the raw coordinate claim. -/
def minSetup : Code := .block [field 58 3, field 57 4, field 59 5,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Load the candidate's width once after the range check. -/
def pivot : Code := .block [.binary .add 62 58 59, .load 61 62]

/-- The comparison at one coordinate, using a strict test only before the claimed index. -/
def minGuard : Code := .ifLt 56 59 (requireLt 61 62) (.ifLt 62 61 .reject .nop)

/-- Test strict minimality against all earlier indices and weak minimality against
the declared coordinate and later indices. -/
def minBody : Code := .block [
  .binary .add 62 58 56, .load 62 62,
  minGuard, .binary .add 56 56 60]

/-- Native coordinate verifier. An out-of-range claim rejects before the pivot load. -/
def minimum : Code := .seq minSetup
  (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject)

/-- Full row and coordinate test. Neither scan writes to memory. -/
def check : Code := .seq rows minimum

/-- The computed and declared row entries agree at every addressed position. -/
def RowsAgree (l : Layout) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.entries, mem (l.actual+i) = mem (l.claimed+i)

/-- The claim is in range and the width at every earlier position is strictly larger. -/
def Least (l : Layout) (mem : ℕ → ℕ) : Prop :=
  l.chosen < l.coordinates ∧ ∀ j < l.coordinates,
    if j < l.chosen then mem (l.totals+l.chosen) < mem (l.totals+j)
    else mem (l.totals+l.chosen) ≤ mem (l.totals+j)

/-- The native comparison rule picks precisely the manuscript's first minimizer. -/
theorem least_iff_first {n : ℕ} (l : Layout) (mem : ℕ → ℕ)
    (size : l.coordinates = n+1) :
    Least l mem ↔ l.chosen = (Cube.firstMinimum (fun i : Fin (n+1) => mem (l.totals+i.val))).val := by
  let widths (i : Fin (n+1)) := mem (l.totals+i.val)
  constructor
  · rintro ⟨valid,checkWidth⟩
    let i : Fin (n+1) := ⟨l.chosen, size ▸ valid⟩
    have he : Cube.firstMinimum widths = i := (Cube.firstMinimum_eq_iff_scan widths i).mpr
      ⟨fun j hj => by simpa [widths,i,show j.val < l.chosen from hj] using checkWidth j (by rw [size]; exact j.isLt),
       fun j hj => by simpa [widths,i,show ¬ j.val < l.chosen from hj.not_gt] using checkWidth j (by rw [size]; exact j.isLt)⟩
    exact (congrArg Fin.val he).symm
  · intro he
    let i := Cube.firstMinimum widths
    have hi : l.chosen = i.val := he
    refine ⟨by rw [size,hi]; exact i.isLt, ?_⟩
    intro j hj
    let k : Fin (n+1) := ⟨j,size ▸ hj⟩
    obtain ⟨le,first⟩ := (Cube.firstMinimum_eq_iff widths i).mp rfl
    rw [hi]
    split
    · exact lt_of_not_ge fun bad => (show k < i from ‹j < i.val›).not_ge (first k bad)
    · exact le k

/-- Caller-visible data preserved by both scans. -/
def Kept (regs : Reg → ℕ) (mem : ℕ → ℕ) (z : NatState) : Prop :=
  z.mem = mem ∧ ∀ i : Reg, i.val < 56 → z.reg i = regs i

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScan
section
/-! # Native sparse iteration on one owned symbol row

Each counter position first prepares its physical address and computes a one-bit
flag. Only a set flag enters the supplied packet or singleton fragment. The
trace allowance charges the fragment only for the selected counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural image of one unsigned cursor increment. -/
def increment (r : Reg) (z : NatState) : NatState :=
  ⟨Function.update z.reg r (z.reg r + 1), z.mem⟩

/-- The callback must preserve the cursor and its unit increment register
and establish the next invariant after the scanner advances. -/
def nextAt (I : ℕ → NatState → Prop) (r : Reg) (i : ℕ) (z : NatState) : Prop :=
  z.reg 1 = 1 ∧ z.reg r = i ∧ I (i+1) (increment r z)

/-- The scalar offset loop used inside one accepted singleton pair. -/
def bitLoop (body : Code) : Code :=
  .seq (.copy 20 0) (.whileLt 20 21 (.seq body (.binary .add 20 20 1)))

/-- Fixed-control scan of the candidate interval in registers 18 and 19.
The address calculation returns its `0`/`1` flag in register 40. -/
def rowLoop (candidate body : Code) : Code :=
  .whileLt 18 19 (.seq candidate (.seq (.ifEq 40 1 body .nop) (.binary .add 18 18 1)))

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem incrementTest {r : Reg} {i : ℕ} {I : ℕ → NatState → Prop}
    {s : Bank w} {m : Memory w} (h : nextAt I r i (.ofWords s m)) (fit : i+1 < 2^w) :
    TestRun pub macros (.binary .add r r 1) s m 1 True (I (i+1)) := by
  obtain ⟨unit, cursor, hn⟩ := h
  have safe : (Code.binary .add r r 1).fixedSafe w (readings pub) (.ofWords s m) := by
    change (NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1 < _
    rwa [unit,cursor]
  apply ((Code.runFixed _ pub macros s m safe).mono le_rfl ?_).asTest rfl
  intro z hz
  rw [hz]
  change I (i+1) ⟨Function.update _ r ((NatState.ofWords s m).reg r + (NatState.ofWords s m).reg 1),_⟩
  rw [unit]
  exact hn

private theorem branchTest {s : Bank w} {m : Memory w} {a b : Code} {v : ℕ} {ok : Prop}
    {P : NatState → Prop}
    (chosen : TestRun pub macros (if s 40 = s 1 then a else b) s m v ok P) :
    TestRun pub macros (.ifEq 40 1 a b) s m (1+v) ok P := by
  constructor
  · intro good
    obtain ⟨es,t,mt,run,cap,post⟩ := chosen.complete good
    exact ⟨_,t,mt,Runs.ifEq run,show 1+traceCost es ≤ _ from Nat.add_le_add_left cap _,post⟩
  · intro es t mt run
    obtain ⟨_,_,ht⟩ := CellDispatch.eq_split run
    exact chosen.sound ht

/-- Iterate over scalar bits only when a caller actually enters this fragment.
The callback receives each offset once and its test must pass at every offset. -/
theorem bitLoop_run (body : Code) (bits : ℕ) (cost : ℕ → ℕ) (good : ℕ → Prop)
    (I : ℕ → NatState → Prop) (fit : bits < 2^w)
    (regs : ∀ j z, I j z → z.reg 20 = j ∧ z.reg 21 = bits)
    (visit : ∀ j < bits, ∀ s m, I j (.ofWords s m) →
      TestRun pub macros body s m (cost j) (good j) (nextAt I 20 j))
    (s : Bank w) (m : Memory w) (hz : readings s 0 = 0)
    (start : I 0 ⟨Function.update (readings s) 20 0, readings m⟩) :
    TestRun pub macros (bitLoop body) s m (2 + ∑ j ∈ range bits, (cost j + 2))
      (∀ j < bits, good j) (I bits) := by
  have init := ((Code.copy 20 0).runFixed pub macros s m trivial).asTest rfl
  let visitCost j := cost j + 1
  have step j (hj : j < bits) s m (hi : I j (.ofWords s m)) :=
    ((visit j hj s m hi).seq (fun _ _ hh => incrementTest hh (Nat.lt_of_le_of_lt hj fit))).mono
      le_rfl (show good j ∧ True ↔ good j by simp) (fun _ hh => hh)
  have scan := init.seq (fun t mt ht => test_counted_loop 20 21 (.seq body (.binary .add 20 20 1))
    bits visitCost good I regs step 0 (Nat.zero_le _) t mt (by
      rw [ht]
      change I 0 ⟨Function.update (readings s) 20 (readings s 0), readings m⟩
      rwa [hz]))
  apply scan.mono ?_ ?_ (fun _ h => h)
  · simp only [Code.slots, visitCost, Nat.add_assoc, Nat.reduceAdd, Nat.Ico_zero_eq_range]
    omega
  · simp

/-- Checked execution of the native row iterator. Its exact loop allowance
includes address/filter work per candidate and callback work only at the
owned packet or singleton addresses which pass the physical digit test. -/
theorem rowLoop_run (candidate body : Code) (N prep : ℕ) (cost : ℕ → ℕ) (emit : ℕ → Bool)
    (good : ℕ → Prop) (I P : ℕ → NatState → Prop) (fit : N < 2^w)
    (regs : ∀ i z, I i z → z.reg 18 = i ∧ z.reg 19 = N)
    (prepare : ∀ i < N, ∀ s m, I i (.ofWords s m) →
      TestRun pub macros candidate s m prep True (P i))
    (flag : ∀ i z, P i z → z.reg 1 = 1 ∧ z.reg 40 = (emit i).toNat)
    (visit : ∀ i < N, emit i = true → ∀ s m, P i (.ofWords s m) →
      TestRun pub macros body s m (cost i) (good i) (nextAt I 18 i))
    (skip : ∀ i < N, emit i = false → ∀ z, P i z → nextAt I 18 i z)
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ i ∈ range N, (prep+3 + if emit i then cost i else 1))+1)
      (∀ i < N, emit i = true → good i) (I N) := by
  let v i := if emit i then cost i else 1
  have step i (hi : i < N) s m (hh : I i (.ofWords s m)) := by
    let g := emit i = true → good i
    have choose s m (p : P i (.ofWords s m)) :
        TestRun pub macros (.ifEq 40 1 body .nop) s m (1+v i) g (nextAt I 18 i) := by
      apply branchTest
      obtain ⟨h1,h40⟩ := flag i _ p
      cases he : emit i with
      | true =>
        have eqn : s 40 = s 1 := Fin.ext (h40.trans (he ▸ h1.symm))
        simpa [eqn, v, he, g] using visit i hi he s m p
      | false =>
        have ne : s 40 ≠ s 1 := by
          intro e
          have e' : (NatState.ofWords s m).reg 40 = (NatState.ofWords s m).reg 1 := congrArg Fin.val e
          simp [h1,h40,he] at e'
        have hn : TestRun pub macros .nop s m 1 True (nextAt I 18 i) := ((Code.nop.runFixed pub macros s m trivial).mono le_rfl
          (fun z eqn => by rw [eqn]; exact skip i hi he _ p)).asTest rfl
        simpa [ne,v,he,g] using hn
    have run := (prepare i hi s m hh).seq (fun t mt h =>
      (choose t mt h).seq (fun _ _ hnext => incrementTest hnext (Nat.lt_of_le_of_lt hi fit)))
    exact run.mono (Nat.le_refl _) (show True ∧ g ∧ True ↔ g by simp) (fun _ h => h)
  have run := test_counted_loop 18 19 _ N _ (fun i => emit i = true → good i) I
    regs step 0 (Nat.zero_le _) s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [Nat.Ico_zero_eq_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    dsimp only [v]
    omega
  · simp

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterPaddingLoop
section
/-! # Native ordered-pair scan of both cable padding intervals

The endpoint code may have a different cost on every row and side. The bound sums
those costs, so a long interval contributes only at a site that actually visits it.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM Finset

/-- Check the source end, then the destination end, and advance the directory cursor. -/
def pairStep (endpoint : Bool → Code) : Code :=
  .seq (endpoint false) (.seq (endpoint true) (.binary .add 13 13 1))

/-- A runtime loop over the ordered-pair directory in register 5. -/
def forPairs (endpoint : Bool → Code) : Code :=
  .seq (.copy 13 0) (.whileLt 13 5 (pairStep endpoint))

/-- One copy, a final loop test, and per row one guard, one increment, and both endpoints. -/
def pairBudget (count : ℕ) (cost : ℕ → Bool → ℕ) : ℕ :=
  2 + ∑ i ∈ range count, (cost i false + cost i true + 2)

/-- The native ordered-pair loop returns precisely when both ends pass at every
row. In particular, the output of the first endpoint is the input to the second,
and the arithmetic increment is checked at the physical word width. -/
theorem test_forPairs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (endpoint : Bool → Code) (count : ℕ) (cost : ℕ → Bool → ℕ) (good : ℕ → Bool → Prop)
    (stable : NatState → Prop)
    (regs : ∀ z, stable z → z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 5 = count)
    (write : ∀ z v, stable z → stable ⟨Function.update z.reg 13 v,z.mem⟩)
    (check : ∀ i < count, ∀ side s m, stable (.ofWords s m) → (s 13).val = i →
      TestRun pub mac (endpoint side) s m (cost i side) (good i side)
        (fun z => stable z ∧ z.reg 13 = i))
    (s : Bank w) (m : Memory w) (hs : stable (.ofWords s m)) :
    TestRun pub mac (forPairs endpoint) s m (pairBudget count cost)
      (∀ i < count, ∀ side, good i side) (fun z => stable z ∧ z.reg 13 = count) := by
  let Inv (i : ℕ) (z : NatState) := stable z ∧ z.reg 13 = i
  let budget (i : ℕ) := cost i false + (cost i true + 1)
  have bound : count < 2^w := (regs _ hs).2.2 ▸ (s 5).isLt
  have increment (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (.binary .add 13 13 1) t mt 1 True (Inv (i+1)) := by
    let z := NatState.ofWords t mt
    have one : z.reg 1 = 1 := (regs z h.1).2.1
    have cursor : z.reg 13 = i := h.2
    have safe : (Code.binary .add 13 13 1).fixedSafe w (readings pub) z := by
      change z.reg 13 + z.reg 1 < 2^w
      omega
    apply (((Code.binary .add 13 13 1).runFixed pub mac t mt safe).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    change Inv (i+1) ⟨Function.update z.reg 13 (z.reg 13 + z.reg 1), z.mem⟩
    rw [cursor,one]
    exact ⟨write z (i+1) h.1,by simp⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (h : Inv i (.ofWords t mt)) :
      TestRun pub mac (pairStep endpoint) t mt (budget i) (∀ side, good i side) (Inv (i+1)) := by
    have a := (check i hi false t mt h.1 h.2).seq (fun u mu hu =>
      (check i hi true u mu hu.1 hu.2).seq (fun v mv hv => increment i hi v mv hv))
    apply a.mono le_rfl _ fun _ => id
    exact ⟨fun ⟨hf,ht,_⟩ side => by cases side <;> assumption,fun hg => ⟨hg false,hg true,trivial⟩⟩
  have initial : TestRun pub mac (.copy 13 0) s m 1 True (Inv 0) := by
    apply (((Code.copy 13 0).runFixed pub mac s m trivial).asTest rfl).mono le_rfl Iff.rfl
    rintro _ rfl
    let z := NatState.ofWords s m
    change Inv 0 ⟨Function.update z.reg 13 (z.reg 0),z.mem⟩
    rw [(regs z hs).1]
    exact ⟨write z 0 hs,by simp⟩
  have walk := initial.seq (fun t mt ht =>
    test_counted_loop 13 5 (pairStep endpoint) count budget (fun i => ∀ side, good i side)
      Inv (fun _ z h => ⟨h.2,(regs z h.1).2.2⟩) step 0 (Nat.zero_le _) t mt ht)
  apply walk.mono _ _ fun _ => id
  · simp only [Nat.Ico_zero_eq_range,budget,pairBudget,Nat.add_assoc,Nat.reduceAdd]
    omega
  · exact ⟨fun h i hi => h.2 i (Nat.zero_le _) hi,fun h => ⟨trivial,fun i _ hi => h i hi⟩⟩

/-- Summing endpoint allowances charges the per-bit cost only to the number of
owned slots and the metadata cost only to the number of ordered pairs. -/
theorem pairBudget_le (count overhead perBit : ℕ) (cost owned : ℕ → Bool → ℕ)
    (cap : ∀ i < count, ∀ side, cost i side ≤ overhead + perBit * owned i side) :
    pairBudget count cost ≤ 2 + count * (2*overhead+2) +
      perBit * ∑ i ∈ range count, (owned i false + owned i true) := by
  unfold pairBudget
  calc
    _ ≤ 2 + ∑ i ∈ range count, ((2*overhead+2) + perBit * (owned i false + owned i true)) := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro i hi
      have a := cap i (mem_range.mp hi) false
      have b := cap i (mem_range.mp hi) true
      rw [Nat.mul_add]
      omega
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.mul_sum,Nat.add_assoc,Nat.mul_add]

/-- A loop of deterministic endpoint checks has a unique event trace and return state. -/
theorem forPairs_deterministic (endpoint : Bool → Code)
    (hd : ∀ side, (endpoint side).deterministic = true) : (forPairs endpoint).deterministic = true := by
  simp [forPairs,pairStep,Code.deterministic,hd]

/-- Every event of a successful unsigned padding scan has sign plus and empty choices. -/
theorem forPairs_unsigned (endpoint : Bool → Code)
    (hu : ∀ side, (endpoint side).unsigned = true) : (forPairs endpoint).unsigned = true := by
  simp [forPairs,pairStep,Code.unsigned,hu]

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedFiniteScan
section
/-! # Checking precisely the selected finite row indices

This form of the native row iterator takes predicates and address readouts
on the actual finite candidate set. Only the callback supplied for a selected
index may write memory; classification preserves the low loop registers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Finset

/-- Natural row invariants that survive candidate calculation in high scratch registers. -/
def stableLow (I : ℕ → NatState → Prop) : Prop :=
  ∀ k z y, I k z → (∀ j : Reg, j.val < 24 → y.reg j = z.reg j) → y.mem = z.mem → I k y

/-- The fixed local scan runs each selected callback and returns exactly when
all of its tests pass. The callback receives the concrete readout at its
finite index, with the loop state retained. -/
theorem finiteRow_run {w N : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (candidate body : Code) (prep : ℕ) (cost : Fin N → ℕ) (selected good : Fin N → Prop)
    [DecidablePred selected] (read : Fin N → NatState → Prop) (I : ℕ → NatState → Prop)
    (fit : N < 2^w) (stable : stableLow I)
    (regs : ∀ k z, I k z → z.reg 1 = 1 ∧ z.reg 18 = k ∧ z.reg 19 = N)
    (prepare : ∀ (t : Fin N) s m, I t.val (.ofWords s m) →
      BoundedRun pub macros candidate s m prep (fun z =>
        read t z ∧ z.reg 40 = (if selected t then 1 else 0) ∧
        (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m))
    (det : candidate.deterministic = true)
    (visit : ∀ t, selected t → ∀ s m, I t.val (.ofWords s m) → read t (.ofWords s m) →
      TestRun pub macros body s m (cost t) (good t) (nextAt I 18 t.val))
    (skip : ∀ t, ¬ selected t → ∀ z, I t.val z → I (t.val+1) (increment 18 z))
    (s : Bank w) (m : Memory w) (start : I 0 (.ofWords s m)) :
    TestRun pub macros (rowLoop candidate body) s m
      ((∑ t : Fin N, (prep+3 + if selected t then cost t else 1))+1)
      (∀ t, selected t → good t) (I N) := by
  let pick (k : ℕ) := if h : k < N then decide (selected ⟨k,h⟩) else false
  let v (k : ℕ) := if h : k < N then cost ⟨k,h⟩ else 0
  let pass (k : ℕ) := ∀ h : k < N, good ⟨k,h⟩
  let P (k : ℕ) (z : NatState) := I k z ∧ z.reg 40 = (pick k).toNat ∧ ∀ h : k < N, read ⟨k,h⟩ z
  have front k (hk : k < N) u mu (hi : I k (.ofWords u mu)) :
      TestRun pub macros candidate u mu prep True (P k) := by
    apply ((prepare ⟨k,hk⟩ u mu hi).mono le_rfl ?_).asTest det
    rintro z ⟨hr,hflag,hl,hm⟩
    refine ⟨stable k _ z hi hl hm, ?_, fun _ => hr⟩
    by_cases h : selected ⟨k,hk⟩ <;> simpa [pick, hk,h] using hflag
  have callback k (hk : k < N) (he : pick k = true) u mu (hp : P k (.ofWords u mu)) :
      TestRun pub macros body u mu (v k) (pass k) (nextAt I 18 k) := by
    have sel : selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    simpa [v,hk,pass] using visit ⟨k,hk⟩ sel u mu hp.1 (hp.2.2 hk)
  have bypass k (hk : k < N) (he : pick k = false) z (hp : P k z) : nextAt I 18 k z := by
    have ns : ¬selected ⟨k,hk⟩ := by simpa [pick,hk] using he
    obtain ⟨unit,cursor,_⟩ := regs k z hp.1
    exact ⟨unit,cursor,skip ⟨k,hk⟩ ns z hp.1⟩
  have run := rowLoop_run candidate body N prep v pick pass I P fit (fun k z h => (regs k z h).2)
    front (fun k z h => ⟨(regs k z h.1).1,h.2.1⟩) callback bypass s m start
  apply run.mono ?_ ?_ (fun _ h => h)
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro t _
    simp [pick,v,t.isLt]
  · constructor
    · intro h t hs
      exact h t.val t.isLt (by simp [pick,t.isLt,hs]) t.isLt
    · intro h k hk hp _
      exact h ⟨k,hk⟩ (by simpa [pick,hk] using hp)

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISABroadcastRead
section
/-!
# Reading a named physical input bit

The endpoint and flat index are actual register values. The address kernel
computes a processor and in-processor offset and the final load fetches the
word at that address. The input and all other low registers are unchanged
by this fragment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0241
section


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPrepare
section
/-! # Preparing and classifying a physical row candidate

These fixed native fragments return stable packet or endpoint addresses together
with the mathematical validity bit for the local counter. The row loop can
branch directly on register 40 and hand the prepared addresses to its callback.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical.Owned

/-- Decode the row counter, compute its global packet address, and test its
other-coordinate symbol digits. -/
def packetCandidate (n : ℕ) : Code := .seq preparePacket (packetFilter n)

/-- Prepare both endpoint addresses and test whether the pair is a singleton. -/
def singleCandidate (n : ℕ) : Code := .seq prepareSingle (singleFilter n)

/-- Exact opcode count for a complete packet candidate. -/
theorem packetCandidate_slots (n : ℕ) : (packetCandidate n).slots = 6*n+19 := by
  change 18+(packetFilter n).slots = _
  rw [packetFilter_slots]
  omega

/-- Exact opcode count for a complete singleton candidate. -/
theorem singleCandidate_slots (n : ℕ) : (singleCandidate n).slots = 6*n+17 := by
  change 14+(singleFilter n).slots = _
  rw [singleFilter_slots]
  omega

/-- Packet preparation and classification have a unique native execution. -/
theorem packetCandidate_deterministic (n : ℕ) : (packetCandidate n).deterministic = true := by
  change (true && (packetFilter n).deterministic) = true
  simp [packetFilter_deterministic]

/-- Singleton preparation and classification have a unique native execution. -/
theorem singleCandidate_deterministic (n : ℕ) : (singleCandidate n).deterministic = true := by
  change (true && (singleFilter n).deterministic) = true
  simp [singleFilter_deterministic]

/-- Both halves of the packet fragment reserve the low registers for the row loop. -/
theorem packetCandidate_protects (n : ℕ) : (packetCandidate n).protects 24 = true := by
  change (true && (packetFilter n).protects 24) = true
  simp [packetFilter_protects n (by decide : 24 ≤ 29)]

/-- Both halves of the singleton fragment reserve the low registers for the row loop. -/
theorem singleCandidate_protects (n : ℕ) : (singleCandidate n).protects 24 = true := by
  change (true && (singleFilter n).protects 24) = true
  simp [singleFilter_protects n (by decide : 24 ≤ 29)]

/-- The native packet fragment returns the actual validity bit, packet-bank
address, orientation, and stable numeric index. On a passing candidate,
`trialPacketIndex_eq` identifies this index with that of the physical packet. -/
theorem packetCandidate_run {n d blocks w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (pair : Symbols d)
    (t : Fin (packetTrials n d blocks)) {stride base : ℕ}
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r2 : readings r 2 = 2)
    (r10 : readings r 10 = d) (r11 : readings r 11 = d*d)
    (r12 : readings r 12 = (d*d)^i.val) (r13 : readings r 13 = blocks)
    (r14 : readings r 14 = pair.val.1.val) (r15 : readings r 15 = pair.val.2.val)
    (r16 : readings r 16 = stride) (r17 : readings r 17 = base) (r18 : readings r 18 = t.val)
    (hs : 0 < stride)
    (bound : base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride < 2^w) :
    BoundedRun pub macros (packetCandidate n) r m (6*n+19) (fun z =>
      let k := trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val
      z.reg 24 = base + k*stride ∧ z.reg 25 = t.val/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 40 = (if packetTrialValid t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt pair.val.1.isLt
  have hb : 0 < blocks := by
    by_contra! h
    have hz : blocks = 0 := by omega
    have ht := t.isLt
    simp [packetTrials,hz] at ht
  have prep := preparePacket_run pub macros r m r2 r10 r11 r12 r13 r14 r15 r16 r17 r18
    (pow_pos (Nat.mul_pos hd hd) _) hb hs bound
  unfold packetCandidate
  rw [show 6*n+19 = 18+(6*n+1) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h26,h29,keep,hm⟩
  have run := packetFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 11 (by decide)).trans r11) h29 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans h24, (stable 25 (by decide)).trans h25,
    (stable 26 (by decide)).trans h26, ?_,fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [strictDigits_iff_trial t] using h40

/-- The singleton fragment returns the true whole endpoint label codes and
the exact validity bit for the ordered row. It preserves the low loop registers
and all shared memory, on accepted and rejected candidates alike. -/
theorem singleCandidate_run {n d w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d))
    (r0 : readings r 0 = 0) (r1 : readings r 1 = 1) (r10 : readings r 10 = d)
    (r11 : readings r 11 = d^n) (r12 : readings r 12 = d^i.val)
    (r14 : readings r 14 = a.val) (r15 : readings r 15 = b.val) (r18 : readings r 18 = t.val)
    (srcFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.1).val < 2^w)
    (dstFit : (finFunctionFinEquiv (singleOrderedPairs i a b t).val.2).val < 2^w) :
    BoundedRun pub macros (singleCandidate n) r m (6*n+17) (fun z =>
      let p := (singleOrderedPairs i a b t).val
      z.reg 24 = (finFunctionFinEquiv p.1).val ∧ z.reg 25 = (finFunctionFinEquiv p.2).val ∧
      z.reg 40 = (if singleTrialValid i a b t then 1 else 0) ∧
      (∀ j : Reg, j.val < 24 → z.reg j = readings r j) ∧ z.mem = readings m) := by
  have hd : 0 < d := Nat.zero_lt_of_lt a.isLt
  obtain ⟨src,dst⟩ := singleEndpointCodes i a b t
  have prep := prepareSingle_run pub macros r m r10 r11 r12 r14 r15 r18 (pow_pos hd _) (pow_pos hd _)
    (src ▸ srcFit) (dst ▸ dstFit)
  unfold singleCandidate
  rw [show 6*n+17 = 14+(6*n+3) by omega]
  apply prep.seq
  rintro u mu ⟨h24,h25,h29,h30,keep,hm⟩
  have run := singleFilter_run pub macros u mu n ((keep 0 (by decide)).trans r0)
    ((keep 1 (by decide)).trans r1) ((keep 10 (by decide)).trans r10)
    ((keep 14 (by decide)).trans r14) ((keep 15 (by decide)).trans r15) h29 h30 hd
  apply run.mono le_rfl
  rintro z ⟨h40,stable,mem⟩
  refine ⟨(stable 24 (by decide)).trans (h24.trans src.symm),
    (stable 25 (by decide)).trans (h25.trans dst.symm), ?_,
    fun j hj => (stable j (by omega)).trans (keep j hj),mem.trans hm⟩
  simpa only [commonDigits_iff_trial i a b t] using h40

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccumSingleton
section
/-! # Counting singleton cut bits from the two packed endpoint labels

Repeated quotient and remainder by the alphabet size give the endpoint
symbols in coordinate order. A singleton contributes one bit in precisely
those directions in which the two symbols differ.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM Physical

/-- Crossing bit determined by the two radix digits at a candidate cut. -/
def unequalDigit (d x y i : ℕ) : ℕ :=
  if x / d^i % d = y / d^i % d then 0 else 1

/-- The native digit comparison gives the physical crossing bit for the actual endpoint labels. -/
theorem unequalDigit_crossCount {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    unequalDigit d (finFunctionFinEquiv z.1.val.1).val (finFunctionFinEquiv z.1.val.2).val j =
      crossCount b s select (.inr z) j := by
  have digit (u : Label (n+1) d) : (finFunctionFinEquiv u).val / d^j.val % d = (u j).val :=
    congrArg (fun v : Label (n+1) d => (v j).val) (finFunctionFinEquiv.symm_apply_apply u)
  rw [unequalDigit,digit z.1.val.1,digit z.1.val.2]
  by_cases eq : z.1.val.1 j = z.1.val.2 j <;> simp [crossCount,eq,Fin.val_inj]

/-- Image after the singleton has updated the first `i` candidate cuts. -/
def singleImage (original : ℕ → ℕ) (base d x y i a : ℕ) : ℕ :=
  original a + if base ≤ a ∧ a < base+i then unequalDigit d x y (a-base) else 0

private theorem singleImage_succ (old : ℕ → ℕ) (base d x y i : ℕ) :
    Function.update (singleImage old base d x y i) (base+i)
      (singleImage old base d x y i (base+i) + unequalDigit d x y i) =
    singleImage old base d x y (i+1) := by
  funext a
  by_cases eq : a = base+i
  · subst a
    simp [singleImage]
  · rw [Function.update_of_ne eq]
    have same : (base ≤ a ∧ a < base+i) ↔ (base ≤ a ∧ a < base+(i+1)) := by omega
    simp only [singleImage,same]

/-- The final memory word for cut `j` contains exactly the physical singleton contribution. -/
theorem singleImage_crossCount {n d blocks h K : ℕ} (old : ℕ → ℕ) (base b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (z : SingleSlot n d blocks (h*b)) (j : Fin (n+1)) :
    singleImage old base d (finFunctionFinEquiv z.1.val.1) (finFunctionFinEquiv z.1.val.2)
        (n+1) (base+j) = old (base+j) + crossCount b s select (.inr z) j := by
  rw [singleImage, ite_eq_left (by have := j.isLt; omega), Nat.add_sub_cancel_left,
    unequalDigit_crossCount b s select z j]

/-- Registers 45–47 hold the row base, dimension and radix. Registers 51,52 are
successive quotients of the input labels. -/
def singleStep : RoutingISA.Code := .block [
  .binary .mod 53 51 47, .binary .mod 54 52 47,
  .ifEq 53 54 (.constant 54 0) (.copy 54 55),
  .binary .add 53 45 50, .load 56 53, .binary .add 56 56 54, .store 53 56,
  .binary .div 51 51 47, .binary .div 52 52 47, .binary .add 50 50 55]

/-- Tally all singleton cuts, taking the ordered packed labels from registers 24 and 25. -/
def singleLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25])
  (.whileLt 50 46 singleStep)

private def singleReady (base dim d : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = d

private theorem singleReady_keep {base dim d : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : singleReady base dim d z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    singleReady base dim d (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans hz.1,
    (c.fixedEval_protected env z hc 46 (by decide)).trans hz.2.1,
    (c.fixedEval_protected env z hc 47 (by decide)).trans hz.2.2⟩

/-- Each scanned coordinate takes boundedly many physical instructions. The final
image adds one bit exactly on the differing coordinates and preserves every other word. -/
theorem singleLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim d x y : ℕ)
    (rb : (r 45).val = base) (rdim : (r 46).val = dim) (rd : (r 47).val = d)
    (rx : (r 24).val = x) (ry : (r 25).val = y)
    (hd : 0 < d) (room : base+dim ≤ 2^w)
    (fit : ∀ j < dim, readings m (base+j) + unequalDigit d x y j < 2^w) :
    BoundedRun pub macros singleLoop r m (13*dim+5) (fun z =>
      z.mem = singleImage (readings m) base d x y dim) := by
  let image := singleImage (readings m) base d x y
  let P i z := singleReady base dim d z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧
    z.reg 51 = x / d^i ∧ z.reg 52 = y / d^i ∧ z.mem = image i
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 47).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 46 = dim := ⟨hz.2.1,hz.1.2.1⟩
  have step (i : ℕ) (hi : i < dim) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros singleStep t mt 12 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : singleReady base dim d z := hp.1
    obtain ⟨b,_,rad⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have xq : z.reg 51 = x / d^i := hp.2.2.2.1
    have yq : z.reg 52 = y / d^i := hp.2.2.2.2.1
    have mem : z.mem = image i := hp.2.2.2.2.2
    have old : z.mem (base+i) = readings m (base+i) := by simp [mem,image,singleImage]
    have room' : base+i < 2^w := by omega
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rdim ▸ (r 46).isLt)
    have safe : singleStep.fixedSafe w (readings pub) z := by
      have cap := fit i hi
      by_cases eq : x / d^i % d = y / d^i % d <;>
        simp [unequalDigit,eq] at cap <;>
        simp (config := {decide := true}) [singleStep,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
          RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,addressOpFits,
          addressOp,b,rad,idx,one,xq,yq,eq,old,cap,room',inc,hd]
    apply (singleStep.runFixed pub macros t mt safe).mono (by decide)
    rintro u rfl
    change P (i+1) (singleStep.fixedEval (readings pub) z)
    refine ⟨singleReady_keep hp.1 (by decide) _,?_⟩
    have endmem := singleImage_succ (readings m) base d x y i
    change Function.update (image i) (base+i) (image i (base+i) + unequalDigit d x y i) = image (i+1) at endmem
    rw [← mem] at endmem
    by_cases eq : x / d^i % d = y / d^i % d <;>
      simp (config := {decide := true}) [singleStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,rad,b,one,idx,xq,yq,eq,Nat.div_div_eq_div_mul,pow_succ] <;>
      simpa [unequalDigit,eq] using endmem
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1,.copy 51 24,.copy 52 25]
  have ready : singleReady base dim d (.ofWords r m) := ⟨rb,rdim,rd⟩
  have run := (init.runFixed pub macros r m (by
    simp [init,RoutingISA.Code.block,RoutingISA.Code.fixedSafe,RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 46 singleStep) (t := (dim-0)*(12+1)+1) (Q := P dim)
    (fun t mt eq => run_counted_loop pub macros 50 46 singleStep dim 12 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨singleReady_keep ready (by decide) _,?_⟩
      simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,NatState.ofWords,readings,rx,ry]
      funext a
      simp [image,singleImage]))
  exact run.mono (by change 4+(dim-0)*(12+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableHostScatter
section
/-! # The per-bit host scatter of a packed crossing cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Cached descriptor of one cable at one owned endpoint and its bank layout. -/
structure BitFields where
  /-- Width of this cable. -/
  width : ℕ
  /-- Directed bin index. -/
  key : ℕ
  /-- First physical ordinal of this cable in its bin. -/
  start : ℕ
  /-- Zero for a singleton bin, nonzero for a packet bin. -/
  kind : ℕ
  /-- First packet number of this oriented bin. -/
  first : ℕ
  /-- Cube vertex at this endpoint. -/
  vertex : ℕ
  /-- Zero or one for the selected port at this vertex. -/
  side : ℕ
  /-- First destination bit of this cable's incident port. -/
  dest : ℕ
  /-- Base of the singleton banks. -/
  singletonBase : ℕ
  /-- Base of the packet banks. -/
  packetBase : ℕ
  /-- Number of blocks in each bin. -/
  blocks : ℕ
  /-- Number of bits in one block. -/
  bc : ℕ
  /-- Width of one packet bank. -/
  bankWidth : ℕ
  /-- Size of the selector prefix of one packet bank. -/
  selectorWidth : ℕ

/-- Decode the actual cached words of the native row-stage ABI. -/
def BitFields.read (r : Reg → ℕ) : BitFields :=
  ⟨r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 12,r 24,r 25,r 26,r 27,r 28⟩

/-- The two physical banks use the ordinal within the entire directed bin. -/
def BitFields.source (f : BitFields) (j : ℕ) : ℕ :=
  let ord := f.start+j
  if f.kind = 0 then f.singletonBase + f.key*(f.blocks*f.bc) + ord
  else f.packetBase + (f.first + ord/f.bc)*f.bankWidth + f.selectorWidth +
    (2*f.vertex+f.side)*f.bc + ord%f.bc

/-- The cached row fields and the three arithmetic constants have been loaded. -/
def BitFields.Ready (f : BitFields) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ read z.reg = f

/-- Physical word bounds needed by one cable's bit traversal. -/
structure BitFields.Fits (f : BitFields) (w : ℕ) : Prop where
  /-- The last actual within-bin ordinal fits. -/
  ordinals : f.start+f.width ≤ 2^w
  /-- The contiguous destination range fits. -/
  destination : f.dest+f.width ≤ 2^w
  /-- The singleton bin stride fits when the singleton branch runs. -/
  stride : f.kind = 0 → f.blocks*f.bc < 2^w
  /-- Every divisor on an executed packet branch is nonzero. -/
  divisor : f.kind ≠ 0 → 0 < f.width → 0 < f.bc
  /-- Every packet-number computation fits. -/
  packet : ∀ j < f.width, f.kind ≠ 0 → f.first+(f.start+j)/f.bc < 2^w
  /-- The doubled vertex and port index fit. -/
  port : f.kind ≠ 0 → 0 < f.width → 2*f.vertex+f.side < 2^w
  /-- Each actual bit source address fits. -/
  source : ∀ j < f.width, f.source j < 2^w

/-- All row and configuration registers, including the outer cable cursor, survive. -/
def Kept (r t : Reg → ℕ) := ∀ i : Reg, i.val < 30 → i ≠ 23 → t i = r i

/-- Contents after exactly the first `k` bits have been copied. -/
def BitFields.image (f : BitFields) (before : ℕ → ℕ) (k a : ℕ) :=
  if f.dest ≤ a ∧ a < f.dest+k then before (f.source (a-f.dest)) else before a

/-- Computing one singleton bit address uses the full directed-bin capacity. -/
def singletonSource : Code := .block [.binary .mul 31 25 26,.binary .mul 31 16 31,
  .binary .add 31 12 31,.binary .add 31 31 30]

/-- Compute the packet number, the endpoint's port and its lane within the block. -/
def packetSource : Code := .block [.binary .div 31 30 26,.binary .add 31 19 31,
  .binary .mul 31 31 27,.binary .add 31 24 31,.binary .add 31 31 28,
  .binary .mul 32 2 20,.binary .add 32 32 21,.binary .mul 32 32 26,
  .binary .add 31 31 32,.binary .mod 32 30 26,.binary .add 31 31 32]

/-- Read one source bit and write it to its cable-relative port position. -/
def copyBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,
  .load 32 31,.binary .add 33 22 23,.store 33 32]

/-- Advance only the within-cable cursor after the source read and destination store. -/
def scatterStep : Code := copyBit.seq (.binary .add 23 23 1)

/-- Scatter all real bits of this owned cable; zero-width cables only pay setup and the guard. -/
def scatterBits : Code := .seq (.copy 23 0) (.whileLt 23 15 scatterStep)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCableHostScatterRun
section
/-! # Executing the singleton and packet host scatters in finite native words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

theorem ready_of_kept {f : BitFields} {z t : NatState} (ready : f.Ready z)
    (keep : Kept z.reg t.reg) : f.Ready t := by
  refine ⟨(keep 0 (by decide) (by decide)).trans ready.1,
    (keep 1 (by decide) (by decide)).trans ready.2.1,
    (keep 2 (by decide) (by decide)).trans ready.2.2.1,?_⟩
  rw [← ready.2.2.2]
  simp only [BitFields.read]
  congr 1 <;> exact keep _ (by decide) (by decide)

private theorem image_succ (f : BitFields) (before : ℕ → ℕ) (j : ℕ) :
    Function.update (f.image before j) (f.dest+j) (before (f.source j)) = f.image before (j+1) := by
  funext a
  by_cases same : a = f.dest+j
  · subst a
    simp [BitFields.image]
  · rw [Function.update_of_ne same]
    by_cases h : f.dest ≤ a ∧ a < f.dest+j
    · simp [BitFields.image,h,show f.dest ≤ a ∧ a < f.dest+(j+1) by omega]
    · simp [BitFields.image,h,show ¬(f.dest ≤ a ∧ a < f.dest+(j+1)) by omega]

private theorem step_kept (pub : Arg → ℕ) (z : NatState) :
    Kept z.reg (scatterStep.fixedEval pub z).reg := by
  intro r hr ne
  change Function.update _ 23 _ r = _
  rw [Function.update_of_ne ne]
  exact copyBit.fixedEval_protected _ _ (by decide) _ hr

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w) (before : ℕ → ℕ)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (j : ℕ) (hj : j < f.width) (s : Bank w) (m : Memory w)
    (ready : f.Ready (.ofWords s m)) (index : (s 23).val = j) (mem : readings m = f.image before j) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun t =>
      Kept (readings s) t.reg ∧ t.reg 23 = j+1 ∧ t.mem = f.image before (j+1)) := by
  let z := NatState.ofWords s m
  obtain ⟨r0,r1,r2,fields⟩ := ready
  change z.reg 0 = 0 at r0
  change z.reg 1 = 1 at r1
  change z.reg 2 = 2 at r2
  change z.reg 23 = j at index
  change BitFields.read z.reg = f at fields
  have r12 := congrArg BitFields.singletonBase fields
  have r16 := congrArg BitFields.key fields
  have r17 := congrArg BitFields.start fields
  have r18 := congrArg BitFields.kind fields
  have r19 := congrArg BitFields.first fields
  have r20 := congrArg BitFields.vertex fields
  have r21 := congrArg BitFields.side fields
  have r22 := congrArg BitFields.dest fields
  have r24 := congrArg BitFields.packetBase fields
  have r25 := congrArg BitFields.blocks fields
  have r26 := congrArg BitFields.bc fields
  have r27 := congrArg BitFields.bankWidth fields
  have r28 := congrArg BitFields.selectorWidth fields
  dsimp only [BitFields.read] at r12 r16 r17 r18 r19 r20 r21 r22 r24 r25 r26 r27 r28
  have src := fit.source j hj
  have dest : f.dest+j < 2^w := by have := fit.destination; omega
  have ordinal : f.start+j < 2^w := by have := fit.ordinals; omega
  have inc : j+1 < 2^w := by
    have r15 := congrArg BitFields.width fields
    have bound := (s 15).isLt
    change (s 15).val = f.width at r15
    omega
  have safe : scatterStep.fixedSafe w (readings pub) z := by
    by_cases single : f.kind = 0
    · rw [BitFields.source,ite_eq_left single] at src
      have a : f.key*(f.blocks*f.bc) < 2^w := by omega
      have b : f.singletonBase+f.key*(f.blocks*f.bc) < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,singletonSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r12,r16,r17,
        r18,r22,r25,r26,single,ordinal,fit.stride single,a,b,src,dest,inc]
    · rw [BitFields.source,ite_eq_right single] at src
      have bpos := fit.divisor single (Nat.zero_lt_of_lt hj)
      have packet := fit.packet j hj single
      have port := fit.port single (Nat.zero_lt_of_lt hj)
      have a : (f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have b : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth < 2^w := by omega
      have c : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth < 2^w := by omega
      have v : 2*f.vertex < 2^w := by omega
      have vs : (2*f.vertex+f.side)*f.bc < 2^w := by omega
      have s0 : f.packetBase+(f.first+(f.start+j)/f.bc)*f.bankWidth+f.selectorWidth+
        (2*f.vertex+f.side)*f.bc < 2^w := by omega
      simp (config := {decide := true}) [scatterStep,copyBit,packetSource,Code.block,Code.fixedSafe,
        Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,index,r0,r1,r2,r17,r18,r19,
        r20,r21,r22,r24,r26,r27,r28,single,ordinal,bpos,packet,port,a,b,c,v,vs,s0,src,dest,inc]
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨step_kept _ _, ?_, ?_⟩
  · change (scatterStep.fixedEval (readings pub) z).reg 23 = _
    have k23 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 23 (by decide)
    have k1 := copyBit.fixedEval_protected (readings pub) z (lo := 30) (by decide) 1 (by decide)
    simp only [scatterStep,Code.fixedEval,Code.evalNat,addressOp,Function.update_self,k23,k1,index,r1]
  · have read : z.mem (f.source j) = before (f.source j) := by
      change readings m (f.source j) = _
      rw [mem,BitFields.image,ite_eq_right (by rcases separate j hj with hs|hs <;> omega)]
    have wrote : (scatterStep.fixedEval (readings pub) z).mem =
        Function.update z.mem (f.dest+j) (z.mem (f.source j)) := by
      by_cases single : f.kind = 0
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,singletonSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r12,r16,r17,r18,r22,r25,r26,single]
      · simp (config := {decide := true}) [BitFields.source,scatterStep,copyBit,packetSource,Code.block,
          Code.fixedEval,Code.evalNat,addressOp,index,r0,r2,r17,r18,r19,r20,r21,r22,r24,r26,r27,r28,single]
    change (scatterStep.fixedEval (readings pub) z).mem = _
    rw [wrote,read]
    change Function.update (readings m) _ _ = _
    rw [mem,image_succ]

/-- The actual finite-word scatter visits each bit once, retains all caller
registers except its inner cursor and scratch bank, and modifies only the
cable's contiguous port interval. Both branches read the original source bit. -/
theorem run_scatterBits {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (f : BitFields) (fit : f.Fits w)
    (separate : ∀ j < f.width, f.source j < f.dest ∨ f.dest+f.width ≤ f.source j)
    (s : Bank w) (m : Memory w) (ready : f.Ready (.ofWords s m)) :
    BoundedRun pub macros scatterBits s m (2+f.width*(scatterStep.slots+1)) (fun z =>
      Kept (readings s) z.reg ∧ z.reg 23 = f.width ∧ z.mem = f.image (readings m) f.width) := by
  let P (j : ℕ) (z : NatState) := Kept (readings s) z.reg ∧ z.reg 23 = j ∧ z.mem = f.image (readings m) j
  have regs (j : ℕ) (z : NatState) (hz : P j z) : z.reg 23 = j ∧ z.reg 15 = f.width := by
    exact ⟨hz.2.1,(hz.1 15 (by decide) (by decide)).trans (congrArg BitFields.width ready.2.2.2)⟩
  have step (j : ℕ) (hj : j < f.width) (u : Bank w) (mu : Memory w) (hz : P j (.ofWords u mu)) :
      BoundedRun pub macros scatterStep u mu scatterStep.slots (P (j+1)) := by
    apply (run_step pub macros f fit (readings m) separate j hj u mu (ready_of_kept ready hz.1) hz.2.1 hz.2.2).mono le_rfl
    rintro z ⟨keep,rest⟩
    exact ⟨fun r hr ne => (keep r hr ne).trans (hz.1 r hr ne),rest⟩
  have init := (Code.copy 23 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 23 15 scatterStep) (t := (f.width-0)*(scatterStep.slots+1)+1) (Q := P f.width)
    (fun u mu hu => run_counted_loop pub macros 23 15 scatterStep f.width scatterStep.slots P regs step
      0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨fun r _ ne => Function.update_of_ne ne ..,ready.1,?_⟩
        funext a
        change readings m a = f.image (readings m) 0 a
        simp only [BitFields.image,Nat.add_zero,ite_eq_right (show ¬(f.dest ≤ a ∧ a < f.dest) by omega)]))
  exact run.mono (by change 1+((f.width-0)*(scatterStep.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    (fun _ x => x)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0232
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsRead
section
/-! # Native initialization and addressing of the secondary pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsInput
section
/-! # Pin lookup in the initialized memory of the actual processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- The three fields extracted from each processor tape by the public input parser. -/
structure ProcessorFields (L : Layout) where
  /-- The whole literal, including its pinned program prefix and length words. -/
  literal : Fin L.processors → List Bool
  /-- The separate exterior bit strings in physical order. -/
  exterior : Fin L.processors → List (List Bool)
  /-- The final, literal-width array carrying the additional pins. -/
  pins : Fin L.processors → List Bool
  /-- Each literal has the publicly specified bit count. -/
  literal_length (i) : (literal i).length = L.literal
  /-- Each processor has an exterior block for every other team. -/
  exterior_count (i) : (exterior i).length = L.teams-1
  /-- Each partner block occupies the public link width. -/
  link_length (i) (bs : List Bool) (h : bs ∈ exterior i) : bs.length = L.link
  /-- The additional pin array has exactly the same width as the literal. -/
  pins_length (i) : (pins i).length = L.literal

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The exterior fields occupy a consecutive array of link-width blocks. -/
theorem exterior_length (i : Fin L.processors) : (r.exterior i).flatten.length = (L.teams-1) * L.link := by
  have lengths : (r.exterior i).map List.length = (r.exterior i).map (fun _ => L.link) :=
    List.map_congr_left (r.link_length i)
  simp [List.length_flatten, lengths, r.exterior_count]

/-- One complete RAM initialization segment as returned by the processor's input parser. -/
def row (i : Fin L.processors) : List Bool :=
  TeamTapeInput.inputData (r.literal i) (r.exterior i) (r.pins i)

/-- The actual concatenation of the processor segments in memory address order. -/
def header : List Bool := (List.ofFn r.row).flatten

/-- The consecutive additional pins obtained by omitting each literal and exterior block. -/
def pinBits : List Bool := (List.ofFn r.pins).flatten

/-- Every physical processor segment occupies exactly one stride. -/
theorem row_length (i : Fin L.processors) : (r.row i).length = L.stride := by
  simp [row, TeamTapeInput.inputData, r.literal_length, r.exterior_length, r.pins_length,
    Layout.stride, Layout.offset, Nat.add_assoc]

/-- The initialized memory occupies the full declared processor interval. -/
theorem header_length : r.header.length = L.processors * L.stride := by
  simp [header, List.length_flatten, List.map_ofFn, Function.comp_def, r.row_length]

/-- The total flat width of all additional pin blocks. -/
theorem pinBits_length : r.pinBits.length = L.count := by
  simp [pinBits, List.length_flatten, List.map_ofFn, Function.comp_def, r.pins_length, Layout.count]

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- Reading an actual live pin address gives the corresponding entry in the
concatenated secondary fields, for every flat index. -/
theorem header_pin (x : ℕ) (hx : x < L.count) :
    r.header[livePinAddress L.teams L.literal L.link x]? = r.pinBits[x]? := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by intro h; simp [h] at hx)
  let i : Fin L.processors := ⟨x / L.literal, (Nat.div_lt_iff_lt_mul hl).2 hx⟩
  have hj := Nat.mod_lt x hl
  have hj' : L.offset + x % L.literal < L.stride := by unfold Layout.stride; omega
  have lookup := getElem?_rows r.row r.row_length i (L.offset+x%L.literal) hj'
  have pinsLookup := getElem?_rows r.pins r.pins_length i (x%L.literal) hj
  have hflat : i.val * L.literal + x%L.literal = x := Nat.div_add_mod' x L.literal
  rw [hflat] at pinsLookup
  rw [header, livePinAddress_layout, Nat.add_assoc, lookup, pinBits, pinsLookup]
  unfold row TeamTapeInput.inputData
  have hlen : (r.literal i ++ (r.exterior i).flatten).length = L.offset := by
    simp [Layout.offset, r.literal_length, r.exterior_length]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- The genuine input segment agrees word for word with the initialized processor tapes. -/
def ContainsInput {w : ℕ} (m : Memory w) : Prop :=
  ∀ a < r.header.length, m a = TeamTapeInputEmit.headerWord w r.header a

/-- The time-zero memory reconstructed from the actual read/write records has the input segment. -/
theorem containsInput_initial (w : ℕ) :
    r.ContainsInput (RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)) :=
  fun _ h ↦ ite_eq_left h

/-- Booting a frame above the input segment preserves every actual processor bit. -/
theorem ContainsInput.boot {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (pub : Arg → Word w) (count : ℕ) (above : r.header.length ≤ (pub 0).val) :
    r.ContainsInput (bootMemory pub m count) := by
  intro a ha
  have lt : a < (pub 0).val := ha.trans_le above
  simpa [bootMemory, Nat.not_le.mpr lt] using h a ha

/-- A later store outside the input segment preserves the actual processor words. -/
theorem ContainsInput.store {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (a : ℕ) (v : Word w) (above : r.header.length ≤ a) : r.ContainsInput (Function.update m a v) :=
  fun _ hi ↦ (Function.update_of_ne (hi.trans_le above).ne ..).trans (h _ hi)

/-- Every preserved live-word probe decodes the secondary pin at the same flat index. -/
theorem ContainsInput.pin {w : ℕ} {r : ProcessorFields L} {m : Memory w} (h : r.ContainsInput m)
    (x : ℕ) (hx : x < L.count) :
    m (livePinAddress L.teams L.literal L.link x) = TeamTapeInputEmit.headerWord w r.pinBits x := by
  rw [h _ (r.header_length ▸ livePinAddress_lt L hx)]
  simp only [TeamTapeInputEmit.headerWord, r.header_pin x hx]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

/-- In the transcript checker's actual time-zero memory, the addressed word encodes
the same bit as the flat index into the collected pin fields. -/
theorem initialized_pin (w x : ℕ) (hx : x < L.count) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (livePinAddress L.teams L.literal L.link x) =
      TeamTapeInputEmit.headerWord w r.pinBits x :=
  (r.containsInput_initial w).pin x hx

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionExteriorInput
section
/-! # Physical exterior reads from the initialized processor tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- Processor containing a flat bit position of an exterior link. -/
def Layout.exteriorProcessor (L : Layout) (pos : ℕ) (hpos : pos < L.processors * L.link) :
    Fin L.processors :=
  ⟨pos / L.link, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hpos))).2 hpos⟩

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- The processor's exterior string for the designated partner. Its slot in the
input tape skips the calling team. -/
def exteriorBlock (i : Fin L.processors) (partner : ℕ) : List Bool :=
  (r.exterior i)[if partner < L.team then partner else partner - 1]?.getD []

/-- The physical link address selects the intended processor, exterior string
and bit inside that string in the flattened initialization stream. -/
theorem header_exterior (partner pos : ℕ) (ht : L.team < L.teams) (hp : partner < L.teams)
    (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    r.header[physicalBitAddress L.team L.teams L.literal L.link partner pos]? =
      (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)[pos % L.link]? := by
  let i := L.exteriorProcessor pos hpos
  let k := if partner < L.team then partner else partner - 1
  have hk : k < L.teams - 1 := by dsimp [k]; split <;> omega
  have hk' : k < (r.exterior i).length := r.exterior_count i ▸ hk
  have hj : pos % L.link < L.link := Nat.mod_lt _ (by
    by_contra! h
    simp [show L.link = 0 by omega] at hpos)
  let off := k * L.link + pos % L.link
  have hoff : off < (L.teams - 1) * L.link := by
    have h := Nat.mul_le_mul_right L.link (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at h
    dsimp [off]
    omega
  have hrow : L.literal + off < L.stride := by unfold Layout.stride Layout.offset; omega
  have addr : physicalBitAddress L.team L.teams L.literal L.link partner pos =
      i.val * L.stride + (L.literal + off) := by
    simp only [physicalBitAddress, i, Layout.exteriorProcessor, Layout.stride, Layout.offset, off, k]
    ring
  rw [addr, header, getElem?_rows r.row r.row_length i _ hrow, row, TeamTapeInput.inputData]
  have hpre : L.literal + off < (r.literal i ++ (r.exterior i).flatten).length := by
    rw [List.length_append, r.literal_length, r.exterior_length]
    omega
  rw [List.getElem?_append_left hpre,
    List.getElem?_append_right (by rw [r.literal_length]; omega), r.literal_length,
    Nat.add_sub_cancel_left]
  change (r.exterior i).flatten[k * L.link + pos % L.link]? =
    ((r.exterior i)[k]?.getD [])[pos % L.link]?
  rw [RAMSort.getElem?_flatten_rect (r.link_length i) hk' hj, List.getElem?_eq_getElem hk']
  rfl

/-- Every valid exterior address falls inside the complete processor header. -/
theorem exterior_address_lt_header (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    physicalBitAddress L.team L.teams L.literal L.link partner pos < r.header.length := by
  have hl : 0 < L.link := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  obtain ⟨hq, _, hu⟩ := physicalBitAddress_bounds (literal := L.literal) ht hp hd hl hpos
  have hs : 2 * L.literal + (L.teams - 1) * L.link = L.stride := by
    unfold Layout.stride Layout.offset
    omega
  have hh := Nat.mul_le_mul_right L.stride (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at hh
  rw [hs] at hu
  rw [r.header_length]
  have : L.literal + (L.teams - 1) * L.link ≤ L.stride := by
    unfold Layout.stride Layout.offset
    omega
  omega

/-- Any memory preserving the initialized processor input reads this exterior word,
including after boot or scratch stores above the header. -/
theorem ContainsInput.exterior {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    m (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) := by
  rw [h _ (r.exterior_address_lt_header partner pos ht hp hd hpos)]
  simp only [TeamTapeInputEmit.headerWord, r.header_exterior partner pos ht hp hd hpos]

/-- The checker’s actual time-zero memory reads the addressed exterior bit
as the word encoding of the partner string at the link remainder. -/
theorem initialized_exterior (w partner pos : ℕ) (ht : L.team < L.teams)
    (hp : partner < L.teams) (hd : partner ≠ L.team) (hpos : pos < L.processors * L.link) :
    RAMMemory.initialMemory r.header.length (TeamTapeInputEmit.headerWord w r.header)
        (physicalBitAddress L.team L.teams L.literal L.link partner pos) =
      TeamTapeInputEmit.headerWord w (r.exteriorBlock (L.exteriorProcessor pos hpos) partner)
        (pos % L.link) :=
  (r.containsInput_initial w).exterior partner pos ht hp hd hpos

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionExteriorSlots
section
/-! # Exterior link arrays in the signed diagonal input layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP BurstRAM

variable {R r link d : ℕ} {Edge : Type}

/-- Exterior input strings of one processor, obtained from the common assignment
to the unordered direct links in the signed contraction. -/
def exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    List (List Bool) :=
  List.ofFn fun k : Fin R => List.ofFn fun b : Fin link =>
    links (.inr (blockOf u (u.succAbove k) (u.ne_succAbove k), j, b))

/-- The local team is omitted from the partner list. -/
theorem exteriorRows_count (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool) :
    (exteriorRows u j links).length = R := by simp [exteriorRows]

/-- Every partner contributes a link-width string, even for empty link widths. -/
theorem exteriorRows_width (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (bs : List Bool) (h : bs ∈ exteriorRows u j links) : bs.length = link := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp h
  simp

/-- Concatenating the exterior strings gives exactly the exterior part of
the evaluated symbolic input tape, in its original order. -/
theorem flatten_exteriorRows (u : Fin (R + 1)) (j : Fin r) (links : Wire R r link Edge → Bool)
    (pins : Fin d → Bool) :
    (exteriorRows u j links).flatten =
      (List.ofFn fun off : Fin (R * link) => (exteriorSlot u j off).read pins links) := by
  rw [RAMTape.SuccessorFields.raw_eq_flatten]
  simp only [exteriorRows, exteriorSlot, Equiv.symm_apply_apply, InputSlot.read]

/-- Position of a partner among the teams other than the caller. -/
def partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) : Fin R :=
  ⟨if v.val < u.val then v.val else v.val - 1, by
    have hv := v.isLt
    have hu := u.isLt
    have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
    split <;> omega⟩

/-- The public skipped-rank formula is the inverse of the input layout's team omission. -/
theorem succAbove_partnerRank (u v : Fin (R + 1)) (hd : u ≠ v) :
    u.succAbove (partnerRank u v hd) = v := by
  have hn : u.val ≠ v.val := fun h => hd (Fin.ext h)
  by_cases hv : v.val < u.val
  · have hs : (partnerRank u v hd).castSucc < u := by
      simpa only [Fin.lt_def, Fin.val_castSucc, partnerRank, ite_eq_left hv] using hv
    rw [Fin.succAbove_of_castSucc_lt _ _ hs]
    exact Fin.ext (by simp [partnerRank, hv])
  · have hs : u ≤ (partnerRank u v hd).castSucc := by
      simp only [Fin.le_def, Fin.val_castSucc, partnerRank, ite_eq_right hv]
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hs]
    apply Fin.ext
    simp only [Fin.val_succ, partnerRank, ite_eq_right hv]
    omega

/-- An exterior read at the skipped partner rank gives the word for precisely
the wire shared by both endpoints of that physical link. -/
theorem exteriorRows_word (w : ℕ) (u v : Fin (R + 1)) (hd : u ≠ v) (j : Fin r)
    (b : Fin link) (links : Wire R r link Edge → Bool) :
    TeamTapeInputEmit.headerWord w ((exteriorRows u j links)[(partnerRank u v hd).val]?.getD []) b =
      TeamTapeInputEmit.word w (links (.inr (blockOf u v hd, j, b))).toNat := by
  have hr : (partnerRank u v hd).val < (exteriorRows u j links).length :=
    by rw [exteriorRows_count]; exact (partnerRank u v hd).isLt
  rw [List.getElem?_eq_getElem hr]
  simp only [exteriorRows, Option.getD_some, List.getElem_ofFn, Fin.eta, TeamTapeInputEmit.headerWord]
  simp [b.isLt, succAbove_partnerRank u v hd]

end Diagonal.Layout

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinSlots
section
/-! # The signed contraction's actual literal, exterior and pin memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins


variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Dimensions and scratch bases for the pin reader on one team of the signed contraction. -/
def Wiring.pinLayout (u : Fin (R+1)) (ibase hbase starbase : ℕ) : Layout :=
  ⟨u.val, R+1, r, G.program.length+t, link, d, ibase, hbase, starbase⟩

/-- Concrete data read by the processor-tape parser when its symbolic inputs are the
actual contraction slots. The routing stack follows these initialized RAM fields. -/
def Wiring.processorFields (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    ProcessorFields (G.pinLayout u ibase hbase starbase) where
  literal j := G.program ++ List.ofFn (G.literal u j)
  exterior j := exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))
  pins j := List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a)
  literal_length _ := by simp [Wiring.pinLayout]
  exterior_count _ := exteriorRows_count ..
  link_length i := exteriorRows_width u i _
  pins_length _ := List.length_ofFn

/-- Actual bit occupying position `x` of the flattened secondary fields. Only
the first `d` positions of team zero carry a live index bit. -/
def liveBit (u : Fin (R+1)) (pin : Fin d → Bool) (x : ℕ) : Bool :=
  if u = 0 then if h : x < d then pin ⟨x,h⟩ else false else false

/-- Flattening the per-processor pin fields produces exactly the specified live
index and its clamped padding, in the contraction's processor order. -/
theorem Wiring.processorFields_pins (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    (G.processorFields u pin ext ibase hbase starbase).pinBits =
      List.ofFn fun x : Fin (r*(G.program.length+t)) => liveBit u pin x.val := by
  rw [List.ofFn_mul]
  simp only [ProcessorFields.pinBits, Wiring.processorFields, Wiring.pinLayout]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [pinBit, liveBit, finProdFinEquiv_apply_val, Nat.mul_comm (G.program.length+t),
    Nat.add_comm j.val]

/-- The complete signed input word splits into the actual parser initialization segment,
interior bits and canonical trailing zero padding. -/
theorem Wiring.word_processorFields (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    List.ofFn (G.word pin ext int u j) =
      (G.processorFields u pin ext ibase hbase starbase).row j ++
        List.ofFn (fun i => (G.interior j i).elim false int) ++
        List.replicate (n-(2*(G.program.length+t) + R*link + inner)) false := by
  calc
    _ = G.input pin ext int u j := G.read_bits pin ext (fun _ => int) u j
    _ = _ := ?_
  have he := flatten_exteriorRows u j (assignments ext (fun _ (_ : Edge) => false)) pin
  change (exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))).flatten =
    List.ofFn (exteriorBit ext u j) at he
  simp only [Wiring.input, ProcessorFields.row, Wiring.processorFields, TeamTapeInput.inputData,
    List.append_assoc]
  rw [← he]
  rfl

/-- Reading the true secondary word returns its encoded contraction slot at each
position, both on team zero and on the teams with entirely clamped pin fields. -/
theorem Wiring.read_liveBit {w : ℕ} (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (x : ℕ) (hx : x < r*(G.program.length+t)) :
    m (RoutingISA.livePinAddress (R+1) (G.program.length+t) link x) =
      TeamTapeInputEmit.word w (liveBit u pin x).toNat := by
  calc
    _ = TeamTapeInputEmit.headerWord w (G.processorFields u pin ext ibase hbase starbase).pinBits x :=
      physical.pin x hx
    _ = _ := by rw [G.processorFields_pins]; simp [TeamTapeInputEmit.headerWord, hx]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPortIndex
section
/-! # The two physical ends of each exterior field

At each processor the partner fields skip the local team. Sorting the two team
names gives the unordered cable, and the comparison retains which end was read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

variable {R : ℕ}

/-- The low team occupies the false end and the high team occupies the true end. -/
def fieldTeam (b : Routing.Block (R+1)) : Bool → Fin (R+1)
  | false => b.val.1
  | true => b.val.2

/-- Each end is distinct from its partner. -/
theorem fieldTeam_ne (b : Routing.Block (R+1)) (s : Bool) :
    fieldTeam b s ≠ fieldTeam b (!s) := by
  cases s
  · exact b.property.ne
  · exact b.property.ne.symm

/-- The partner's local field rank, skipping the current team. -/
def fieldRank (b : Routing.Block (R+1)) (s : Bool) : Fin R :=
  Layout.partnerRank (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s)

/-- Decoding the rank reads the opposite end of the same physical field. -/
theorem succAbove_fieldRank (b : Routing.Block (R+1)) (s : Bool) :
    (fieldTeam b s).succAbove (fieldRank b s) = fieldTeam b (!s) :=
  Layout.succAbove_partnerRank ..

/-- Sorting the teams named by a field end recovers the original unordered block. -/
theorem blockOf_fieldTeam (b : Routing.Block (R+1)) (s : Bool) :
    Layout.blockOf (fieldTeam b s) (fieldTeam b (!s)) (fieldTeam_ne b s) = b := by
  cases s <;> apply Subtype.ext <;> simp [Layout.blockOf,fieldTeam,b.property,not_lt_of_gt b.property]

/-- Ordered cable ends are exactly the fields in the team-local partner order. -/
def endpointEquiv (R : ℕ) : Bool × Routing.Block (R+1) ≃ Fin (R+1) × Fin R where
  toFun x := (fieldTeam x.2 x.1, fieldRank x.2 x.1)
  invFun x :=
    let u := x.1
    let v := u.succAbove x.2
    (decide (v < u), Layout.blockOf u v (u.ne_succAbove x.2))
  left_inv := by
    rintro ⟨s,b⟩
    dsimp only
    simp only [succAbove_fieldRank]
    apply Prod.ext
    · cases s <;> simp [fieldTeam,b.property,not_lt_of_gt b.property]
    · exact blockOf_fieldTeam b s
  right_inv := by
    rintro ⟨u,k⟩
    let v := u.succAbove k
    have hne : u ≠ v := u.ne_succAbove k
    have hr : Layout.partnerRank u v hne = k := by
      apply Fin.succAbove_right_injective
      exact Layout.succAbove_partnerRank ..
    change (fieldTeam (Layout.blockOf u v hne) (decide (v < u)),
      fieldRank (Layout.blockOf u v hne) (decide (v < u))) = (u,k)
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr
    · simpa [Layout.blockOf,h,not_lt_of_gt h,fieldTeam,fieldRank] using hr

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewBlockAddress
section
/-! # Public addresses of occupied intervals in the actual skipped-partner fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

/-- Both named ends of a processor's physical direct link, in the local field order. -/
def physicalEnds (R r : ℕ) : Bool × (Routing.Block (R+1) × Fin r) ↪ Fin (R+1) × (Fin r × Fin R) where
  toFun x := (fieldTeam x.2.1 x.1, x.2.2, fieldRank x.2.1 x.1)
  inj' := by
    rintro ⟨s,b,i⟩ ⟨t,c,j⟩ h
    have hr := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => (x.1,x.2.2)) h
    have hp := congrArg (fun x : Fin (R+1) × (Fin r × Fin R) => x.2.1) h
    have hs : (s,b) = (t,c) := (endpointEquiv R).injective hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
    exact congrArg (fun k => (s,b,k)) hp

variable {R r : ℕ}

/-- The address of offset zero of the field for the other team. -/
abbrev fieldStart (literal stride link : ℕ) :=
  endStart (physicalEnds R r) literal stride link

/-- The initial team and block hosting the indicated end of an occupied interval. -/
abbrev fieldBlock (literal stride link g : ℕ) :=
  endBlock (physicalEnds R r) literal stride link g

variable (literal stride link g : ℕ)

/-- Both original addresses use the same ordered offset within the physical field. -/
theorem fieldBlock_bit (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (s : Bool)
    (j : Fin (pieceWidth _ _ c)) :
    fieldBlock literal stride link g c s =
      (fieldTeam c.1.1 s, (c.1.2.val*stride + literal + (fieldRank c.1.1 s).val*link +
        (pieceOffset _ _ c j).val)/g) := by
  have h := pieceOffset_blocks _ _ c j
  cases s
  · exact Prod.ext rfl (congrArg Prod.fst h).symm
  · exact Prod.ext rfl (congrArg Prod.snd h).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInputParser
section
/-! # Parsing the signed processor words into the actual RAM initialization rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Two self-delimiting compact binary public counts, for RAM input and interior routing. -/
def cutWidth (n : ℕ) : ℕ := 4 * Nat.clog 2 (n+1) + 2

/-- The fixed part of the literal tail contains the two real cut lengths. The rest of
the literal is free to hold site descriptions and other processor-specific advice. -/
def cutTail (n size inner : ℕ) (free : Fin a → Bool) : Fin (cutWidth n+a) → Bool :=
  let bits := TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
    ++ List.ofFn free
  fun j => bits[j.val]'(by
    simpa [bits, cutWidth, TeamTapeInput.length_parameters] using j.isLt)

/-- Enumerating the pinned literal tail restores the exact length fields and free bits. -/
theorem ofFn_cutTail (n size inner : ℕ) (free : Fin a → Bool) :
    List.ofFn (cutTail n size inner free) =
      TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
        ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_append, TeamTapeInput.length_parameters, List.length_ofFn]; rfl
  · intros; simp [cutTail]

/-- A signed-contraction layout with the real public program and compact input
lengths installed in every processor literal. -/
def tapeWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n) :
    Wiring R r (cutWidth n+a) d link inner n Edge where
  program := programPrefix p
  literal u j := cutTail n (2*((programPrefix p).length+(cutWidth n+a))+R*link) inner (free u j)
  interior := interior
  fits := fit

/-- On every assignment of the actual contraction wires, the finite tape parser extracts
precisely the processor row and interior bit stream, including the full program prefix
in the RAM data, within its linear clock. -/
theorem tapeWiring_parse (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
    ∃ k ≤ 46*n+19, TeamTapeInput.program.Runs k
      (TeamTapeInput.initial (List.ofFn (G.word pin ext int u j)))
      (TeamTapeInput.loaded (programPrefix p)
        (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad)
        (fields.row j) route) := by
  intro G fields route pad
  let width := (programPrefix p).length+(cutWidth n+a)
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    dsimp [width] at *
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(List.ofFn (free u j)).length = width := by
    simp [width,cutWidth,Nat.add_assoc]
  obtain ⟨_,_,k,hk,run⟩ := TeamTapeInput.run_layout p n width (List.ofFn (free u j)) (fields.pins j)
    route (fields.exterior j) hc hs
  have hdata : fields.row j = TeamTapeInput.inputData
      (programPrefix p ++ TeamTapeInput.parameters (TeamTapeInput.digits n (2*width+R*link))
          (TeamTapeInput.digits n inner) ++ List.ofFn (free u j)) (fields.exterior j) (fields.pins j) := by
    unfold ProcessorFields.row
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, List.append_assoc]
  have hraw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = fields.row j ++ route ++ pad at hraw
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega, ← hdata] at run
  exact ⟨k,hk,hraw ▸ run⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionExteriorWire
section
/-! # Physical link reads of the wired signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- A surviving processor input in the true RAM image reads exactly the common
summation variable at the queried partner and flat link position. -/
theorem Wiring.read_exterior (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      TeamTapeInputEmit.word w (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  have hn : v.val ≠ u.val := fun h => hd (Fin.ext h.symm)
  exact (physical.exterior v.val pos.val u.isLt v.isLt hn pos.isLt).trans
    (exteriorRows_word w u v hd pos.divNat pos.modNat (assignments ext (fun _ (_ : Edge) => false)))

/-- At every positive machine word width the bit read by the routing ISA is its
ordinary Boolean value, with no modular truncation. -/
theorem Wiring.read_exterior_val (hw : 0 < w) (u v : Fin (R + 1)) (hd : u ≠ v)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ)
    (m : Memory w) (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (pos : Fin (r * link)) :
    readings m (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      (ext (blockOf u v hd, pos.divNat, pos.modNat)).toNat := by
  rw [readings, G.read_exterior u v hd pin ext ibase hbase starbase m physical pos]
  change _ % 2 ^ w = _
  apply Nat.mod_eq_of_lt
  have htwo : 1 < 2 ^ w := Nat.one_lt_pow hw.ne' (by decide)
  cases ext (blockOf u v hd, pos.divNat, pos.modNat) with
  | false => exact Nat.two_pow_pos w
  | true => exact htwo

/-- Opposite team memories at the two ends of the same physical link contain
equal words, even with different scratch bases and subsequent scratch states. -/
theorem Wiring.read_exterior_swap (u v : Fin (R + 1)) (hd : u ≠ v) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (iu hu su iv hv sv : ℕ) (mu mv : Memory w)
    (pu : (G.processorFields u pin ext iu hu su).ContainsInput mu)
    (pv : (G.processorFields v pin ext iv hv sv).ContainsInput mv)
    (pos : Fin (r * link)) :
    mu (physicalBitAddress u.val (R + 1) (G.program.length + t) link v.val pos.val) =
      mv (physicalBitAddress v.val (R + 1) (G.program.length + t) link u.val pos.val) := by
  rw [G.read_exterior u v hd pin ext iu hu su mu pu pos,
    G.read_exterior v u hd.symm pin ext iv hv sv mv pv pos, blockOf_swap u v hd]

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInputRecords
section
/-! # Physical initialization records emitted from the actual signed contraction tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput


variable {R r a inner : ℕ} {Edge : Type}

/-- Parsing and then emitting at the assigned global starting address gives
the true time-zero read/write halves of this processor's complete row, while
leaving its interior links available for the sorting network. -/
theorem tapeWiring_emit {w H start : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (interior : Fin r → Fin inner → Option Edge)
    (d link n : ℕ) (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) (s : Stacks TeamTapeInputEmit.Port)
    (rs : List (WordRecord w)) (ready : TeamTapeInputEmit.Ready hw H start [] rs s) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    2*(start+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19+TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) []
          (rs ++ TeamTapeInputEmit.records w start data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = route := by
  intro G fields data route room cap
  obtain ⟨k,hk,read⟩ := tapeWiring_parse p free interior d link n fit u j pin ext int ibase hbase starbase
  let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
  let post := loaded (programPrefix p)
    (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad) data route
  let mid : Stacks InitPort := Sum.elim post s
  have parse : (program.onPorts Sum.inl).Runs k
      (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective read
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (i | i) hi
      · exact (hi i rfl).elim
      · rfl
  have stage : TeamTapeInputEmit.Ready hw H start data rs (mid ∘ emitPort) :=
    ⟨rfl,ready.cursor,ready.buffer,ready.fields⟩
  obtain ⟨ticks, next, cost, emit, after⟩ := TeamTapeInputEmit.runs stage room cap
  let out := installStacks emitPort mid next
  have embed := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid emit
  have source : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  rw [source] at embed
  have same : out ∘ emitPort = next := funext (installStacks_at emitPort_inj mid next)
  exact ⟨_,out,Nat.add_le_add hk cost,parse.followedBy embed,same ▸ after,
    installStacks_outside mid next (fun k => by cases k <;> simp [emitPort])⟩

/-- Public row starts coincide with the processor-stride addresses used in the RAM. -/
theorem processor_rowStart {L : RoutingISA.Pins.Layout} (F : RoutingISA.Pins.ProcessorFields L)
    (i : Fin L.processors) : TeamTapeInputEmit.rowStart F.row i = i.val * L.stride := by
  let rows := (List.ofFn F.row).take i.val
  have widths : rows.map List.length = rows.map (fun _ => L.stride) := by
    apply List.map_congr_left
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hrow)
    exact F.row_length j
  change rows.flatten.length = _
  rw [List.length_flatten, widths, List.map_const']
  simp [rows]

/-- All per-processor records emitted at their assigned row starts give exactly the
chronological initialization of the same header used by the native live-pin proofs. -/
theorem Wiring.records_processorFields {R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase w : ℕ) :
    let F := G.processorFields u pin ext ibase hbase starbase
    2*F.header.length ≤ 2^w →
      ((List.ofFn fun i : Fin r => TeamTapeInputEmit.records w (i.val * (G.pinLayout u ibase hbase starbase).stride) (F.row i)).flatten).map
        WordRecord.record = (TeamRecords.transcript (fun _ => 0)
          (TeamRecords.initialization F.header.length (TeamTapeInputEmit.headerWord w F.header))).flatMap
            TeamRecords.pair := by
  intro F room
  have result := TeamTapeInputEmit.rows_decode F.row room
  simp only [processor_rowStart] at result
  exact result

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionInputEntry
section
/-! # Pinned processor startup from the signed contraction word and empty workspace -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput

/-- Bit count of the tagged row address and bucket capacity. -/
def setupWidth (w n : ℕ) : ℕ := (2*w+1) + (2*Nat.clog 2 (n+1)+1)

/-- Each processor's setup fields have equal length regardless of their encoded values. -/
theorem length_setupBits (w n start H : ℕ) : (Entry.setupBits w n start H).length = setupWidth w n := by
  simp [Entry.setupBits, TeamTapeInput.digits, Evaluator.InputBank.length_fieldBits, setupWidth]

/-- Public record cursor and buffer parameters followed by the remaining arbitrary bits. -/
def entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) : Fin (setupWidth w n+a) → Bool :=
  let bits := Entry.setupBits w n start H ++ List.ofFn free
  fun j => bits[j.val]'(by simp [bits, length_setupBits])

/-- Enumerating a site's startup tail gives the precise public parameters and advice bytes. -/
theorem ofFn_entryTail {a : ℕ} (w n start H : ℕ) (free : Fin a → Bool) :
    List.ofFn (entryTail w n start H free) = Entry.setupBits w n start H ++ List.ofFn free := by
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_append,length_setupBits,List.length_ofFn]
  · intros; simp [entryTail]

/-- Literal width including the program, both input cuts, record parameters and free bits. -/
def entryLiteral (p : UniversalMachine.Program) (w n a : ℕ) : ℕ :=
  (programPrefix p).length + (cutWidth n+(setupWidth w n+a))

/-- The actual distance between starts of adjacent RAM initialization rows. -/
def entryStride (p : UniversalMachine.Program) (w n a R link : ℕ) : ℕ :=
  2*entryLiteral p w n a + R*link

variable {R r a inner : ℕ} {Edge : Type}

/-- Wiring from which the real signed processor reads all four initialization parameters,
including its globally addressed row start. -/
def entryWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ)
    (fit : entryStride p w n a R link + inner ≤ n) :
    Wiring R r (cutWidth n + (setupWidth w n + a)) d link inner n Edge :=
  tapeWiring p (fun u j => entryTail w n (j.val*entryStride p w n a R link) H (free u j))
    interior d link n fit

/-- With every workspace stack empty, the real fixed entry table turns the site's
signed input word into its globally addressed record buffer and retains its actual
interior link bits and remaining literal advice. -/
theorem entryWiring_start_full (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w start) ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad ∧
        out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
        out (.inr .bucket) = List.replicate H true := by
  intro G fields data route start pad room cap
  let width := entryLiteral p w n a
  have he : (fields.exterior j).flatten.length = R*link := by
    simpa only [fields,G,entryWiring,Wiring.pinLayout,tapeWiring,Nat.add_sub_cancel] using fields.exterior_length j
  have hp : (fields.pins j).length = width := fields.pins_length j
  have hr : route.length = inner := List.length_ofFn
  have hs : width+(fields.exterior j).flatten.length+(fields.pins j).length+route.length ≤ n := by
    rw [he,hp,hr]
    change 2*width+R*link+inner ≤ n at fit
    omega
  have hc : (programPrefix p).length+4*Nat.clog 2 (n+1)+2+(Entry.setupBits w n start H ++ List.ofFn (free u j)).length = width := by
    simp [width,entryLiteral,cutWidth,length_setupBits,Nat.add_assoc]
  have run := Entry.runs hw p n width start H (List.ofFn (free u j)) (fields.pins j) route (fields.exterior j) hH hc hs
  have hdata : data = TeamTapeInput.inputData
      (programPrefix p ++ parameters (digits n (2*width+R*link)) (digits n inner) ++
        (Entry.setupBits w n start H ++ List.ofFn (free u j))) (fields.exterior j) (fields.pins j) := by
    change TeamTapeInput.inputData (programPrefix p ++ List.ofFn (cutTail _ _ _ _)) _ _ = _
    rw [ofFn_cutTail, ofFn_entryTail, List.append_assoc]
    rfl
  dsimp only at run
  rw [he,hp,hr,show width+R*link+width = 2*width+R*link by omega,←hdata] at run
  obtain ⟨k,out,hk,read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩ := run room cap
  have raw := G.word_processorFields u j pin ext int ibase hbase starbase
  change List.ofFn (G.word pin ext int u j) = data ++ route ++ pad at raw
  exact ⟨k,out,hk,raw ▸ read,ready,hroute,hstart,hpeek,hbits,hhigh,hscratch,hbucket⟩

/-- The record buffer and two remaining input streams after physical startup. -/
theorem entryWiring_start (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n w H : ℕ) (hw : 2 ≤ w) (hH : H ≤ n)
    (fit : entryStride p w n a R link + inner ≤ n) (u : Fin (R+1)) (j : Fin r)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (ibase hbase starbase : ℕ) :
    let G := entryWiring p free interior d link n w H fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    let start := j.val * entryStride p w n a R link
    let pad := List.replicate (n-(entryStride p w n a R link+inner)) false
    2*(start+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
          (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
        Entry.program.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) (fun _ => [])) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) [] (TeamTapeInputEmit.records w start data)
          (out ∘ Entry.setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out (.inl (.cut .incident)) = route ∧
        out (.inl (.peek .input)) = List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad := by
  intro G fields data route start pad room cap
  obtain ⟨k,out,hk,read,ready,hroute,_,hpeek,_⟩ :=
    entryWiring_start_full p free interior d link n w H hw hH fit u j pin ext int
      ibase hbase starbase room cap
  exact ⟨k,out,hk,read,ready,hroute,hpeek⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireReads
section
/-! # Native reads of the header, two transmission legs and padding

The routing program reads words of initialized RAM at physical processor addresses.
The wire-layout equivalence identifies each such word with its Boolean component
in the common exterior assignment, including at the higher endpoint of a block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
  (L : WireLayout (R+1) r link) (u v : Fin (R+1)) (hne : u ≠ v) (pin : Fin d → Bool)
  (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
  (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)

private theorem exterior_region (b : Block (R+1)) (z : L.Slot b) :
    ext (b,L.coordinates b z) = L.regionValues (L.exteriorEquiv ext) b z := by
  have h := congrFun (L.exteriorEquiv.symm_apply_apply ext) (b,L.coordinates b z)
  change L.regionValues _ b ((L.coordinates b).symm (L.coordinates b z)) = _ at h
  simpa only [Equiv.symm_apply_apply] using h.symm

include physical

/-- Physical RAM read for any of the four regions of the actual unordered block. -/
theorem Wiring.read_message_region (hw : 0 < w) (z : L.Slot (blockOf u v hne)) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.position (blockOf u v hne) z).val) =
      (L.regionValues (L.exteriorEquiv ext) (blockOf u v hne) z).toNat := by
  exact (G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical _).trans
    (congrArg Bool.toNat (exterior_region L ext (blockOf u v hne) z))

/-- The actual processor RAM prefix returns the broadcast component of its shared block. -/
theorem Wiring.read_message_header (hw : 0 < w) (i : Fin L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val i.val) =
      ((L.exteriorEquiv ext).broadcast (blockOf u v hne) i).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inl i)

/-- The actual padding scan reads each bit of the unused suffix in its native order. -/
theorem Wiring.read_message_padding (hw : 0 < w) (i : Fin (L.slack (blockOf u v hne))) :
    let b := blockOf u v hne
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)))) =
      ((L.exteriorEquiv ext).padding ⟨b,i⟩).toNat :=
  G.read_message_region L u v hne pin ext ibase hbase starbase m physical hw (.inr (.inr (.inr i)))

/-- With the genuine prefix and total tables installed, the processor at the specified
endpoint reads exactly its oriented hop. The same physical word is visible to its relay. -/
theorem Wiring.read_message_leg (hw : 0 < w) {endpoint relay : Fin (R+1)}
    (p : Hop L.three L.width endpoint relay)
    (shared : blockOf u v hne = blockOf endpoint relay (hop_ne_relay p))
    (pub : Arg → ℕ) (tab : AddressTables L.three L.width pub (readings m))
    (head : frameField pub (readings m) 5 = L.header) :
    readings m (physicalBitAddress u.val (R+1) (G.program.length+t) link v.val
      (legPosition pub (readings m) endpoint relay p.1 (p.2.val / ((R+1)-2)))) =
      ((L.exteriorEquiv ext).hop endpoint relay p).toNat := by
  rw [tab.legPosition_eq p, head]
  rcases lt_or_gt_of_ne (hop_ne_relay p) with huv | hvu
  · let b : Block (R+1) := ⟨(endpoint,relay),huv⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,huv]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inl p)))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inl p)))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_low, b, ite_eq_right (not_lt_of_gt huv), Nat.add_zero, Nat.zero_add, Nat.add_comm] using hread.trans he
  · let b : Block (R+1) := ⟨(relay,endpoint),hvu⟩
    have hslot : blockOf endpoint relay (hop_ne_relay p) = b := by simp [blockOf,b,not_lt_of_gt hvu]
    have hread := G.read_exterior_val hw u v hne pin ext ibase hbase starbase m physical
      (L.position b (.inr (.inr (.inl p))))
    rw [shared, hslot] at hread
    have he := congrArg Bool.toNat (exterior_region L ext b (.inr (.inr (.inl p))))
    change _ = ((L.exteriorEquiv ext).hop endpoint relay p).toNat at he
    simpa only [L.position_high, b, ite_eq_left hvu, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hread.trans he

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsEffects
section
/-! # Store and choice effects of the pin preparation loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)


variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

/-- All twelve persistent register words are unchanged. -/
def SamePrefix (s t : Bank w) : Prop := ∀ i : Reg, i.val < 12 → t i = s i

/-- Straight-line suffix of the real-index branch, once the live word has been fetched. -/
def realTail : Code := .block [.binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- Write the substituted value, then increment the loop cursor. -/
def stepTail : Code := .block [.binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The real branch writes the physical input word to the live-column array and makes
exactly one private guess, recording it in register 15. -/
theorem realTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) :
    ∃ es t, Runs pub macros realTail s m es t (Function.update m (s 10+s 6).val (s 14)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ SamePrefix s t ∧
      t 15 = (if b then s 1 else s 2) := by
  let z := effect b s m realTail
  have rr := effect_runs pub macros b s m realTail (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, realTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    have h15 : i ≠ 15 := by intro e; subst i; omega
    cases b <;> simp [z, realTail, Code.block, effect, h16, h15]
  · cases b <;> simp [z, realTail, Code.block, effect, Function.update]

/-- The common suffix changes exactly the designated scratch entry and the cursor in the
persistent register prefix. The increment is the native word addition. -/
theorem stepTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros stepTail s m es t (Function.update m (s 9+s 6).val (s 15)) ∧
      traceCost es = 3 ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      SamePrefix (Function.update s 6 (s 6+s 1)) t := by
  let z := effect false s m stepTail
  have rr := effect_runs pub macros false s m stepTail (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, stepTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    by_cases he : i = 6 <;> simp [z, stepTail, Code.block, effect, BinaryOp.eval, he, h16]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsStep
section
/-! # Semantics of one substituted index position -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

instance (L : Layout) (x : ℕ) : Decidable (L.active x) := inferInstanceAs
  (Decidable (L.team = 0 ∧ x < L.width))

/-- Only the real prefix on team zero contributes a bit to the nondeterministic path. -/
def stepBits (L : Layout) (x : ℕ) (b : Bool) : List Bool :=
  if L.active x then [b] else []

/-- The exact scratch-memory updates, retaining the true physical live word at active positions. -/
def nextMemory (L : Layout) (x : ℕ) (m : Memory w) (b : Bool) : Memory w :=
  if L.active x then
    Function.update (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)))
      (L.ibase+x) (Fin.ofNat _ b.toNat)
  else Function.update m (L.ibase+x) 0

private theorem word_sum {s : Bank w} {u v : Reg} {a b : ℕ}
    (hu : readings s u = a) (hv : readings s v = b) (fit : a+b < 2^w) :
    (s u + s v).val = a+b := by
  change ((s u).val+(s v).val) % 2^w = a+b
  rw [show (s u).val = a from hu, show (s v).val = b from hv, Nat.mod_eq_of_lt fit]

private theorem Ready.agree {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (he : SamePrefix s t) : Ready L x t := h.congr fun i hi => congrArg Fin.val (he i hi)

private theorem Ready.advance {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (hx : x < L.count) (he : SamePrefix (Function.update s 6 (s 6+s 1)) t) :
    Ready L (x+1) t := by
  have fit : x+1 < 2^w := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (h.count ▸ (s 7).isLt)
  have h6 := word_sum h.cursor h.one fit
  have hup : Ready L (x+1) (Function.update s 6 (s 6+s 1)) := by
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    constructor <;> simp (config := {decide := true}) only [readings, Function.update_apply, ite_false,
      ite_true] at * <;> assumption
  exact hup.agree he

private def condition : Code :=
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2)

private theorem zeroBit (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (L : Layout) (x : ℕ) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.copy 15 2) s m es t m ∧ traceCost es = 1 ∧
      es.flatMap TeamRAM.Event.choices = [] ∧ Ready L x t ∧ t 15 = 0 := by
  refine ⟨_,_,Runs.localStep m rfl rfl, rfl, rfl, h.agree ?_, ?_⟩
  · intro i hi
    have ne : i ≠ 15 := by intro he; subst i; omega
    simp [ne]
  · exact (Function.update_self ..).trans (Fin.ext h.zero)

private theorem chooseRealPin_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros chooseRealPin s m es t
      (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x))) ∧
      traceCost es ≤ 10 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ Ready L x t ∧
      t 15 = Fin.ofNat _ b.toNat := by
  obtain ⟨es,t,r,ct,hr,h14⟩ := fetchLivePin_run L x pub macros m s h hl ha
  obtain ⟨fs,z,q,cs,hs,hpref,hbit⟩ := realTail_run pub macros t m b
  have read : t 14 = m (livePinAddress L.teams L.literal L.link x) := Fin.ext h14
  rw [word_sum hr.hbase hr.cursor hc, read] at q
  refine ⟨es++fs,z, r.seq q, ?_, ?_, hr.agree hpref, ?_⟩
  · have : fetchLivePin.slots = 6 := rfl
    have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]
    omega
  · simp [List.flatMap_append, noChoices r (by rfl), hs]
  · rw [hbit]
    cases b
    · exact Fin.ext hr.zero
    · apply Fin.ext
      change (t 1).val = 1 % 2^w
      exact hr.one.trans (Nat.mod_eq_of_lt (hr.one ▸ (t 1).isLt)).symm

private theorem condition_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros condition s m es t
      (if L.active x then Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)) else m) ∧
      traceCost es ≤ 12 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L x t ∧
      t 15 = (if L.active x then Fin.ofNat _ b.toNat else 0) := by
  have he : s 0 = s 2 ↔ L.team = 0 := (Fin.ext_iff).trans (by change readings s 0 = readings s 2 ↔ _; rw [h.team,h.zero])
  have hw : s 6 < s 8 ↔ x < L.width := by change readings s 6 < readings s 8 ↔ _; rw [h.cursor,h.width]
  by_cases ht : L.team = 0
  · by_cases hh : x < L.width
    · have hact : L.active x := ⟨ht,hh⟩
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := chooseRealPin_run L x pub macros m s b h hl ha (hc hact)
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_left hact]
        exact .ifLt (by rw [ite_eq_left (hw.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
    · have hact : ¬ L.active x := fun a => hh a.2
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_right hact]
        exact .ifLt (by rw [ite_eq_right (hw.not.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
  · have hact : ¬ L.active x := fun a => ht a.1
    obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
    refine ⟨tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
    · rw [ite_eq_right (he.not.mpr ht), ite_eq_right hact]
      exact r
    · change 1+traceCost es ≤ 12; omega
    · simp [tick,stepBits,hact,bs]
    · simpa [hact] using hb

/-- One actual evaluation-loop iteration costs at most sixteen ticks, records its guess
only on the real prefix, preserves the frame registers and makes precisely the prescribed
physical memory updates. -/
theorem preparePinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool) (h : Ready L x s)
    (hx : x < L.count) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hi : L.ibase+x < 2^w)
    (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros preparePinStep s m es t (nextMemory L x m b) ∧
      traceCost es ≤ 16 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,ct,bs,hr,hv⟩ := condition_run L x pub macros m s b h hl ha hc
  obtain ⟨fs,z,q,cs,hs,pref⟩ := stepTail_run pub macros t _
  rw [word_sum hr.ibase hr.cursor hi, hv] at q
  refine ⟨es++fs,z, ?_, ?_, ?_, hr.advance hx pref⟩
  · have run := r.seq q
    by_cases act : L.active x <;> simpa only [preparePinStep, condition, stepTail, Code.block,
      nextMemory, act, ite_true, ite_false] using run
  · have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]; omega
  · simp only [List.flatMap_append, bs, hs, List.append_nil]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsLoop
section
/-! # Native pin preparation through the full physical array

The counted loop preserves the physical live bits whenever the scratch arrays are
disjoint from the inputs. Its only choices are the index bits in increasing order
on team zero, including when the index has width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Memory after the first `k` concrete write steps. -/
def preparedMemory (L : Layout) (guess : ℕ → Bool) (m : Memory w) : ℕ → Memory w
  | 0 => m
  | k+1 => nextMemory L k (preparedMemory L guess m k) (guess k)

/-- Chronological choice list from the first `k` pin-preparation steps. -/
def preparedBits (L : Layout) (guess : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => preparedBits L guess k ++ stepBits L k (guess k)

/-- Choices are exactly the genuine prefix on team zero. -/
theorem preparedBits_eq (L : Layout) (guess : ℕ → Bool) (k : ℕ) :
    preparedBits L guess k =
      List.ofFn (fun j : Fin (if L.team = 0 then min k L.width else 0) => guess j.val) := by
  induction k with
  | zero => simp [preparedBits]
  | succ k ih =>
    rw [preparedBits, ih]
    by_cases h : L.team = 0
    · by_cases hk : k < L.width
      · simp only [h, stepBits, Layout.active, hk, true_and, ite_true, Nat.min_eq_left hk.le,
          Nat.min_eq_left (Nat.succ_le_of_lt hk), Fin.val_cast, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      · simp [h, stepBits, Layout.active, hk, Nat.min_eq_right (Nat.le_of_not_gt hk),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt hk))]
    · simp [h, stepBits, Layout.active]

/-- Bounds on each of the arithmetic addresses calculated by a pin-preparation step. -/
structure LoopFits (w : ℕ) (L : Layout) : Prop where
  /-- The processor bit width used as divisor is positive. -/
  literal : 0 < L.literal
  /-- Physical addresses of live inputs fit in a word. -/
  live : ∀ x < L.count, livePinAddress L.teams L.literal L.link x < 2^w
  /-- Every substituted position has an address in range. -/
  substitute : ∀ x < L.count, L.ibase+x < 2^w
  /-- Every active live-copy address fits in a word. -/
  copy : ∀ x < L.count, L.active x → L.hbase+x < 2^w

private theorem prepare_loop (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (guess : ℕ → Bool) (m : Memory w) (fits : LoopFits w L) (k x : ℕ)
    (he : x+k = L.count) (s : Bank w) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.whileLt 6 7 preparePinStep) s (preparedMemory L guess m x) es t
        (preparedMemory L guess m L.count) ∧ traceCost es ≤ 17*k+1 ∧
      preparedBits L guess x ++ es.flatMap TeamRAM.Event.choices = preparedBits L guess L.count ∧
      Ready L L.count t := by
  induction k generalizing x s with
  | zero =>
    have hx : x = L.count := by omega
    subst x
    have hg : ¬ s 6 < s 7 := by
      change ¬ readings s 6 < readings s 7
      rw [h.cursor, h.count]
      omega
    refine ⟨_, s, Runs.whileDone hg, ?_, ?_, h⟩
    · exact le_rfl
    · simp [tick]
  | succ k ih =>
    have hx : x < L.count := by omega
    have hg : s 6 < s 7 := by
      change readings s 6 < readings s 7
      rwa [h.cursor, h.count]
    obtain ⟨es, u, r, cost, bits, hu⟩ := preparePinStep_run L x pub macros
      (preparedMemory L guess m x) s (guess x) h hx fits.literal (fits.live x hx)
      (fits.substitute x hx) (fits.copy x hx)
    obtain ⟨fs, t, r', cost', bits', ht⟩ := ih (x+1) (by omega) u hu
    refine ⟨_, t, Runs.whileStep hg r r', ?_, ?_, ht⟩
    · change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · simp only [tick, List.flatMap_cons, List.nil_append, List.flatMap_append, bits]
      simpa only [preparedBits, List.append_assoc] using bits'

/-- Running the actual preparation program produces the full scratch state, records precisely
the active guessed word, and costs at most seventeen ticks per physical slot plus setup. -/
theorem preparePins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (guess : ℕ → Bool) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ es t, Runs pub macros preparePins s m es t (preparedMemory L guess m L.count) ∧
      traceCost es ≤ pinSetup.slots + 17*L.count + 1 ∧
      es.flatMap TeamRAM.Event.choices =
        List.ofFn (fun j : Fin (if L.team = 0 then L.width else 0) => guess j.val) ∧
      Ready L L.count t := by
  obtain ⟨es,u,r,ct,hr⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  obtain ⟨fs,t,r',ct',hb,hr'⟩ := prepare_loop L pub macros guess m fits L.count 0 (by omega) u hr
  refine ⟨_, t, r.seq r', ?_, ?_, hr'⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · simp only [List.flatMap_append, noChoices r (by decide), List.nil_append]
    simpa only [preparedBits, List.nil_append, preparedBits_eq, Nat.min_eq_right hwidth, Fin.val_cast] using hb

private theorem nextMemory_other (L : Layout) (m : Memory w) (b : Bool) (x a : ℕ)
    (hi : a ≠ L.ibase+x) (hh : L.active x → a ≠ L.hbase+x) : nextMemory L x m b a = m a := by
  by_cases ha : L.active x <;> simp [nextMemory, ha, hi, hh]

/-- Any address outside the written prefix retains its initial value. -/
theorem preparedMemory_other (L : Layout) (guess : ℕ → Bool) (m : Memory w) (k a : ℕ)
    (hi : ∀ x < k, a ≠ L.ibase+x) (hh : ∀ x < k, L.active x → a ≠ L.hbase+x) :
    preparedMemory L guess m k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [preparedMemory, nextMemory_other L _ _ k a (hi k (by omega)) (hh k (by omega))]
    exact ih (fun x hx => hi x (by omega)) (fun x hx => hh x (by omega))

/-- Distinct scratch arrays and a read-only physical input range for the native loop. -/
structure Separated (L : Layout) : Prop where
  /-- Every substituted cell is disjoint from every written live copy. -/
  scratch : ∀ x < L.count, ∀ y < L.count, L.active y → L.ibase+x ≠ L.hbase+y
  /-- No substituted cell overwrites a physical live bit that will be read. -/
  inputI : ∀ x < L.count, L.active x → ∀ y < L.count,
    livePinAddress L.teams L.literal L.link x ≠ L.ibase+y
  /-- No live-copy cell overwrites a physical live bit that will be read. -/
  inputH : ∀ x < L.count, L.active x → ∀ y < L.count, L.active y →
    livePinAddress L.teams L.literal L.link x ≠ L.hbase+y

/-- Placing both scratch intervals after the processor inputs, in either disjoint order,
suffices for preservation of every live input. -/
theorem Separated.of_intervals (L : Layout) (hi : L.processors * L.stride ≤ L.ibase)
    (hh : L.processors * L.stride ≤ L.hbase)
    (disjoint : L.ibase + L.count ≤ L.hbase ∨ L.hbase + L.width ≤ L.ibase) : Separated L := by
  constructor
  · intro x hx y _ hy
    have := hy.2
    omega
  · intro x hx _ y _
    have := livePinAddress_lt L hx
    omega
  · intro x hx _ y _ _
    have := livePinAddress_lt L hx
    omega

/-- All physical slots of the substituted array are initialized, including the zero padding. -/
theorem preparedMemory_substitute (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) :
    preparedMemory L guess m k (L.ibase+x) =
      (if L.active x then Fin.ofNat _ (guess x).toNat else 0) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      by_cases h : L.active k <;> simp [nextMemory, h]
    · rw [nextMemory_other L _ _ k _ (by omega) (sep.scratch x (by omega) k (by omega))]
      exact ih (by omega) (by omega)

/-- Every active live-copy cell contains the original physical word of that position. -/
theorem preparedMemory_liveCopy (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) (ha : L.active x) :
    preparedMemory L guess m k (L.hbase+x) = m (livePinAddress L.teams L.literal L.link x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      simp only [nextMemory, ha, ite_true,
        Function.update_of_ne (Ne.symm (sep.scratch k (by omega) k (by omega) ha)),
        Function.update_self]
      exact preparedMemory_other L guess m k _
        (fun y hy => sep.inputI k (by omega) ha y (by omega))
        (fun y hy => sep.inputH k (by omega) ha y (by omega))
    · rw [nextMemory_other L _ _ k _ (Ne.symm (sep.scratch k (by omega) x (by omega) ha))
        (fun _ => by omega)]
      exact ih (by omega) (by omega)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionBit
section
/-! # Actual word reads and writes for each transmission bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Addressed update at the current offset within a destination interval. -/
def write (s : Bank w) (m : Memory w) (dest : Reg) (bit : Word w) : Memory w :=
  Function.update m (s dest + s 16).val bit

/-- One returning bit handler preserves all the per-range directory and loop registers. -/
def sameRange (s t : Bank w) : Prop := ∀ i : Reg, i.val ≤ 16 → t i = s i

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

/-- The local shared branch makes exactly one binary choice, and its two stores use the
same chosen word. This also handles coinciding destination addresses. -/
theorem localShared_runs (s : Bank w) (m : Memory w) (b : Bool) :
    let v := if b then s 1 else s 2
    ∃ es t, Runs pub macros localShared s m es t (write s (write s m 13 v) 14 v) ∧
      traceCost es = 6 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ sameRange s t := by
  let z := effect b s m localShared
  have run := effect_runs pub macros b s m localShared (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, localShared, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    cases b <;> simp [z, localShared, writeBit, Code.block, effect, h17, h19]

/-- A local delivery copies the real source bit at the current offset, and consumes no
private choices. -/
theorem localData_runs (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros localData s m es t (write s m 14 (m (s 12 + s 16).val)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [] ∧ sameRange s t := by
  let z := effect false s m localData
  have run := effect_runs pub macros false s m localData (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, localData, sourceBit, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simp [z, localData, sourceBit, writeBit, effect, h17, h19]

/-- Extract the native address computed by the read-only endpoint code. -/
def endpointNat (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : ℕ :=
  (endpoint peer).evalNat (readings pub) (readings m) (readings s) 48

/-- The recipient loads the actual physical word at the endpoint address and copies it
to the offset inside its own destination. -/
theorem receive_runs (peer dest : Reg) (hd : dest.val ≤ 16) (s : Bank w) (m : Memory w)
    (safe : (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros (receive peer dest) s m es t
        (write s m dest (m (endpointNat peer pub s m))) ∧
      traceCost es ≤ (endpoint peer).slots + 3 ∧ sameRange s t := by
  obtain ⟨es,a,ra,cost,values⟩ := (endpoint peer).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint peer).evalNat_protected _ _ _
      (lo := 30) (by rfl) i (by omega))
  have at48 : (a 48).val = endpointNat peer pub s m := congrFun values 48
  let tail : Code := .seq (.load 19 48) (writeBit dest)
  let z := effect false a m tail
  have rr := effect_runs pub macros false a m tail (by
    simp only [tail, writeBit, DiagonalResidueRAM.straight, Bool.true_and]; rfl)
  have hm : z.mem = write s m dest (m (endpointNat peer pub s m)) := by
    have hdest : dest ≠ 19 := by intro he; subst dest; omega
    simp only [z, tail, writeBit, effect, Function.update, BinaryOp.eval, write]
    simp [hdest, at48, low dest hd, low 16 (by decide)]
  refine ⟨es ++ z.trace,z.bank,hm ▸ Runs.seq ra rr,?_,?_⟩
  · rw [cost_append]
    exact Nat.add_le_add_right cost 3
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simpa [z, tail, writeBit, effect, h17, h19] using low i hi

/-- A remote data origin can return exactly when the link bit equals the word at the
actual source address. No write is made by the sender. -/
theorem send_runs_iff (s : Bank w) (m : Memory w)
    (safe : (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)) :
    (∃ es t, Runs pub macros send s m es t m) ↔
      m (s 12 + s 16).val = m (endpointNat 10 pub s m) := by
  obtain ⟨es,a,ra,_,values⟩ := (endpoint 10).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint 10).evalNat_protected _ _ _
      (lo := 30) (by decide) i (by omega))
  have at48 : (a 48).val = endpointNat 10 pub s m := congrFun values 48
  let l := Function.update a 20 (m (a 48).val)
  let f := effect false l m sourceBit
  have r₁ := Runs.load pub macros 20 48 a m
  have r₂ := effect_runs pub macros false l m sourceBit (by decide)
  have v₁ : f.bank 19 = m (s 12 + s 16).val := by
    simp [f,l,sourceBit,effect,BinaryOp.eval, low 12 (by decide),low 16 (by decide)]
  have v₂ : f.bank 20 = m (endpointNat 10 pub s m) := by simp [f,l,sourceBit,effect,at48]
  constructor
  · rintro ⟨_,_,h⟩
    suffices weak : ∀ {es t mt}, Runs pub macros send s m es t mt →
        m (s 12+s 16).val = m (endpointNat 10 pub s m) from weak h
    intro es t mt h
    change Runs _ _ (.seq (endpoint 10) (.seq (.load 20 48)
      (.seq sourceBit (.ifEq 19 20 .nop .reject)))) _ _ _ _ _ at h
    cases h with
    | atom hc => cases hc
    | seq raddr tail =>
      obtain ⟨_, rfl, rfl⟩ := ra.unique_of_deterministic (by decide) raddr
      cases tail with
      | atom hc => cases hc
      | seq rload tail =>
        obtain ⟨_, he, hm⟩ := r₁.unique_of_deterministic (by decide) rload
        rw [← he, ← hm] at tail
        change Runs _ _ (.seq sourceBit (.ifEq 19 20 .nop .reject)) l m _ _ _ at tail
        cases tail with
        | atom hc => cases hc
        | seq rsrc chk =>
          obtain ⟨_, hbank, hmem⟩ := r₂.unique_of_deterministic (by decide) rsrc
          rw [← hbank, ← hmem] at chk
          by_contra hd
          have hn : f.bank 19 ≠ f.bank 20 := by simpa only [v₁,v₂] using hd
          cases chk with
          | atom hc => cases hc
          | ifEq hr =>
            change Runs _ _ (if f.bank 19 = f.bank 20 then .nop else .reject) _ _ _ _ _ at hr
            rw [ite_eq_right hn] at hr
            cases hr with | atom hc => cases hc
  · intro h
    have same : f.bank 19 = f.bank 20 := v₁.trans (h.trans v₂.symm)
    have chk : Runs pub macros (.ifEq 19 20 .nop .reject) f.bank f.mem
        [tick w,tick w] f.bank f.mem :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    exact ⟨_,_,Runs.seq ra (.seq r₁ (.seq r₂ chk))⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0238
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingScan
section
/-! # Native zero checks on the unused suffix of a physical block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Inspect one physical word, reject a nonzero value, and advance the position. -/
def zeroScanBody : Code := .block [
  .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
  .binary .add 10 10 1]

/-- Inspect the interval from register 10 up to the bound in register 7. -/
def zeroScan : Code := .whileLt 10 7 zeroScanBody

/-- Literal memory address of one physical position of the specified partner. -/
def zeroScanAddr (pub : Arg → ℕ) (mem : ℕ → ℕ) (partner pos : ℕ) : ℕ :=
  physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
    (frameField pub mem 3) (frameField pub mem 4) partner pos

/-- Bounds needed for unsigned address computation throughout the scanned interval. -/
structure ZeroScanRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (partner start limit : ℕ) : Prop where
  /-- Address of the last frame word used by physical addressing. -/
  frame : pub 0 + 4 < 2 ^ w
  /-- Positive number of teams. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive width of the exterior field. -/
  linkPos : 0 < frameField pub mem 4
  /-- The scanned partner is distinct from the scanning team. -/
  distinct : partner ≠ frameField pub mem 0
  /-- The complete processor input stride fits. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2 ^ w
  /-- Each addressed input word lies within the word address space. -/
  address (j : ℕ) : start ≤ j → j < limit → zeroScanAddr pub mem partner j < 2 ^ w

private def protectedRegs {w : ℕ} (s t : Bank w) : Prop :=
  ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

/-- The scan returns at the limit and preserves every low register except the
cursor and the register receiving the loaded bit. -/
def ZeroScanResult {w : ℕ} (s t : Bank w) : Prop :=
  (t 10).val = (s 7).val ∧ ∀ i : Reg, i.val < 30 → i ≠ 10 → i ≠ 12 → t i = s i

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterFirst {a b : Code} {s m fs t mt} (first : Runs pub macros a s m fs t mt)
    (hd : a.deterministic = true) {es u mu} (all : Runs pub macros (.seq a b) s m es u mu) :
    ∃ gs, Runs pub macros b t mt gs u mu := by
  cases all with
  | atom h _ _ => cases h
  | seq left right =>
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic hd left
    exact ⟨_,right⟩

theorem requireEq_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  cases r with
  | atom h _ _ => cases h
  | ifEq h =>
    by_contra hn
    simp only [hn, ite_false] at h
    cases h with | atom h _ _ => cases h

private theorem zeroStep (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (start limit : ℕ) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (lo : start ≤ (s 10).val) (hi : (s 10).val < limit) (fit : limit < 2 ^ w)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val start limit) :
    let addr := zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val
    ∃ t, (t 10).val = (s 10).val + 1 ∧ protectedRegs s t ∧
      ((m addr).val = 0 → ∃ es, Runs pub macros zeroScanBody s m es t m ∧
        traceCost es ≤ zeroScanBody.slots) ∧
      ∀ es u mu, Runs pub macros zeroScanBody s m es u mu →
        u = t ∧ mu = m ∧ (m addr).val = 0 := by
  dsimp only
  let a := Function.update s (30 : Reg) (s 11)
  let b := Function.update a (31 : Reg) (a 10)
  have ca : Runs pub macros (.copy 30 11) s m [tick w] a m := .localStep m rfl rfl
  have cb : Runs pub macros (.copy 31 10) a m [tick w] b m := .localStep m rfl rfl
  have left : (b 30).val = (s 11).val := by simp (config := { decide := true }) [a,b]
  have right : (b 31).val = (s 10).val := by simp (config := { decide := true }) [a,b]
  have safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    refine physicalAddress_safe _ _ _ room.frame room.teamsPos room.linkPos ?_ room.stride ?_
    · simpa only [readings, left] using room.distinct
    · simpa only [readings, left, right, zeroScanAddr] using room.address _ lo hi
  obtain ⟨es,u,ru,cu,au,pu,_⟩ := physicalAddress_run pub macros m b safe
  rw [left,right] at au
  change (u 48).val = zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val at au
  have low (i : Reg) (h : i.val < 30) : u i = s i := by
    rw [pu _ h]
    have h₃₀ : i ≠ 30 := by rintro rfl; exact (by decide : ¬ (30 : Reg).val < 30) h
    have h₃₁ : i ≠ 31 := by rintro rfl; exact (by decide : ¬ (31 : Reg).val < 30) h
    simp [b,a,h₃₀,h₃₁]
  let l := Function.update u (12 : Reg) (m (u 48).val)
  have rl := Runs.load pub macros 12 48 u m
  have lowL (i : Reg) (h : i.val < 30) (h' : i ≠ 12) : l i = s i := by
    simpa only [l, Function.update_of_ne h'] using low i h
  have l₀ := lowL 0 (by decide) (by decide)
  have l₁ := lowL 1 (by decide) (by decide)
  have l₁₀ := lowL 10 (by decide) (by decide)
  let inc : Code := .binary .add 10 10 1
  have safeInc : inc.safeReadOnly w (readings pub) (readings m) (readings l) := by
    change (l 10).val + (l 1).val < 2 ^ w
    rw [l₁₀,l₁,h₁]
    omega
  obtain ⟨ts,t,rt,ct,ht⟩ := inc.runReadOnly pub macros m l safeInc
  have check : l 12 = l 0 ↔ (m (zeroScanAddr (readings pub) (readings m)
      (s 11).val (s 10).val)).val = 0 := by
    rw [l₀, ← Fin.val_inj, h₀, show l 12 = m (u 48).val by simp [l], au]
  have toc : (t 10).val = (s 10).val + 1 := by
    simpa [inc, Code.evalNat, readings, addressOp, l₁₀, l₁, h₁] using congrFun ht 10
  have kept : protectedRegs s t := by
    intro i hi h₁₀ h₁₂
    apply Fin.ext
    simpa only [inc, Code.evalNat, Function.update_of_ne h₁₀, readings, lowL i hi h₁₂]
      using congrFun ht i
  have execute (zero : (m (zeroScanAddr (readings pub) (readings m) (s 11).val (s 10).val)).val = 0) :
      ∃ gs, Runs pub macros zeroScanBody s m gs t m ∧ traceCost gs ≤ zeroScanBody.slots := by
    have nop : Runs pub macros .nop l m [tick w] l m := .localStep m rfl rfl
    have cmp : Runs pub macros (requireEq 12 0) l m [tick w,tick w] l m :=
      .ifEq (by simpa only [check.mpr zero, ite_true] using nop)
    refine ⟨_, ca.seq (cb.seq (ru.seq (rl.seq (cmp.seq rt)))), ?_⟩
    simp only [zeroScanBody, Code.block, Code.slots, requireEq] at *
    simp only [traceCost, VPVNP.RAMBuckets.cost_append, VPVNP.RAMBuckets.cost, tick,
      TeamTranscript.Action.extra] at *
    change traceCost es ≤ physicalAddress.slots at cu
    change traceCost ts ≤ 1 at ct
    change 1 + (1 + (traceCost es + (1 + (2 + traceCost ts)))) ≤ 1 + (1 + (physicalAddress.slots + (1 + ((1+1+1)+1))))
    omega
  refine ⟨t,toc,kept,execute,?_⟩
  intro fs z mz r
  obtain ⟨_,r₁⟩ := afterFirst ca rfl r
  obtain ⟨_,r₂⟩ := afterFirst cb rfl r₁
  obtain ⟨_,r₃⟩ := afterFirst ru (by decide) r₂
  obtain ⟨_,r₄⟩ := afterFirst rl rfl r₃
  have he : l 12 = l 0 := by
    cases r₄ with
    | atom ha _ _ => cases ha
    | seq first _ => exact requireEq_return first
  obtain ⟨gs,rg,_⟩ := execute (check.mp he)
  exact ⟨(r.unique_of_deterministic (by decide) rg).2.1,
    (r.unique_of_deterministic (by decide) rg).2.2, check.mp he⟩

private def zeroRange {w : ℕ} (pub : Arg → Word w) (m : Memory w) (s : Bank w) : Prop :=
  ∀ j, (s 10).val ≤ j → j < (s 7).val →
    (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0

private theorem scanPaths (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1)
    (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val) :
    (zeroRange pub m s → ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t) ∧
    ∀ es t mt, Runs pub macros zeroScan s m es t mt →
      mt = m ∧ ZeroScanResult s t ∧ zeroRange pub m s := by
  by_cases guard : (s 10).val < (s 7).val
  · obtain ⟨u,cursor,keep,forward,backward⟩ :=
      zeroStep pub macros m s (s 10).val (s 7).val h₀ h₁ le_rfl guard (s 7).isLt room
    have boundReg := keep 7 (by decide) (by decide) (by decide)
    have partner := keep 11 (by decide) (by decide) (by decide)
    have nextBound : (u 10).val ≤ (u 7).val := by rw [cursor,boundReg]; exact guard
    have nextRoom : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [partner,boundReg]
      exact {room with address := fun j hj hk => room.address j (by omega) hk}
    have z := congrArg Fin.val (keep 0 (by decide) (by decide) (by decide))
    have o := congrArg Fin.val (keep 1 (by decide) (by decide) (by decide))
    obtain ⟨nextYes,nextSound⟩ := scanPaths pub macros m u (z.trans h₀) (o.trans h₁) nextBound nextRoom
    have post (t : Bank w) (res : ZeroScanResult u t) : ZeroScanResult s t :=
      ⟨res.1.trans (congrArg Fin.val boundReg),
        fun i hi h₁₀ h₁₂ => (res.2 i hi h₁₀ h₁₂).trans (keep i hi h₁₀ h₁₂)⟩
    constructor
    · intro allZero
      obtain ⟨es,re,ce⟩ := forward (allZero _ le_rfl guard)
      have tailZero : zeroRange pub m u := by
        intro j hj hk
        rw [partner]
        rw [boundReg] at hk
        exact allZero j (by omega) hk
      obtain ⟨fs,t,rf,cf,ht⟩ := nextYes tailZero
      refine ⟨_,t,Runs.whileStep guard re rf,?_,post t ht⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      rw [boundReg,cursor] at cf
      have len : (s 7).val - (s 10).val = ((s 7).val - ((s 10).val + 1)) + 1 := by omega
      rw [len, Nat.add_mul, one_mul]
      omega
    · intro es t mt r
      cases r with
      | atom h _ _ => cases h
      | whileDone hg => exact (hg guard).elim
      | whileStep _ first tail =>
        obtain ⟨rfl,rfl,zero⟩ := backward _ _ _ first
        obtain ⟨mem,res,rem⟩ := nextSound _ _ _ tail
        refine ⟨mem,post _ res,?_⟩
        intro j hj hk
        rcases eq_or_lt_of_le hj with h | h
        · simpa only [← h] using zero
        · have hz := rem j (by omega) (boundReg.symm ▸ hk)
          simpa only [partner] using hz
  · have same : (s 10).val = (s 7).val := by omega
    have ret : Runs pub macros zeroScan s m [tick w] s m := Runs.whileDone guard
    have cost : traceCost [tick w] ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 := by
      rw [same,Nat.sub_self,zero_mul,zero_add]
      exact le_rfl
    have result : ZeroScanResult s s := ⟨same,fun _ _ _ _ => rfl⟩
    constructor
    · exact fun _ => ⟨_,s,ret,cost,result⟩
    · intro es t mt r
      obtain ⟨_,rfl,rfl⟩ := ret.unique_of_deterministic (by decide) r
      exact ⟨rfl,result,fun j hj hk => by omega⟩
termination_by (s 7).val - (s 10).val
decreasing_by rw [boundReg,cursor]; omega

/-- If every position in the unused interval is zero, the scan returns after
one guard tick and at most one body plus a guard tick per physical position. -/
theorem zeroScan_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    (zero : ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0) :
    ∃ es t, Runs pub macros zeroScan s m es t m ∧
      traceCost es ≤ ((s 7).val - (s 10).val) * (zeroScanBody.slots + 1) + 1 ∧ ZeroScanResult s t :=
  (scanPaths pub macros m s h₀ h₁ bounds room).1 zero

/-- Every normal return of the actual signed assembly certifies zero at all
positions in the scanned interval and returns with the original memory. -/
theorem zeroScan_sound (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (h₀ : (s 0).val = 0) (h₁ : (s 1).val = 1) (bounds : (s 10).val ≤ (s 7).val)
    (room : ZeroScanRoom w (readings pub) (readings m) (s 11).val (s 10).val (s 7).val)
    {es t mt} (run : Runs pub macros zeroScan s m es t mt) :
    mt = m ∧ ZeroScanResult s t ∧ ∀ j, (s 10).val ≤ j → j < (s 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (s 11).val j)).val = 0 :=
  (scanPaths pub macros m s h₀ h₁ bounds room).2 es t mt run

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingCommon
section
/-! # Memory conditions for incident padding and unit-branch scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Registers held across the scan of incident partner blocks. -/
def partnerInv {w : ℕ} (f : BroadcastFrame) (base : ℕ) (s : Bank w) : Prop :=
  f.Stable (readings s) ∧ (s 19).val = base

/-- First padding position, computed from both oriented loads at the actual table base. -/
def BroadcastFrame.paddingFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (base i : ℕ) : ℕ :=
  f.header + mem (pairIndex base f.teams f.team i) + mem (pairIndex base f.teams i f.team)

/-- All physical words in the suffix of the designated partner block are zero. -/
def BroadcastFrame.ZeroFrom (f : BroadcastFrame) (mem : ℕ → ℕ) (start i : ℕ) : Prop :=
  ∀ j, start ≤ j → j < f.capacity → mem (f.addr i j) = 0

/-- Preserving the header and table-base registers preserves the invariant. -/
theorem partnerInv_of_preserves {w : ℕ} {f : BroadcastFrame} {base : ℕ} {s t : Bank w}
    (h : partnerInv f base s) (pres : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 ∨ i = 19 →
      (t i).val = (s i).val) : partnerInv f base t := by
  rcases h with ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩,h19⟩
  exact ⟨⟨(pres 0 (by decide)).trans h0, (pres 1 (by decide)).trans h1,
    (pres 2 (by decide)).trans h2,(pres 3 (by decide)).trans h3,
    (pres 4 (by decide)).trans h4,(pres 5 (by decide)).trans h5,
    (pres 6 (by decide)).trans h6,(pres 7 (by decide)).trans h7,
    (pres 8 (by decide)).trans h8,(pres 9 (by decide)).trans h9,
    (pres 14 (by decide)).trans h14⟩,(pres 19 (by decide)).trans h19⟩

/-- Changing the partner register preserves the loaded header and table data. -/
theorem partnerRegs {w : ℕ} (f : BroadcastFrame) (base : ℕ) :
    PartnerRegs f.teams f.team (partnerInv (w := w) f base) where
  values s h := ⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩
  counter s h v := partnerInv_of_preserves h fun i hi => by
    have hn : i ≠ 11 := by rintro rfl; rcases hi with hi | hi | hi <;> norm_num at hi
    rw [Function.update_of_ne hn]

/-- A scan uses the same input addresses as the initialized broadcast frame. -/
theorem scanAddr_eq {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (i j : ℕ) : zeroScanAddr pub mem i j = f.addr i j := by
  rcases image with ⟨h0,h1,_,h3,h4,_,_⟩
  simp only [zeroScanAddr,BroadcastFrame.addr,h0,h1,h3,h4]

/-- The fitted allocation bounds all scratch operands and physical input addresses
throughout one suffix scan, for every incident partner. -/
theorem scanRoom {w : ℕ} {f : BroadcastFrame} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (image : f.At pub mem) (fit : f.Fits w (pub 0)) {i : ℕ}
    (hi : i < f.teams) (hne : i ≠ f.team) (start : ℕ) :
    ZeroScanRoom w pub mem i start f.capacity := by
  have img := image
  rcases img with ⟨h0,h1,_,h3,h4,_,_⟩
  have hpow : pub 0+4 < 2^w := by have := fit.frame; have := fit.out; omega
  have hstride : f.stride ≤ f.processors*f.stride := Nat.le_mul_of_pos_left _ fit.procs
  constructor
  · exact hpow
  · rw [h1]; have := fit.three; omega
  · rw [h4]; exact fit.width
  · rw [h0]; exact hne
  · rw [h3,h1,h4]
    change f.stride < _
    have := fit.input
    omega
  · intro j _ hj
    rw [scanAddr_eq image]
    exact (f.addr_lt_input fit hi hne hj).trans_le (fit.input.trans (by omega))

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingPartner
section
/-! # Checking the padding on one physical incident block

The non-self branch uses the two leg-total addresses in the initialized frame.
After both reads it scans the remaining interval through the native memory-load opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The literal non-self branch of the partner loop in `checkPadding`. -/
def paddingPartner : Code := .block (paddingStartSteps ++ [zeroScan])

private theorem paddingPartner_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} : Runs pub macros paddingPartner s m es t mt ↔
      Runs pub macros (.seq paddingStartBlock zeroScan) s m es t mt :=
  Runs.block_append_iff (a := paddingStartSteps) (b := [zeroScan])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem scan_keeps {w : ℕ} {s t : Bank w} {f : BroadcastFrame} {base : ℕ}
    (inv : partnerInv f base s) (result : ZeroScanResult s t) :
    partnerInv f base t ∧ t 11 = s 11 := by
  refine ⟨partnerInv_of_preserves inv fun j hj => congrArg Fin.val (result.2 j ?_ ?_ ?_),
    result.2 11 (by decide) (by decide) (by decide)⟩
  · rcases hj with low | rfl | rfl
    · omega
    · decide
    · decide
  all_goals rintro rfl; revert hj; decide

/-- A normal native return of the padding branch is equivalent to all words in
the unoccupied suffix being zero. The time bound charges every probe and loop test. -/
theorem paddingPartner_check {w : ℕ} (f : BroadcastFrame) (base : ℕ)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (pairs : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (space : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    PartnerCheck pub macros m f.teams f.team
      (paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1) paddingPartner
      (partnerInv f base) (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  let ok := fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i
  let cost := paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
  have both (i : ℕ) (hi : i < f.teams) (hn : i ≠ f.team) (s : Bank w)
      (inv : partnerInv f base s) (partner : (s 11).val = i) :
      (ok i → ∃ es t, Runs pub macros paddingPartner s m es t m ∧ traceCost es ≤ cost ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros paddingPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ ok i) := by
    have fields := inv
    obtain ⟨⟨_,_,team,teams,_,_,head,cap,_,_,_⟩,baseReg⟩ := fields
    have tableBase : readings s 19 = base := baseReg
    have partner' : readings s 11 = i := partner
    have offset : paddingOffset (readings m) (readings s) = f.paddingFrom (readings m) base i := by
      simp only [paddingOffset, BroadcastFrame.paddingFrom, head, tableBase, teams, team, partner']
    obtain ⟨forward,reverse⟩ := pairs i hi hn
    have safe := paddingStart_safe (readings pub) (readings m) (readings s)
      (by simpa only [tableBase,teams,team,partner'] using forward)
      (by simpa only [tableBase,teams,team,partner'] using reverse)
      (by simpa only [offset,cap] using space i hi hn) (s 7).isLt
    obtain ⟨fs,u,first,cost₁,value⟩ := paddingStartBlock.runReadOnly pub macros m s safe
    have preserve (j : Reg) (h₁ : j ≠ 10) (h₂ : j ≠ 13) (h₃ : j ≠ 16)
        (h₄ : j ≠ 17) (h₅ : j ≠ 18) : u j = s j :=
      Fin.ext ((congrFun value j).trans (paddingStart_preserves _ _ _ j h₁ h₂ h₃ h₄ h₅))
    have mid : partnerInv f base u := by
      apply partnerInv_of_preserves inv
      intro j hj
      apply congrArg Fin.val (preserve j ?_ ?_ ?_ ?_ ?_)
      all_goals rintro rfl; revert hj; decide
    have p₁₁ := preserve 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have u₁₁ : (u 11).val = i := p₁₁ ▸ partner
    have u₇ : (u 7).val = f.capacity :=
      (congrArg Fin.val (preserve 7 (by decide) (by decide) (by decide) (by decide) (by decide))).trans cap
    have u₁₀ : (u 10).val = f.paddingFrom (readings m) base i :=
      (congrFun value 10).trans ((paddingStart_cursor _ _ _).trans offset)
    have bounds : (u 10).val ≤ (u 7).val := by simpa only [u₁₀,u₇] using space i hi hn
    have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [u₁₁,u₇]
      exact scanRoom image fit hi hn _
    have zeros : ok i ↔ ∀ j, (u 10).val ≤ j → j < (u 7).val →
        (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0 := by
      simp only [ok, BroadcastFrame.ZeroFrom, readings, u₁₁, u₁₀, u₇, scanAddr_eq image]
    constructor
    · intro good
      obtain ⟨gs,t,second,cost₂,result⟩ := zeroScan_run pub macros m u mid.1.1 mid.1.2.1
        bounds room (zeros.mp good)
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      refine ⟨_,t,paddingPartner_iff.mpr (first.seq second),?_,post,p₁₁'.trans p₁₁⟩
      rw [u₇] at cost₂
      have bound := Nat.mul_le_mul_right (zeroScanBody.slots + 1) (Nat.sub_le f.capacity (u 10).val)
      change traceCost (fs ++ gs) ≤ paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
      rw [traceCost, VPVNP.RAMBuckets.cost_append]
      change traceCost fs + traceCost gs ≤ _
      omega
    · intro es t mt run
      obtain ⟨v,mv,_,_,_,init,tail⟩ := Runs.seq_iff.mp (paddingPartner_iff.mp run)
      obtain ⟨_,hu,hm⟩ := first.unique_of_deterministic (by decide) init
      rw [← hu, ← hm] at tail
      obtain ⟨memory,result,good⟩ := zeroScan_sound pub macros m u mid.1.1 mid.1.2.1 bounds room tail
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      exact ⟨memory,post,p₁₁'.trans p₁₁,zeros.mpr good⟩
  exact ⟨fun i hi hn s inv h => (both i hi hn s inv h).1,
    fun i hi hn s inv h => (both i hi hn s inv h).2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingTicks
section
/-! # Linear time for all incident zero scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Guard and setup ticks for the outer loop and one complete physical scan per partner. -/
def BroadcastFrame.linkCheckTicks (f : BroadcastFrame) (setup extra : ℕ) : ℕ :=
  setup + f.teams * (extra + f.capacity * (zeroScanBody.slots + 1) + 5) + 1

/-- All partner scans together take time linear in the local physical input
length and the number of teams. The estimate charges even the skipped self block. -/
theorem BroadcastFrame.linkCheckTicks_le (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (setup extra : ℕ) :
    f.linkCheckTicks setup extra ≤ (setup + extra + 2 * (zeroScanBody.slots + 1) + 6) *
      (f.processors * f.stride + f.teams + 1) := by
  let input := f.processors * f.stride
  let length := input + f.teams + 1
  let tickCost := zeroScanBody.slots + 1
  have partners : f.teams ≤ 2 * (f.teams - 1) := by have := fit.three; omega
  have exterior : (f.teams - 1) * f.link ≤ f.stride := Nat.le_add_left ..
  have capacity : f.teams * f.capacity ≤ 2 * input := by
    calc
      _ ≤ (2 * (f.teams - 1)) * f.capacity := Nat.mul_le_mul_right _ partners
      _ = 2 * (f.processors * ((f.teams - 1) * f.link)) := by unfold capacity; ring
      _ ≤ 2 * input := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ exterior)
  have one : setup + 1 ≤ (setup + 1) * length :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have perTeam : (extra + 5) * f.teams ≤ (extra + 5) * length :=
    Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  have scan : (f.teams * f.capacity) * tickCost ≤ (2 * tickCost) * length := by
    calc
      _ ≤ (2 * input) * tickCost := Nat.mul_le_mul_right _ capacity
      _ = (2 * tickCost) * input := by ring
      _ ≤ (2 * tickCost) * length := Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  calc
    f.linkCheckTicks setup extra =
        (setup + 1) + (extra + 5) * f.teams + (f.teams * f.capacity) * tickCost := by
      unfold linkCheckTicks
      dsimp only [tickCost]
      ring
    _ ≤ (setup + 1) * length + (extra + 5) * length + (2 * tickCost) * length :=
      Nat.add_le_add (Nat.add_le_add one perTeam) scan
    _ = _ := by change _ = (setup + extra + 2 * tickCost + 6) * length; ring

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAUnitPartner
section
/-! # Checking a complete zero block on the unit branch

The cursor is copied from the persistent zero register, so the scan includes
the first physical position as well as the entire remaining block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Initialize the position to zero and scan every physical word of this partner. -/
def unitPartner : Code := .seq (.copy 10 0) zeroScan

/-- The unit-branch check returns precisely on all-zero incident blocks, preserves
the setup registers and costs at most one cursor copy and one complete scan. -/
theorem unitPartner_check {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (base : ℕ)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (1 + f.capacity * (zeroScanBody.slots + 1) + 1)
      unitPartner (partnerInv f base) (f.ZeroFrom (readings m) 0) := by
  suffices paths : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w,
      partnerInv f base s → (s 11).val = i →
      (f.ZeroFrom (readings m) 0 i → ∃ es t, Runs pub macros unitPartner s m es t m ∧
        traceCost es ≤ 1 + f.capacity * (zeroScanBody.slots + 1) + 1 ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros unitPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ f.ZeroFrom (readings m) 0 i) from
    ⟨fun i hi hd s hs h11 => (paths i hi hd s hs h11).1,
     fun i hi hd s hs h11 => (paths i hi hd s hs h11).2⟩
  intro i hi hd s hs h11
  let u := Function.update s (10 : Reg) (s 0)
  have copy : Runs pub macros (.copy 10 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have inv : partnerInv f base u := partnerInv_of_preserves hs fun k hk => by
    have hne : k ≠ 10 := by
      rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    simp only [u, Function.update_of_ne hne]
  have start : (u 10).val = 0 := by simpa only [u, Function.update_self, readings] using hs.1.1
  have limit : (u 7).val = f.capacity := inv.1.2.2.2.2.2.2.2.1
  have partner : u 11 = s 11 := Function.update_of_ne (by decide) ..
  have index : (u 11).val = i := (congrArg Fin.val partner).trans h11
  have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
    rw [index, start, limit]
    exact scanRoom image fit hi hd 0
  have bounds : (u 10).val ≤ (u 7).val := start ▸ Nat.zero_le _
  have good : (∀ j, (u 10).val ≤ j → j < (u 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0) ↔
      f.ZeroFrom (readings m) 0 i := by
    simp only [start, limit, index, scanAddr_eq image, BroadcastFrame.ZeroFrom, readings]
  have post {t : Bank w} (hr : ZeroScanResult u t) : partnerInv f base t ∧ t 11 = s 11 := by
    refine ⟨partnerInv_of_preserves inv fun k hk => congrArg Fin.val (hr.2 k ?_ ?_ ?_),
      (hr.2 11 (by decide) (by decide) (by decide)).trans partner⟩
    · rcases hk with hk | rfl | rfl
      · omega
      · decide
      · decide
    · rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    · rintro rfl
      exact (by decide : ¬ ((12 : Reg).val ≤ 9 ∨ (12 : Reg) = 14 ∨ (12 : Reg) = 19)) hk
  constructor
  · intro hz
    obtain ⟨es, t, run, cost, res⟩ :=
      zeroScan_run pub macros m u inv.1.1 inv.1.2.1 bounds room (good.mpr hz)
    refine ⟨_, t, copy.seq run, ?_, post res⟩
    change 1 + traceCost es ≤ _
    rw [start, limit, Nat.sub_zero] at cost
    omega
  · intro es t mt run
    obtain ⟨v, mv, _, _, _, init, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, hv, hm⟩ := init.unique_of_deterministic rfl copy
    subst v
    subst mv
    obtain ⟨mem, res, hz⟩ := zeroScan_sound pub macros m u inv.1.1 inv.1.2.1 bounds room tail
    exact ⟨mem, (post res).1, (post res).2, good.mp hz⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingProof
section
/-! # Execution of the physical unit-link and padding checks

The complete physical input of each incident block is checked on the unit branch. On the
evaluation branch the loop starts after the prefix and both oriented scheduled leg loads.
Every returning execution reads zero at each required address, leaves memory unchanged, and
fits the native tick allowance. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Native completeness and soundness of a read-only physical link check. -/
structure NativeLinkCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (budget : ℕ) (condition : Prop) : Prop where
  /-- A valid physical image returns with unchanged memory within the tick bound. -/
  complete : condition → ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ budget
  /-- Every returning trace validates the image and preserves memory. -/
  sound : ∀ {es t mt}, Runs pub macros c s m es t mt → mt = m ∧ condition

/-- At the assembled program's actual accepting continuation, a physical check
accepts precisely the images satisfying the declared condition. -/
theorem NativeLinkCheck.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (fallThrough : c.withoutAccept = true) :
    (∃ bits es, TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) ↔ condition := by
  constructor
  · rintro ⟨bits,es,he⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs fallThrough).mp he
    exact (h.sound hr).2
  · intro hc
    obtain ⟨es,t,r,_⟩ := h.complete hc
    exact ⟨_,es,r.execute⟩

/-- All returning traces of the deterministic physical check obey the computed time bound. -/
theorem NativeLinkCheck.cost {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (det : c.deterministic = true) {es t mt} (run : Runs pub macros c s m es t mt) :
    traceCost es ≤ budget := by
  obtain ⟨fs,u,r,hr⟩ := h.complete (h.sound run).2
  rw [(run.unique_of_deterministic det r).1]
  exact hr

private theorem checkAll {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
    (f : BroadcastFrame) (start : List Code) (hne : start ≠ []) (s : Bank w) (base extra : ℕ)
    (c : Code) (ok : ℕ → Prop) (det : (Code.block start).deterministic = true)
    (setup : ∃ es t, Runs pub macros (.block start) s m es t m ∧
      traceCost es ≤ (Code.block start).slots ∧ partnerInv f base t ∧ (t 11).val = 0)
    (check : PartnerCheck pub macros m f.teams f.team (extra+f.capacity*(zeroScanBody.slots+1)+1)
      c (partnerInv f base) ok) :
    NativeLinkCheck pub macros (.block (start ++ [partnerLoop c])) s m
      (f.linkCheckTicks (Code.block start).slots extra) (∀ i < f.teams, i ≠ f.team → ok i) := by
  obtain ⟨hs,t,init,hc,hinv,hzero⟩ := setup
  have split {es z mz} :
      Runs pub macros (.block (start ++ [partnerLoop c])) s m es z mz ↔
      Runs pub macros (.seq (.block start) (partnerLoop c)) s m es z mz :=
    Runs.block_append_iff hne (by simp)
  constructor
  · intro good
    obtain ⟨fs,z,rl,hl,_,_⟩ := partnerLoop_complete (partnerRegs f base) check good t hinv
      (by rw [hzero]; exact Nat.zero_le _)
    rw [hzero, Nat.sub_zero] at hl
    refine ⟨_,z,split.mpr (init.seq rl),?_⟩
    rw [show traceCost (hs ++ fs) = traceCost hs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    unfold BroadcastFrame.linkCheckTicks
    change traceCost fs ≤ f.teams * (extra + f.capacity * (zeroScanBody.slots+1) + 5) + 1 at hl
    omega
  · intro es z mz r
    obtain ⟨v,mv,gs,fs,_,head,tail⟩ := Runs.seq_iff.mp (split.mp r)
    obtain ⟨_,ht,hm⟩ := head.unique_of_deterministic det init
    subst v
    subst mv
    obtain ⟨hm,_,_,ha⟩ := partnerLoop_sound (partnerRegs f base) check hinv hzero tail
    exact ⟨hm,ha⟩

private theorem initCounter {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (m : Memory w) (base : ℕ) (s : Bank w) (h : partnerInv f base s) :
    ∃ t, Runs pub macros (.copy 11 0) s m [tick w] t m ∧ partnerInv f base t ∧ (t 11).val = 0 := by
  refine ⟨_,Runs.localStep m rfl rfl,(partnerRegs f base).counter s h (s 0),?_⟩
  simp only [Function.update_self]
  exact h.1.1

/-- On the unit branch, the exact instruction fragment checks every word in every incident
block, with a common time bound linear in the physical exterior and number of partners. -/
theorem unitLinks_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) :
    NativeLinkCheck pub macros unitLinks s m (f.linkCheckTicks (headerSetup.slots+1) 1)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  let base := (t 19).val
  obtain ⟨z,rc,hv,h0⟩ := initCounter (pub := pub) (macros := macros) f m base t ⟨st,rfl⟩
  apply checkAll f [headerSetup,.copy 11 0] (by decide) s base 1 unitPartner
    (f.ZeroFrom (readings m) 0) (by decide) _ (unitPartner_check f pub macros m base image fit)
  refine ⟨_,z,init.seq rc,?_,hv,h0⟩
  rw [show traceCost (es ++ [tick w]) = traceCost es + 1 from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add_right hi 1

/-- At the evaluation branch's padding pass, register 19 contains the base of the two-way
load table, as read from field 18. All low header registers survive that read. -/
private theorem loadPaddingBase (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hs : f.Stable (readings s)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros (readFrame 19 62 63 18) s m es t m ∧
      traceCost es ≤ (readFrame 19 62 63 18).slots ∧
      partnerInv f (frameField (readings pub) (readings m) 18) t := by
  have haddr : readings pub 0+18 < 2^w := by
    change (pub 0).val+18 < _
    have := fit.frame
    have := fit.out
    omega
  have safe : (readFrame 19 62 63 18).safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
    omega
  obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
  rw [readFrameFixed] at he
  refine ⟨es,t,r,hc,?_,?_⟩
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩
    simp (config := {decide := true}) [BroadcastFrame.Stable,he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14]
  · change readings t 19 = _
    simp [he]

/-- The physical padding checker accepts exactly the zero suffixes after the common
header and the two actual table loads at every incident partner. -/
theorem checkPadding_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (base : ℕ) (field : frameField (readings pub) (readings m) 18 = base)
    (room : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (widths : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  obtain ⟨fs,v,read,hr,hv⟩ := loadPaddingBase f pub macros t m st fit
  rw [field] at hv
  obtain ⟨z,rc,hz,h0⟩ := initCounter (pub := pub) (macros := macros) f m base v hv
  have h := checkAll f [headerSetup, readFrame 19 62 63 18, .copy 11 0] (by decide) s base
    paddingStartBlock.slots paddingPartner
    (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) (by decide) ?_
    (paddingPartner_check f base pub macros m image fit room widths)
  · exact h
  · refine ⟨_,z,init.seq (read.seq rc),?_,hz,h0⟩
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ headerSetup.slots + ((readFrame 19 62 63 18).slots+1)
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
section
/-! # The zero suffix after both scheduled legs

The native suffix starts after the oriented leg loads of the round-robin allocation. Equation
(7.2) bounds the total length of all scans using just the exterior budget of the current team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Sum of the common header and the two round-robin leg lengths in this physical block. -/
def BroadcastFrame.usedPrefix (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (width : Fin f.teams → Fin f.teams → ℕ) (v : Fin f.teams) : ℕ :=
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  f.header + Routing.legLoad fit.three width u v + Routing.legLoad fit.three width v u

private theorem pairIndex_lt {u v R base w : ℕ} (hu : u < R) (hv : v < R)
    (fit : base+R^2 ≤ 2^w) : pairIndex base R u v < 2^w := by
  have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  unfold pairIndex
  rw [pow_two] at fit
  omega

/-- The table-driven padding start is the ordinary load formula when the prefix table
contains the round-robin schedule of the public transmission list. -/
theorem BroadcastFrame.paddingFrom_eq_usedPrefix {w b : ℕ} (f : BroadcastFrame) (fit : f.Fits w b)
    {width : Fin f.teams → Fin f.teams → ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (tab : AddressTables fit.three width pub mem) (v : Fin f.teams) :
    f.paddingFrom mem (frameField pub mem 18) v = f.usedPrefix fit width v := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  exact congrArg₂ (· + ·) (congrArg (f.header + ·) (tab.total u v)) (tab.total v u)

/-- Correctness of the actual padding instructions on the mathematical routing table:
every position after the header and both oriented legs is zero. -/
theorem checkPadding_schedule {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (width : Fin f.teams → Fin f.teams → ℕ)
    (tables : AddressTables fit.three width (readings pub) (readings m))
    (pairRoom : frameField (readings pub) (readings m) 18 + f.teams^2 ≤ 2^w)
    (allocated : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ v : Fin f.teams, v.val ≠ f.team → f.ZeroFrom (readings m) (f.usedPrefix fit width v) v) := by
  let base := frameField (readings pub) (readings m) 18
  have spec (v : Fin f.teams) : f.paddingFrom (readings m) base v = f.usedPrefix fit width v :=
    f.paddingFrom_eq_usedPrefix fit tables v
  have h := checkPadding_check f pub macros s m image fit base rfl
    (fun _ hi _ => ⟨pairIndex_lt fit.own hi pairRoom,pairIndex_lt hi fit.own pairRoom⟩)
    (fun i hi hne => (spec ⟨i,hi⟩).le.trans (allocated ⟨i,hi⟩ hne))
  constructor
  · intro valid
    exact h.complete fun i hi hne => (spec ⟨i,hi⟩).symm ▸ valid ⟨i,hi⟩ hne
  · intro es t mt run
    obtain ⟨hm,ho⟩ := h.sound run
    exact ⟨hm,fun v hne => spec v ▸ ho v v.isLt hne⟩

/-- With the actual rounded per-partner field width, the number of scan ticks is linear in
the exterior budget of (7.2) and the team count, independently of literal or pin lengths. -/
theorem BroadcastFrame.linkCheckTicks_le_exterior (f : BroadcastFrame) (ξ : ℝ) (n setup extra : ℕ)
    (hlink : f.link = TeamScales.link ξ f.teams n) :
    f.linkCheckTicks setup extra ≤ (setup+extra+(zeroScanBody.slots+1)+6) *
      (TeamScales.exterior ξ f.processors n + f.teams+1) := by
  let X := TeamScales.exterior ξ f.processors n
  let nbits := TeamScales.width n (1-ξ)
  let total := X+f.teams+1
  let perBit := zeroScanBody.slots+1
  have hcap : f.teams*f.capacity ≤ X := by
    change f.teams*(f.link*f.processors) ≤ f.processors*nbits
    have h := Nat.div_mul_le_self nbits f.teams
    change f.link = nbits/f.teams at hlink
    rw [hlink]
    calc
      _ = f.processors * (nbits/f.teams*f.teams) := by ring
      _ ≤ f.processors * nbits := Nat.mul_le_mul_left _ h
  have hsetup := Nat.le_mul_of_pos_right (setup+1) (Nat.zero_lt_succ (X+f.teams))
  have hteam : (extra+5)*f.teams ≤ (extra+5)*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  have hbits : perBit*(f.teams*f.capacity) ≤ perBit*total :=
    Nat.mul_le_mul_left _ (by dsimp [total]; omega)
  calc
    f.linkCheckTicks setup extra = (setup+1) + (extra+5)*f.teams + perBit*(f.teams*f.capacity) := by
      simp only [BroadcastFrame.linkCheckTicks,perBit]
      ring
    _ ≤ (setup+1)*total + (extra+5)*total + perBit*total :=
      Nat.add_le_add (Nat.add_le_add hsetup hteam) hbits
    _ = _ := by change _ = (setup+extra+perBit+6)*total; ring

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionLegRoom
section
/-! # Word-space bounds for the physical transmission legs

The offset and total tables give the exact rank in each oriented leg. Both
orientations, after the common header, fit in the physical link block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem rowMajor_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a*n+b < m*n := by
  calc
    a*n+b < (a+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- A routed hop on an incident physical link fits the triple and pair tables,
the assigned two-direction block, and the initialized processor address space.
The caller can be either the endpoint or its relay. -/
theorem hopLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w) {u v : Fin f.teams}
    (caller : f.team = u.val ∨ f.team = v.val) (distinct : u ≠ v)
    (block : f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (bit : Routing.Hop fit.three width u v) :
    LegRoom w pub mem u v bit.1 (bit.2.val / (f.teams-2)) := by
  obtain ⟨h0, h1, _, h3, h4, h5, _⟩ := im
  have hbase : pub 0 + 18 < 2^w := by have := fit.frame; have := fit.out; omega
  have hinput := fit.input
  have hstride : f.stride < 2^w :=
    (Nat.le_mul_of_pos_left _ fit.procs).trans_lt (by omega : f.processors*f.stride < 2^w)
  have hlink : f.link ≤ f.stride :=
    (Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)).trans
      (Nat.le_add_left ..)
  have hcap : f.capacity < 2^w := by
    rw [BroadcastFrame.capacity, Nat.mul_comm]
    exact (Nat.mul_le_mul_left f.processors hlink).trans_lt (by omega)
  have hteam : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  let partner := if f.team = u.val then v.val else u.val
  have hp : partner < f.teams := by unfold partner; split <;> exact Fin.isLt _
  have hd : partner ≠ f.team := by
    unfold partner
    rcases caller with h | h <;> simp [h, hteam, Ne.symm hteam]
  let pos := legPosition pub mem u v bit.1 (bit.2.val / (f.teams-2))
  have hpos : pos < f.capacity := by
    dsimp only [pos]
    rw [tab.legPosition_eq, h5]
    have hr := (Routing.legEquiv fit.three width u v bit).isLt
    split <;> omega
  have ht : (u.val*f.teams+v.val)*f.teams+bit.1.val < f.teams^3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      rowMajor_lt (rowMajor_lt u.isLt v.isLt) bit.1.isLt
  have hpidx : v.val*f.teams+u.val < f.teams^2 := by
    simpa only [pow_two] using rowMajor_lt v.isLt u.isLt
  refine ⟨hbase, by rw [h1]; have := fit.three; omega, h4 ▸ fit.width, ?_, ?_, ?_, ?_,
    hpos.trans hcap, ?_⟩
  · simpa only [h0] using hd
  · simpa only [h1, h3, h4, BroadcastFrame.stride] using hstride
  · simp only [tripleIndex, h1]
    omega
  · intro _
    simp only [pairIndex, h1]
    omega
  · have ha := f.addr_lt_input fit hp hd hpos
    simpa only [routedAddress, h0, h1, h3, h4, BroadcastFrame.addr, partner, pos] using
      ha.trans_le (hinput.trans (by omega : pub 0 ≤ 2^w))

/-- The endpoint's actual cyclic relay and floor quotient select an in-range
hop for every ordinal of its demand. -/
theorem endpointLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity)
    (peer : Fin f.teams) (hd : f.team ≠ peer.val) (j : ℕ)
    (hj : j < Routing.demand width ⟨f.team,fit.own⟩ peer) :
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  have ends : u ≠ peer := fun e => hd (congrArg Fin.val e)
  let v := Routing.relay fit.three ends j
  have relay_ne : v ≠ u := (Routing.relay_ne_endpoints fit.three ends j).1
  have bit : j ∈ Routing.pairBits fit.three u peer v (Routing.demand width u peer) := by
    simpa only [Routing.pairBits, dite_eq_left ends, Finset.mem_filter, Finset.mem_range, v, and_true] using hj
  let hop : Routing.Hop fit.three width u v := ⟨peer,⟨j,bit⟩⟩
  have room := hopLegRoom f im fit tab tripleFit pairFit (Or.inl rfl) relay_ne.symm
    (capacity v (fun e => relay_ne (Fin.ext e))) hop
  rw [im.1, im.2.1, endpointRelay_eq fit.three ends]
  exact room

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth
section
/-! # Native binary widths for the cube declaration header

The width of a field with `n` choices is the number of bits in `n - 1`.
The loop counts successive unsigned divisions by two, including when the
original input occupies the entire word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

def widthSetup : Code := .block [
  .constant 46 0, .constant 47 0, .constant 48 1, .constant 49 2,
  .ifLt 47 45 (.binary .sub 45 45 48) .nop]

def widthStep : Code := .seq (.binary .div 45 45 49) (.binary .add 46 46 48)

/-- Read the field cardinality from register 45 and return its ceiling binary
logarithm in register 46. Registers 47 through 49 hold zero, one and two. -/
def width : Code := .seq widthSetup (.whileLt 47 45 widthStep)

/-- The width calculation executes only ordinary deterministic instructions. -/
theorem width_deterministic : width.deterministic = true := by decide

private theorem atom_length {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt) (atomic : c.isAtom = true) :
    es.length = 1 := by
  cases run <;> first | rfl | cases atomic

private theorem setup_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthSetup s m es t mt) : traceCost es = 6 := by
  rw [run.deterministic_cost (by decide)]
  simp only [widthSetup, Code.block, Runs.seq_iff] at run
  rcases run with ⟨_, _, _, _, rfl, r₁, _, _, _, _, rfl, r₂, _, _, _, _, rfl, r₃,
    _, _, _, fs, rfl, r₄, guard⟩
  have tail : fs.length = 2 := by
    cases guard with
    | atom h _ _ => cases h
    | ifLt branch =>
      split at branch <;> simp [atom_length branch rfl]
  simp [atom_length r₁ rfl, atom_length r₂ rfl, atom_length r₃ rfl, atom_length r₄ rfl, tail]

private theorem step_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthStep s m es t mt) : traceCost es = 2 := by
  rw [run.deterministic_cost (by decide)]
  obtain ⟨_, _, _, _, rfl, halve, inc⟩ := Runs.seq_iff.mp run
  simp [atom_length halve rfl, atom_length inc rfl]

private theorem half_clog {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n + 1)]
  congr 2
  omega

private theorem width_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n k : ℕ) (s : Bank w) (m : Memory w)
    (hn : readings s 45 = n) (hk : readings s 46 = k)
    (hz : readings s 47 = 0) (ho : readings s 48 = 1) (ht : readings s 49 = 2)
    (fit : k + Nat.clog 2 (n + 1) < 2 ^ w) :
    ∃ es t, Runs pub macros (.whileLt 47 45 widthStep) s m es t m ∧
      traceCost es = 1 + 3 * Nat.clog 2 (n + 1) ∧
      readings t 46 = k + Nat.clog 2 (n + 1) := by
  by_cases pos : 0 < n
  · have halves := half_clog pos
    have inc : k + 1 < 2 ^ w := by omega
    have safe : widthStep.safeReadOnly w (readings pub) (readings m) (readings s) := by
      simp (config := {decide := true}) [widthStep, Code.safeReadOnly, Code.evalNat,
        addressOpFits, hk, ho, ht, inc]
    obtain ⟨es,t,r,_,eq⟩ := widthStep.runReadOnly pub macros m s safe
    have next (j : Reg) := congrFun eq j
    obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n / 2) (k + 1) t m
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hn, ht]
        using next 45)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hk, ho]
        using next 46)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, hz] using next 47)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ho] using next 48)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ht] using next 49)
      (by omega)
    have guard : s 47 < s 45 := show readings s 47 < readings s 45 by omega
    refine ⟨_,u,.whileStep guard r loop,?_,by omega⟩
    change 1 + traceCost (es ++ fs) = _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
      VPVNP.RAMBuckets.cost_append ..]
    rw [step_cost r, cl, halves]
    omega
  · have zero : n = 0 := by omega
    have guard : ¬ s 47 < s 45 := show ¬ readings s 47 < readings s 45 by omega
    exact ⟨_,s,.whileDone guard,by change 1 = _; simp [zero],by simp [zero,hk]⟩
termination_by n
decreasing_by omega

private theorem width_keeps (j : Reg) (hj : j.val < 45 ∨ 50 < j.val) : width.keeps j = true := by
  have ne (k : Reg) (h : 45 ≤ k.val ∧ k.val ≤ 50) : j ≠ k := by
    rintro rfl
    omega
  simp [width,widthSetup,widthStep,Code.block,Code.keeps,ne 45 (by decide),
    ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide)]

/-- The returned width and the exact trace cost of the deterministic calculation. -/
theorem width_exact {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    ∃ es t, Runs pub macros width s m es t m ∧
      traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) ∧
      readings t 46 = Nat.clog 2 (readings s 45) := by
  let n := readings s 45
  have safe : widthSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [widthSetup, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits]
    exact ⟨fun h => by simp [h] at hw, hw, fun h => h⟩
  obtain ⟨es,t,first,_,eq⟩ := widthSetup.runReadOnly pub macros m s safe
  have setup : readings t 45 = n - 1 ∧ readings t 46 = 0 ∧ readings t 47 = 0 ∧
      readings t 48 = 1 ∧ readings t 49 = 2 := by
    rw [eq]
    by_cases hp : 0 < readings s 45
    · simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,addressOp,hp]
    · have z : readings s 45 = 0 := by omega
      simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,z]
  obtain ⟨pred,zero,h47,h48,h49⟩ := setup
  have log : Nat.clog 2 ((n - 1) + 1) = Nat.clog 2 n := by cases n <;> simp
  have bound : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow (s 45).isLt.le
  obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n - 1) 0 t m pred zero h47 h48 h49
    (by rw [log, Nat.zero_add]; exact bound.trans_lt Nat.lt_two_pow_self)
  refine ⟨_, u, first.seq loop, ?_, by simpa [log,n] using ret⟩
  change traceCost (es ++ fs) = 7 + 3 * Nat.clog 2 n
  rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
    VPVNP.RAMBuckets.cost_append .., setup_cost first, cl, log]
  omega

/-- Four constants and a guarded decrement take six ticks, each halving takes
three ticks including the loop guard, and the final guard takes one tick. -/
theorem width_ticks {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (hw : 2 < 2 ^ w) (run : Runs pub macros width s m es t mt) :
    traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) := by
  obtain ⟨_, _, witness, cost, _⟩ := width_exact pub macros s m hw
  rw [(run.unique_of_deterministic width_deterministic witness).1, cost]

/-- The fixed machine computes the ceiling binary logarithm within a linear
number of ticks in the resulting field width. Its memory and the caller's
registers outside the reserved scratch interval retain their exact readings. -/
theorem width_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    BoundedRun pub macros width s m (12 + 4 * Nat.clog 2 (readings s 45))
      (fun z => z.reg 46 = Nat.clog 2 (readings s 45) ∧ z.mem = readings m ∧
        ∀ j : Reg, (j.val < 45 ∨ 50 < j.val) → z.reg j = readings s j) := by
  obtain ⟨es,t,run,cost,ret⟩ := width_exact pub macros s m hw
  refine ⟨es, t, m, run, by omega, ret, rfl, ?_⟩
  intro j hj
  exact congrArg Fin.val (run.keepsReg (width_keeps j hj))

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryModel
section
/-! # Numeric fields of the ordered label-pair directory

The cube rank uses digits in radix `d²` and the orientation uses the first
coordinate. The remaining comparison bits form the vertex ordinal. All label
digits are read least significant first.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Symbol at coordinate `i` of the packed product label. -/
def digit (d x i : ℕ) := x / d^i % d

/-- Rank of the increasing pair of symbols at one coordinate. -/
def pairDigit (d u v i : ℕ) := min (digit d u i) (digit d v i)*d + max (digit d u i) (digit d v i)

/-- One bit recording whether the source symbol is the larger symbol. -/
def flip (d u v i : ℕ) := (decide (digit d v i < digit d u i)).toNat

/-- Rank of the prefix of the sorted symbol pairs. -/
def cubeRank (d u v k : ℕ) := ∑ i ∈ range k, pairDigit d u v i * (d*d)^i

/-- Binary ordinal of the vertex on coordinates beyond the first. -/
def vertexNo (d u v k : ℕ) := ∑ i ∈ range k, if i=0 then 0 else flip d u v i*2^(i-1)

/-- Orientation of the nonempty prefix. -/
def orientation (d u v k : ℕ) := if k=0 then 0 else flip d u v 0

/-- The prefix is a packet precisely if its two labels differ at every scanned symbol. -/
def kind (d u v : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if digit d u i = digit d v i then 0 else kind d u v i

/-- The numeric kind discriminates full pairs from retained singletons. -/
theorem kind_one_iff (d u v k : ℕ) : kind d u v k = 1 ↔ ∀ i < k, digit d u i ≠ digit d v i := by
  induction k with
  | zero => simp [kind]
  | succ k ih => rw [kind, Nat.forall_lt_succ_right, ← ih]; split <;> simp_all

/-- Bank ordinal of block zero of this oriented packet. -/
def firstPacketIndex (d u v k blocks : ℕ) := (cubeRank d u v k*2 + orientation d u v k)*blocks

/-- The pair rank is a genuine radix-`d²` digit. -/
theorem pairDigit_lt (d u v i : ℕ) (hd : 0 < d) : pairDigit d u v i < d*d := by
  have hu : digit d u i < d := Nat.mod_lt _ hd
  have hv : digit d v i < d := Nat.mod_lt _ hd
  have hlo : min (digit d u i) (digit d v i) + 1 ≤ d := (min_le_left ..).trans_lt hu
  have hhi : max (digit d u i) (digit d v i) < d := max_lt hu hv
  have h := Nat.mul_le_mul_right d hlo
  rw [Nat.succ_mul] at h
  unfold pairDigit
  omega

/-- The accumulated prefix fits the corresponding radix power. -/
theorem cubeRank_lt (d u v k : ℕ) (hd : 0 < d) : cubeRank d u v k < (d*d)^k := by
  induction k with
  | zero => simp [cubeRank]
  | succ k ih =>
    have h := Nat.mul_le_mul_left ((d*d)^k) (Nat.succ_le_of_lt (pairDigit_lt d u v k hd))
    rw [Nat.mul_succ] at h
    simp only [cubeRank, Finset.sum_range_succ, pow_succ]
    change cubeRank d u v k + _ < _
    rw [Nat.mul_comm (pairDigit d u v k)]
    omega

/-- The accumulated vertex ordinal fits in the binary digit bound. -/
theorem vertexNo_lt (d u v k : ℕ) : vertexNo d u v k < 2^k := by
  induction k with
  | zero => simp [vertexNo]
  | succ k ih =>
    have hb : flip d u v k ≤ 1 := Bool.toNat_le _
    have hp : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (2^(k-1)) hb
    simp only [Nat.one_mul] at hm
    simp only [vertexNo, Finset.sum_range_succ, pow_succ]
    change vertexNo d u v k + _ < _
    split <;> omega

/-- Layout loaded from the common frame and declaration header. -/
structure Layout where
  /-- Native frame base. -/
  frame : ℕ
  /-- Declaration-header address from frame word 63. -/
  header : ℕ
  /-- Symbol count per coordinate. -/
  d : ℕ
  /-- Number of product coordinates. -/
  axes : ℕ
  /-- Blocks in each ordered pair. -/
  blocks : ℕ
  /-- First word of the three-field directory. -/
  table : ℕ

/-- Number of product labels. -/
def Layout.Z (l : Layout) := l.d^l.axes

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.Z*l.Z

/-- Register ABI for the outer pair loop. Register 9 is its counter. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.d | 4 => l.axes | 5 => l.Z
  | 6 => l.blocks | 7 => l.table | 8 => l.count | 10 => l.d*l.d | _ => 0

/-- Registers fixed throughout both counted loops. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val ≤ 10 → j.val ≠ 9 → z.reg j = l.param j.val

/-- Runtime capacities for the actual addresses and ordinary numeric intermediates. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  positive : 0 < l.d
  axes : l.axes < 2^w
  radix : l.d*l.d < 2^w
  vertices : 2^l.axes < 2^w
  /-- Includes the unscaled oriented ordinal even if the number of blocks is zero. -/
  packets : 2*l.count*(l.blocks+1) < 2^w
  directory : l.table + 3*l.count < 2^w
  frame : l.frame+91 < 2^w
  header : l.header+7 < 2^w

/-- The radix-square width and the ordered-pair table have identical capacity. -/
theorem Layout.radixPower (l : Layout) : (l.d*l.d)^l.axes = l.count := by rw [mul_pow]; rfl

/-- Directory field at an absolute linear index. -/
def Layout.entry (l : Layout) (q f : ℕ) : ℕ :=
  let u := q/l.Z
  let v := q%l.Z
  match f with
  | 0 => kind l.d u v l.axes
  | 1 => firstPacketIndex l.d u v l.axes l.blocks
  | _ => vertexNo l.d u v l.axes

/-- Prefix image of the actual directory in shared word memory. -/
structure Image (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (mem : ℕ → ℕ) : Prop where
  fields : ∀ i < q, ∀ f < 3, mem (l.table+3*i+f) = l.entry i f
  outside : ∀ a, (a < l.table ∨ l.table+3*q ≤ a) → mem a = orig a

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryKernel
section
/-! # Native digit scan for an ordered label pair

Each iteration reads the next two symbols by division and remainder, sorts
them, and updates the cube rank, vertex number, kind and orientation. The
loop advances both positional powers by one multiplication.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Running register interpretation after `i` low coordinates have been scanned. -/
structure Prefix (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  key : z.reg 9 = q
  axis : z.reg 20 = i
  place : z.reg 21 = l.d^i
  pairPlace : z.reg 22 = (l.d*l.d)^i
  vertexPlace : z.reg 23 = 2^(i-1)
  flag : z.reg 24 = kind l.d (q/l.Z) (q%l.Z) i
  rank : z.reg 25 = cubeRank l.d (q/l.Z) (q%l.Z) i
  orient : z.reg 26 = orientation l.d (q/l.Z) (q%l.Z) i
  vertex : z.reg 27 = vertexNo l.d (q/l.Z) (q%l.Z) i
  left : z.reg 28 = q/l.Z
  right : z.reg 29 = q%l.Z
  memory : z.mem = orig

/-- Initialize the local counters and decode source and destination from the row-major key. -/
def start : Code := .block [.copy 20 0,.copy 21 1,.copy 22 1,.copy 23 1,.copy 24 1,
  .copy 25 0,.copy 26 0,.copy 27 0,.binary .div 28 9 5,.binary .mod 29 9 5]

def sortDigits : Code := .ifLt 31 30 (.block [.copy 32 31,.copy 33 30,.copy 34 1])
  (.block [.copy 32 30,.copy 33 31,.copy 34 0])

def updateFlag : Code := .ifEq 30 31 (.copy 24 0) .nop

def updateVertex : Code := .ifEq 20 0 (.copy 26 34)
  (.block [.binary .mul 35 34 23,.binary .add 27 27 35,.binary .add 23 23 23])

def prepare : Code := .block [.binary .div 30 28 21,.binary .mod 30 30 3,
  .binary .div 31 29 21,.binary .mod 31 31 3,sortDigits,
  .binary .mul 32 32 3,.binary .add 32 32 33]

def accumulate : Code := .block [updateFlag,.binary .mul 35 32 22,.binary .add 25 25 35,
  updateVertex,.binary .mul 22 22 10,.binary .mul 21 21 3,.binary .add 20 20 1]

/-- One complete native digit iteration. Registers 30 through 35 are temporary. -/
def body : Code := .seq prepare accumulate

/-- The complete digit scan, before writing the result to the output directory. -/
def kernel : Code := .seq start (.whileLt 20 4 body)

private theorem sort_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    sortDigits.evalNat p m r = Function.update (Function.update (Function.update r 32 (min (r 30) (r 31)))
      33 (max (r 30) (r 31))) 34 (if r 31 < r 30 then r 1 else r 0) := by
  by_cases h : r 31 < r 30
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_right h.le,max_eq_left h.le]
  · simp (disch := decide) [sortDigits,Code.block,Code.evalNat,h,min_eq_left (le_of_not_gt h),max_eq_right (le_of_not_gt h)]

private theorem flag_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateFlag.evalNat p m r = Function.update r 24 (if r 30 = r 31 then r 0 else r 24) := by
  by_cases h : r 30 = r 31 <;> simp [updateFlag,Code.evalNat,h]

private theorem vertex_eval (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) :
    updateVertex.evalNat p m r =
      Function.update (Function.update (Function.update (Function.update r
        26 (if r 20 = r 0 then r 34 else r 26))
        35 (if r 20 = r 0 then r 35 else r 34*r 23))
        27 (if r 20 = r 0 then r 27 else r 27+r 34*r 23))
        23 (if r 20 = r 0 then r 23 else r 23+r 23) := by
  funext j
  by_cases h : r 20 = r 0 <;> by_cases h26 : j=26 <;> by_cases h35 : j=35 <;>
    by_cases h27 : j=27 <;> by_cases h23 : j=23 <;>
    simp_all (config := {decide := true}) [updateVertex,Code.block,Code.evalNat,addressOp,Function.update]

private theorem accumulate_fields (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    let out := accumulate.evalNat p m s
    out 20 = s 20+s 1 ∧ out 21 = s 21*s 3 ∧ out 22 = s 22*s 10 ∧
    out 23 = (if s 20=s 0 then s 23 else s 23+s 23) ∧
    out 24 = (if s 30=s 31 then s 0 else s 24) ∧ out 25 = s 25+s 32*s 22 ∧
    out 26 = (if s 20=s 0 then s 34 else s 26) ∧
    out 27 = (if s 20=s 0 then s 27 else s 27+s 34*s 23) ∧ out 28 = s 28 ∧ out 29 = s 29 := by
  dsimp only
  simp only [accumulate,Code.block,Code.evalNat,flag_eval,vertex_eval,addressOp]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem sort_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    sortDigits.safeReadOnly w p m r := by
  simp [sortDigits,Code.block,Code.safeReadOnly]

private theorem flag_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateFlag.safeReadOnly w p m r := by simp [updateFlag,Code.safeReadOnly]

private theorem vertex_safe (p : Arg → ℕ) (m : ℕ → ℕ) (r : Reg → ℕ) (w : ℕ) :
    updateVertex.safeReadOnly w p m r ↔ r 20 ≠ r 0 →
      r 34*r 23 < 2^w ∧ r 27+r 34*r 23 < 2^w ∧ r 23+r 23 < 2^w := by
  by_cases h : r 20 = r 0 <;> simp (config := {decide := true}) [updateVertex,Code.block,
    Code.evalNat,addressOp,addressOpFits,Code.safeReadOnly,h,Function.update]

private theorem sumVertex_succ (d u v i : ℕ) (hi : i ≠ 0) :
    vertexNo d u v (i+1) = vertexNo d u v i + flip d u v i * 2^(i-1) := by
  simp [vertexNo,Finset.sum_range_succ,hi]

private theorem sumRank_succ (d u v i : ℕ) :
    cubeRank d u v (i+1) = cubeRank d u v i + pairDigit d u v i * (d*d)^i := by
  simp [cubeRank,Finset.sum_range_succ]

private theorem flip_eq (d u v i : ℕ) : flip d u v i = if digit d v i < digit d u i then 1 else 0 := by
  by_cases h : digit d v i < digit d u i <;> simp [flip,h]

private theorem vertexPlace_succ {i : ℕ} (h : i ≠ 0) : 2^(i-1)+2^(i-1) = 2^i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [pow_succ]
  simp; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem body_spec (p : Arg → ℕ) (l : Layout) (q i : ℕ) (orig : ℕ → ℕ) (z : NatState)
    (st : Prefix l q i orig z) {w : ℕ} (fit : l.Fits w) (hi : i < l.axes) :
    body.safeReadOnly w p z.mem z.reg ∧ Prefix l q (i+1) orig ⟨body.evalNat p z.mem z.reg,z.mem⟩ := by
  let u := q/l.Z
  let v := q%l.Z
  have r0 : z.reg 0 = 0 := st.ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r3 : z.reg 3 = l.d := st.ready 3 (by decide) (by decide)
  have r10 : z.reg 10 = l.d*l.d := st.ready 10 (by decide) (by decide)
  have hp : 0 < l.d^i := pow_pos fit.positive _
  have hsq : (l.d*l.d)^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_right (Nat.mul_pos fit.positive fit.positive) hi).trans_lt
    rw [l.radixPower]
    have := fit.directory
    omega
  have hplace : l.d^(i+1) < 2^w := by
    apply (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ fit.positive) (i+1)).trans_lt hsq
  have hrank := (cubeRank_lt l.d u v (i+1) fit.positive).trans hsq
  have hv' := (vertexNo_lt l.d u v (i+1)).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit.vertices)
  have hpair := (pairDigit_lt l.d u v i fit.positive).trans fit.radix
  have hsucc := fit.axes
  have hsum : cubeRank l.d u v i + pairDigit l.d u v i * (l.d*l.d)^i < 2^w := sumRank_succ .. ▸ hrank
  have hterm : pairDigit l.d u v i * (l.d*l.d)^i < 2^w := (Nat.le_add_left ..).trans_lt hsum
  have hmin : min (digit l.d u i) (digit l.d v i)*l.d < 2^w := (Nat.le_add_right ..).trans_lt hpair
  have hplace' : l.d^i*l.d < 2^w := by simpa only [pow_succ] using hplace
  have hsq' : (l.d*l.d)^i*(l.d*l.d) < 2^w := by simpa only [pow_succ] using hsq
  have hincr : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt fit.axes
  have bits (h : i ≠ 0) : flip l.d u v i * 2^(i-1) < 2^w ∧
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) < 2^w ∧ 2^(i-1)+2^(i-1) < 2^w := by
    rw [sumVertex_succ _ _ _ _ h] at hv'
    exact ⟨(Nat.le_add_left ..).trans_lt hv', hv', (vertexPlace_succ h) ▸
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans_lt fit.vertices⟩
  have deq (x : ℕ) : x / l.d^i % l.d = digit l.d x i := rfl
  have peq : min (digit l.d u i) (digit l.d v i) * l.d + max (digit l.d u i) (digit l.d v i) = pairDigit l.d u v i := rfl
  have keep := body.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  have or0 : orientation l.d u v (i+1) = if i=0 then flip l.d u v i else orientation l.d u v i := by
    by_cases h : i=0 <;> simp [orientation,h]
  have vnext : vertexNo l.d u v (i+1) = if i=0 then vertexNo l.d u v i else
      vertexNo l.d u v i + flip l.d u v i * 2^(i-1) := by
    by_cases h : i=0 <;> simp [vertexNo,Finset.sum_range_succ,h]
  let r := prepare.evalNat p z.mem z.reg
  have kept (j : Reg) (hj : j.val < 30) : r j = z.reg j := prepare.evalNat_protected _ _ _ (by decide) j hj
  have hl : z.reg 28 = u := st.left
  have hr : z.reg 29 = v := st.right
  have prepOK : prepare.safeReadOnly w p z.mem z.reg := by
    simp (disch := decide) only [prepare,Code.block,Code.safeReadOnly,Code.evalNat,sort_safe,sort_eval,
      Function.update_self,Function.update_of_ne,addressOpFits,addressOp,st.place,hl,hr,r3,deq,
      hp,fit.positive,hmin,peq,hpair,and_true]
  have r30 : r 30 = digit l.d u i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,r3,deq]
  have r31 : r 31 = digit l.d v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hr,r3,deq]
  have r32 : r 32 = pairDigit l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r3,deq,peq]
  have r34 : r 34 = flip l.d u v i := by
    simp (disch := decide) only [r,prepare,Code.block,Code.evalNat,sort_eval,Function.update_self,
      Function.update_of_ne,addressOp,st.place,hl,hr,r0,r1,r3,deq,flip_eq]
  change (prepare.safeReadOnly w p z.mem z.reg ∧ accumulate.safeReadOnly w p z.mem r) ∧
    Prefix l q (i+1) orig ⟨accumulate.evalNat p z.mem r,z.mem⟩
  have rf : r 24 = kind l.d u v i := (kept _ (by decide)).trans st.flag
  have rr : r 25 = cubeRank l.d u v i := (kept _ (by decide)).trans st.rank
  have ro : r 26 = orientation l.d u v i := (kept _ (by decide)).trans st.orient
  have rv : r 27 = vertexNo l.d u v i := (kept _ (by decide)).trans st.vertex
  have r20 := (kept 20 (by decide)).trans st.axis
  have r21 := (kept 21 (by decide)).trans st.place
  have r22 := (kept 22 (by decide)).trans st.pairPlace
  have r23 := (kept 23 (by decide)).trans st.vertexPlace
  have rr0 := (kept 0 (by decide)).trans r0
  have rr1 := (kept 1 (by decide)).trans r1
  have rr3 := (kept 3 (by decide)).trans r3
  have rr10 := (kept 10 (by decide)).trans r10
  constructor
  · refine ⟨prepOK,?_⟩
    simp (disch := decide) only [accumulate,Code.block,Code.evalNat,Code.safeReadOnly,flag_eval,vertex_eval,
      flag_safe,vertex_safe,addressOp,addressOpFits,Function.update_self,Function.update_of_ne,
      r20,r21,r22,r23,r32,r34,rr,rv,rr0,rr1,rr3,rr10,hterm,hsum,hsq',hplace',hincr,true_and,and_true]
    exact bits
  · obtain ⟨f20,f21,f22,f23,f24,f25,f26,f27,f28,f29⟩ := accumulate_fields p z.mem r
    refine ⟨fun j hj hj' => (keep j (by omega)).trans (st.ready j hj hj'),(keep 9 (by decide)).trans st.key,
      ?_,?_,?_,?_,?_,?_,?_,?_,f28.trans ((kept _ (by decide)).trans st.left),
      f29.trans ((kept _ (by decide)).trans st.right),st.memory⟩
    · simpa only [r20,rr1] using f20
    · simpa only [r21,rr3,pow_succ] using f21
    · simpa only [r22,rr10,pow_succ] using f22
    · rw [r20,rr0,r23] at f23
      by_cases e : i=0
      · simpa [e] using f23
      · simpa only [ite_eq_right e,vertexPlace_succ e,Nat.add_sub_cancel] using f23
    · simpa only [r30,r31,rr0,rf,kind] using f24
    · simpa only [rr,r32,r22,sumRank_succ] using f25
    · rw [r20,rr0,r34,ro] at f26
      exact f26.trans or0.symm
    · rw [r20,rr0,rv,r34,r23] at f27
      exact f27.trans vnext.symm

private theorem start_spec (p : Arg → ℕ) (l : Layout) (q : ℕ) (z : NatState)
    (ready : l.Ready z) (key : z.reg 9 = q) {w : ℕ} (fit : l.Fits w) :
    start.safeReadOnly w p z.mem z.reg ∧ Prefix l q 0 z.mem ⟨start.evalNat p z.mem z.reg,z.mem⟩ := by
  have r0 : z.reg 0 = 0 := ready 0 (by decide) (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide) (by decide)
  have r5 : z.reg 5 = l.Z := ready 5 (by decide) (by decide)
  have hp : 0 < l.Z := pow_pos fit.positive _
  have keep := start.evalNat_protected p z.mem z.reg (lo := 20) (by decide)
  constructor
  · simp (disch := decide) [start,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits,r5,hp]
  · refine ⟨fun j hj hj' => (keep j (by omega)).trans (ready j hj hj'), (keep 9 (by decide)).trans key, ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    all_goals simp (disch := decide) [start,Code.block,Code.evalNat,addressOp,cubeRank,vertexNo,kind,orientation,r0,r1,r5,key]

/-- The completed native scan returns the kind, cube rank, orientation and
vertex number, leaving every shared-memory word intact. -/
theorem run_kernel {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (ready : l.Ready (.ofWords s m))
    (key : readings s 9 = q) :
    BoundedRun pub mac kernel s m (start.slots+l.axes*(body.slots+1)+1)
      (Prefix l q l.axes (readings m)) := by
  obtain ⟨safe,out⟩ := start_spec (readings pub) l q (.ofWords s m) ready key fit
  obtain ⟨es,t,hr,hc,hread⟩ := start.runReadOnly pub mac m s safe
  have init : BoundedRun pub mac start s m start.slots (Prefix l q 0 (readings m)) :=
    ⟨es,t,m,hr,hc,by change Prefix l q 0 _ ⟨readings t,readings m⟩; rw [hread]; exact out⟩
  have step (i : ℕ) (hi : i < l.axes) (u : Bank w) (mu : Memory w) (st : Prefix l q i (readings m) (.ofWords u mu)) :
      BoundedRun pub mac body u mu body.slots (Prefix l q (i+1) (readings m)) := by
    obtain ⟨fits,hout⟩ := body_spec (readings pub) l q i (readings m) (.ofWords u mu) st fit hi
    obtain ⟨fs,y,run,hcap,hy⟩ := body.runReadOnly pub mac mu u fits
    exact ⟨fs,y,mu,run,hcap,by change Prefix l q (i+1) _ ⟨readings y,readings mu⟩; rw [hy]; exact hout⟩
  have loop (u : Bank w) (mu : Memory w) (st : Prefix l q 0 (readings m) (.ofWords u mu)) :=
    run_counted_loop pub mac 20 4 body l.axes body.slots (fun i => Prefix l q i (readings m))
      (fun _ _ h => ⟨h.axis,h.ready 4 (by decide) (by decide)⟩) step 0 (Nat.zero_le _) u mu st
  simpa only [kernel, Nat.sub_zero, Nat.add_assoc] using init.seq loop

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePairDirectoryPass
section
/-! # Building the ordered label-pair directory by one native traversal

Each row uses the two labels decoded from the pair counter. Its three output
words are written consecutively, and the rest of the shared memory is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def storeFields : Code := .block [.constant 35 3,.binary .mul 36 9 35,.binary .add 36 7 36,
  .store 36 24,.binary .add 36 36 1,.binary .mul 35 25 2,.binary .add 35 35 26,
  .binary .mul 35 35 6,.store 36 35,.binary .add 36 36 1,.store 36 27]

/-- Store the kind, first packet ordinal and vertex ordinal, then increment the row counter. -/
def commit : Code := .seq storeFields (.binary .add 9 9 1)

/-- Complete native per-key operation. -/
def writeRow : Code := .seq kernel commit

/-- Directory construction, with exactly one digit scan for each ordered pair. -/
def pass : Code := .seq (.copy 9 0) (.whileLt 9 8 writeRow)

/-- Stable registers, row cursor, and exact RAM image at an outer-loop boundary. -/
structure RowState (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  cursor : z.reg 9 = q
  image : Image l orig q z.mem

private def writeFields (l : Layout) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  let base := l.table+3*q
  Function.update (Function.update (Function.update mem base (l.entry q 0))
    (base+1) (l.entry q 1)) (base+2) (l.entry q 2)

private theorem image_write (l : Layout) (orig mem : ℕ → ℕ) (q : ℕ) (h : Image l orig q mem) :
    Image l orig (q+1) (writeFields l mem q) := by
  constructor
  · intro i hi f hf
    by_cases hit : i=q
    · subst i
      interval_cases f <;> simp (disch := omega) only [writeFields,Nat.add_zero,Function.update_self,Function.update_of_ne]
    · have h0 : l.table+3*i+f ≠ l.table+3*q := by omega
      have h1 : l.table+3*i+f ≠ l.table+3*q+1 := by omega
      have h2 : l.table+3*i+f ≠ l.table+3*q+2 := by omega
      simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
        using h.fields i (by omega) f hf
  · intro a ha
    have h0 : a ≠ l.table+3*q := by omega
    have h1 : a ≠ l.table+3*q+1 := by omega
    have h2 : a ≠ l.table+3*q+2 := by omega
    simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
      using h.outside a (by omega)

set_option maxRecDepth 5000 in
private theorem commit_spec (p : Arg → ℕ) (l : Layout) {w q : ℕ} (orig mem : ℕ → ℕ) (z : NatState)
    (st : Prefix l q l.axes mem z) (himg : Image l orig q mem) (fit : l.Fits w) (hq : q < l.count) :
    commit.fixedSafe w p z ∧ RowState l orig (q+1) (commit.fixedEval p z) := by
  let u := q/l.Z
  let v := q%l.Z
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r2 : z.reg 2 = 2 := st.ready 2 (by decide) (by decide)
  have r6 : z.reg 6 = l.blocks := st.ready 6 (by decide) (by decide)
  have r7 : z.reg 7 = l.table := st.ready 7 (by decide) (by decide)
  have rank : z.reg 25 = cubeRank l.d u v l.axes := st.rank
  have orient : z.reg 26 = orientation l.d u v l.axes := st.orient
  have hr := cubeRank_lt l.d u v l.axes fit.positive
  rw [l.radixPower] at hr
  have ho : orientation l.d u v l.axes ≤ 1 := by unfold orientation; split; omega; exact Bool.toNat_le _
  have hi : cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes ≤ 2*l.count := by omega
  have hsmall : 2*l.count < 2^w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt fit.packets
  have hscale : (cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes)*l.blocks < 2^w :=
    (Nat.mul_le_mul hi (Nat.le_succ _)).trans_lt fit.packets
  have ht := fit.directory
  have hw : 3 < 2^w := by omega
  have h0 : q*3 < 2^w := by omega
  have hbase : l.table+q*3 < 2^w := by omega
  have hnext : l.table+q*3+1 < 2^w := by omega
  have hend : l.table+q*3+1+1 < 2^w := by omega
  have hkey : q+1 < 2^w := by omega
  have ht0 : cubeRank l.d u v l.axes*2 < 2^w := by omega
  have ht1 := hi.trans_lt hsmall
  constructor
  · change (3 < 2^w ∧ z.reg 9*3 < 2^w ∧ z.reg 7+z.reg 9*3 < 2^w ∧ True ∧
      z.reg 7+z.reg 9*3+z.reg 1 < 2^w ∧ z.reg 25*z.reg 2 < 2^w ∧
      z.reg 25*z.reg 2+z.reg 26 < 2^w ∧ (z.reg 25*z.reg 2+z.reg 26)*z.reg 6 < 2^w ∧
      True ∧ z.reg 7+z.reg 9*3+z.reg 1+z.reg 1 < 2^w ∧ True) ∧ z.reg 9+z.reg 1 < 2^w
    rw [st.key,rank,orient,r1,r2,r6,r7]
    exact ⟨⟨hw,h0,hbase,trivial,hnext,ht0,ht1,hscale,trivial,hend,trivial⟩,hkey⟩
  · have keep (j : Reg) (hj : j.val ≤ 10) (hj9 : j.val ≠ 9) :
        (commit.fixedEval p z).reg j = z.reg j := by
      have ne9 : j ≠ 9 := fun h => hj9 (congrArg Fin.val h)
      exact (Function.update_of_ne ne9 ..).trans (storeFields.fixedEval_protected p z
        (lo := 35) (by decide) j (by omega))
    refine ⟨fun j hj h9 => (keep j hj h9).trans (st.ready j hj h9), ?_, ?_⟩
    · change z.reg 9+z.reg 1=q+1
      rw [st.key,r1]
    · have eqmem : (commit.fixedEval p z).mem = writeFields l mem q := by
        change Function.update (Function.update (Function.update z.mem (z.reg 7+z.reg 9*3) (z.reg 24))
          (z.reg 7+z.reg 9*3+z.reg 1) ((z.reg 25*z.reg 2+z.reg 26)*z.reg 6))
          (z.reg 7+z.reg 9*3+z.reg 1+z.reg 1) (z.reg 27) = writeFields l mem q
        rw [st.memory,st.key,st.flag,st.rank,st.orient,st.vertex,r1,r2,r6,r7,Nat.mul_comm q 3]
        rfl
      rw [eqmem]
      exact image_write l orig mem q himg

/-- A single row scan has a cost linear in the number of coordinates and gives
the next exact directory prefix. -/
theorem run_writeRow {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (orig : ℕ → ℕ) {q : ℕ} (s : Bank w) (m : Memory w) (fit : l.Fits w) (hq : q < l.count)
    (st : RowState l orig q (.ofWords s m)) :
    BoundedRun pub mac writeRow s m (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l orig (q+1)) := by
  apply (run_kernel pub mac l s m q fit st.ready st.cursor).seq
  intro t mt ht
  obtain ⟨safe, out⟩ := commit_spec (readings pub) l orig (readings m) (.ofWords t mt) ht st.image fit hq
  exact (commit.runFixed pub mac t mt safe).mono le_rfl (fun _ he => he ▸ out)

/-- The pass emits all `Z²` directory rows, with total work bounded by a fixed
linear function of the dimension times the number of pairs. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub mac pass s m (2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1))
      (RowState l (readings m) l.count) := by
  have init : BoundedRun pub mac (.copy 9 0) s m 1 (RowState l (readings m) 0) := by
    apply ((Code.copy 9 0).runFixed pub mac s m trivial).mono le_rfl
    rintro z rfl
    refine ⟨fun j hj hj9 => ?_, ready 0 (by decide) (by decide), ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩⟩
    exact (Function.update_of_ne (show j ≠ 9 from fun h => hj9 (congrArg Fin.val h)) ..).trans (ready j hj hj9)
  have loop (t : Bank w) (mt : Memory w) (ht : RowState l (readings m) 0 (.ofWords t mt)) :=
    run_counted_loop pub mac 9 8 writeRow l.count (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l (readings m)) (fun _ _ h => ⟨h.cursor,h.ready 8 (by decide) (by decide)⟩)
      (fun _ h t mt ht => run_writeRow pub mac l _ t mt fit h ht) 0 (Nat.zero_le _) t mt ht
  apply (init.seq loop).mono _ (fun _ => id)
  simp only [Nat.sub_zero]; omega

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAPass
section
/-! # Scoring and committing a label by traversing the physical bin directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After a bin query, consume its old and new contributions in registers 26 and 27
and the cache address in register 31. Register 9 is scratch and 37 is the cursor. -/
def passUpdate : Bool → Code
  | false => .block [.load 9 31, .binary .mul 9 9 27, .binary .add 16 16 9,
      .binary .add 37 37 20]
  | true => .block [.load 9 31, .binary .sub 9 9 26, .binary .add 9 9 27,
      .store 31 9, .binary .add 37 37 20]

/-- Reset the bin ordinal and traverse exactly the directory size in register 39. -/
def pass (commit : Bool) (bin : Code) : Code := .seq (.constant 37 0)
  (.whileLt 37 39 (.seq bin (passUpdate commit)))

/-- Prefix memory is the input cache on a trial and the updated cache on a commit. -/
def PassBins.memory (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if commit then b.image m i else m

/-- Register 16 accumulates the trial sum and is preserved during commit. -/
def PassBins.total (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (score i : ℕ) : ℕ :=
  if commit then score else score + b.score m i

/-- Arithmetic requirements of the cache-update instructions at the current bin. -/
def PassBins.fits (b : PassBins) (commit : Bool) (w : ℕ) (m : ℕ → ℕ) (score i : ℕ) : Prop :=
  if commit then
    b.before i ≤ b.image m i (b.addr i) ∧
      b.image m i (b.addr i) - b.before i + b.after i < 2^w
  else score + b.score m i + m (b.addr i) * b.after i < 2^w

private theorem update_result (b : PassBins) (commit : Bool) (env : Arg → ℕ)
    (m : ℕ → ℕ) (z : NatState) (w score i : ℕ)
    (hm : z.mem = b.memory commit m i) (hs : z.reg 16 = b.total commit m score i)
    (hi : z.reg 37 = i) (ho : z.reg 20 = 1) (ha : z.reg 31 = b.addr i)
    (hb : z.reg 26 = b.before i) (hn : z.reg 27 = b.after i)
    (fit : b.fits commit w m score i) (inc : i+1 < 2^w) :
    (passUpdate commit).fixedSafe w env z ∧
    let out := (passUpdate commit).fixedEval env z
    out.reg 37 = i+1 ∧ out.reg 16 = b.total commit m score (i+1) ∧
      out.mem = b.memory commit m (i+1) := by
  cases commit <;> simp only [PassBins.fits, PassBins.total, PassBins.memory,
    Bool.false_eq_true, ite_false, ite_true] at hm hs fit ⊢
  · have prod : m (b.addr i) * b.after i < 2^w := by omega
    simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,fit,inc,
      prod,PassBins.score_succ,← Nat.add_assoc]
  · simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,hb,
      fit.1,fit.2,inc,PassBins.image]

private theorem pass_kept (commit : Bool) (bin : Code) (k : Reg) (keep : (pass commit bin).keeps k) :
    k ≠ 37 ∧ bin.keeps k = true ∧ (passUpdate commit).keeps k = true := by
  simpa [pass,Code.keeps] using keep

/-- Register 20 supplies one and register 39 supplies the directory length. -/
theorem pass_control_keeps (commit : Bool) (bin : Code) (k : Reg)
    (which : k = 20 ∨ k = 39) (hb : bin.keeps k = true) : (pass commit bin).keeps k = true := by
  rcases which with rfl | rfl <;> cases commit <;> simp (config := {decide := true})
    [pass,passUpdate,Code.block,Code.keeps,hb]

/-- Execute the physical bin pass from a word bank. The bin evaluator is invoked only
with the actual memory image of the previously visited ordinals. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (bin : Code) (b : PassBins) (s : Bank w) (m : Memory w)
    (G cost : ℕ) (bound : (s 39).val = G) (one : (s 20).val = 1)
    (control : ∀ k ∈ ([16,20,37,39] : List Reg), bin.keeps k = true)
    (kernel : ∀ i < G, ∀ (t : Bank w) (mt : Memory w),
      (∀ k, (pass commit bin).keeps k = true → t k = s k) →
      (t 37).val = i → readings mt = b.memory commit (readings m) i →
      ∃ es u, Runs pub macros bin t mt es u mt ∧ traceCost es ≤ cost ∧
        (u 26).val = b.before i ∧ (u 27).val = b.after i ∧ (u 31).val = b.addr i)
    (fit : ∀ i < G, b.fits commit w (readings m) (s 16).val i) :
    ∃ es t mt, Runs pub macros (pass commit bin) s m es t mt ∧
      traceCost es ≤ G*(cost+6)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let P i (z : NatState) := (∀ k, (pass commit bin).keeps k = true → z.reg k = (s k).val) ∧
    z.reg 37 = i ∧ z.reg 16 = b.total commit (readings m) (s 16).val i ∧
    z.mem = b.memory commit (readings m) i
  have regs i z (h : P i z) : z.reg 37 = i ∧ z.reg 39 = G :=
    ⟨h.2.1,(h.1 39 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans bound⟩
  let body := Code.seq bin (passUpdate commit)
  have step (i : ℕ) (hi : i < G) (t : Bank w) (mt : Memory w) (h : P i (.ofWords t mt)) :
      BoundedRun pub macros body t mt (cost+5) (P (i+1)) := by
    obtain ⟨es,u,ru,cu,ub,un,ua⟩ := kernel i hi t mt (fun k hk => Fin.ext (h.1 k hk)) h.2.1 h.2.2.2
    have kept (k : Reg) (hk : k ∈ ([16,20,37,39] : List Reg)) : u k = t k :=
      ru.keepsReg (control k hk)
    have tOne := (h.1 20 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans one
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (bound ▸ (s 39).isLt)
    obtain ⟨safe,next⟩ := update_result b commit (readings pub) (readings m) (.ofWords u mt) w (s 16).val i
      h.2.2.2 ((congrArg Fin.val (kept 16 (by decide))).trans h.2.2.1)
      ((congrArg Fin.val (kept 37 (by decide))).trans h.2.1)
      ((congrArg Fin.val (kept 20 (by decide))).trans tOne) ua ub un (fit i hi) inc
    obtain ⟨fs,v,mv,rv,cv,ev⟩ := (passUpdate commit).runFixed pub macros u mt safe
    have rr : Runs pub macros body t mt (es++fs) v mv := ru.seq rv
    refine ⟨_,v,mv,rr,?_,?_,?_⟩
    · have slots : (passUpdate commit).slots ≤ 5 := by cases commit <;> decide
      exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cu (cv.trans slots))
    · intro k hk
      have keep := pass_kept commit bin k hk
      exact (congrArg Fin.val (rr.keepsReg (Bool.and_eq_true_iff.mpr keep.2))).trans (h.1 k hk)
    · rw [ev]
      exact next
  let init := Function.update s (37 : Reg) (0 : Word w)
  have initRun : Runs pub macros (.constant 37 0) s m [tick w] init m := Runs.localStep m rfl rfl
  have initState : P 0 (.ofWords init m) := by
    refine ⟨fun k hk => congrArg Fin.val (Function.update_of_ne (pass_kept commit bin k hk).1 ..),?_,?_,?_⟩
    · simp [init,NatState.ofWords,readings]
    · cases commit <;> simp (config := {decide := true})
        [init,NatState.ofWords,readings,PassBins.total,PassBins.score]
    · cases commit <;> rfl
  obtain ⟨es,t,mt,run,hc,h⟩ := run_counted_loop pub macros 37 39 body G (cost+5)
    P regs step 0 (Nat.zero_le _) init m initState
  refine ⟨_,t,mt,initRun.seq run,?_,h.2⟩
  change 1 + traceCost es ≤ _
  simp only [Nat.sub_zero] at hc
  change traceCost es ≤ G*(cost+6)+1 at hc
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0248x0
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionStraight
section
/-! # Cost and register invariants for straight transmission paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A bounded single-bit fragment may branch and probe shared words, but has no loops
and no private burst. -/
def Code.unitCostPath : Code → Bool
  | .whileLt .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.unitCostPath && b.unitCostPath
  | _ => true

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

/-- Syntactic protection of the low registers, also allowing stores and binary choices. -/
def Code.preservesRange : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (16 < d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b | .choose a b => a.preservesRange && b.preservesRange
  | .whileLt _ _ a => a.preservesRange
  | .call .. => false
  | _ => true

/-- A path whose only destinations are scratch registers preserves the range state,
including on a path with arbitrary loads, stores and private guesses. -/
theorem Runs.sameRange {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.preservesRange = true) :
    Transmission.sameRange s t := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.preservesRange] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha hb
      split at ha <;> rename_i he
      · simp [TeamRAM.Instr.action] at ha
      · simp [TeamRAM.Instr.action] at ha; subst a
        cases bits <;> simp [he,TeamRAM.Instr.advance,TeamRAM.previous] at hb
        rw [← hb.1]
        intro i hi
        exact Function.update_of_ne (by have hh : 16 < d.val := of_decide_eq_true hc; intro e; subst i; omega) ..
    all_goals simp [Code.atom,TeamRAM.Instr.action] at ha
    all_goals subst a
    all_goals cases bits <;> simp [Code.atom,TeamRAM.Instr.advance,TeamRAM.previous] at hb
    all_goals try (rw [← hb.1]; exact fun _ _ => rfl)
    all_goals rw [← hb.1]; intro i hi
    all_goals exact Function.update_of_ne (by have hh := of_decide_eq_true hc; intro e; subst i; omega) ..
  | seq _ _ ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact fun i hi => (jh j i hi).trans (ih h i hi)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (by split <;> assumption)
  | whileDone => exact fun _ _ => rfl
  | whileStep _ _ _ ih jh => exact fun i hi => (jh hc i hi).trans (ih hc i hi)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionCost
section
/-! # Sparse iteration cost for the physical interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- Charge each successful iteration separately. In the public directory an unrelated
range has constant cost, even if its width is large. -/
theorem loop_runs {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (cursor bound : Reg) (body : Code) (hi : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → Bank w → Memory w → Prop)
    (fields : ∀ i s m, Inv i s m → (s cursor).val = i ∧ (s bound).val = hi)
    (step : ∀ i < hi, ∀ s m, Inv i s m → ∃ es t mt, Runs pub macros body s m es t mt ∧
      Inv (i+1) t mt ∧ traceCost es ≤ cost i)
    (i : ℕ) (start : i ≤ hi) (s : Bank w) (m : Memory w) (init : Inv i s m) :
    ∃ es t mt, Runs pub macros (.whileLt cursor bound body) s m es t mt ∧
      Inv hi t mt ∧ traceCost es ≤ (∑ j ∈ Finset.Ico i hi, (cost j+1)) + 1 := by
  obtain ⟨hx,hy⟩ := fields i s m init
  by_cases he : i = hi
  · rw [he] at init ⊢
    exact ⟨_,s,m,.whileDone (show ¬ (s cursor).val < (s bound).val by omega),init,by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]⟩
  · have hlt : i < hi := by omega
    obtain ⟨es,t,mt,r,inv,hc⟩ := step i hlt s m init
    obtain ⟨fs,z,mz,rest,last,hc'⟩ := loop_runs cursor bound body hi cost Inv fields step (i+1) hlt t mt inv
    refine ⟨_,z,mz,.whileStep (show (s cursor).val < (s bound).val by omega) r rest,last,?_⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega
termination_by hi-i

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionScan
section
/-! # Executing one whole physical bit interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The five nonempty roles for a team in a range. -/
inductive Role where
  | sharedHere | dataHere | sendData | receiveA | receiveB
  deriving DecidableEq

/-- Fixed bit code selected for each role. -/
def Role.bitCode : Role → Code
  | .sharedHere => localShared
  | .dataHere => localData
  | .sendData => send
  | .receiveA => receive 10 13
  | .receiveB => receive 9 14

/-- The expected memory update for one physical bit. Only the co-located shared case
takes a free bit; sendData is a check and changes no memory. -/
def Role.output (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) (b : Bool) : Memory w :=
  match mode with
  | .sharedHere => let v := if b then s 1 else s 2; write s (write s m 13 v) 14 v
  | .dataHere => write s m 14 (m (s 12+s 16).val)
  | .sendData => m
  | .receiveA => write s m 13 (m (endpointNat 10 pub s m))
  | .receiveB => write s m 14 (m (endpointNat 9 pub s m))

/-- Numeric safety of endpoint arithmetic and, for a data sender, agreement of the live
link bit with the actual prescribed source. -/
def Role.permits (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  let safe := fun peer => (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData => safe 10 ∧ m (s 12+s 16).val = m (endpointNat 10 pub s m)
  | .receiveA => safe 10
  | .receiveB => safe 9

/-- The endpoint formula depends only on the indicated peer, ordinal, current offset, and
the true memory frame and address directory. Scratch words never select a physical wire. -/
theorem endpointNat_eq (peer : Reg) (pub : Arg → Word w) (s : Bank w) (m : Memory w) :
    endpointNat peer pub s m =
      let p := readings pub
      let a := readings m
      let self := frameField p a 0
      let R := frameField p a 1
      let ordinal := (s 15).val + (s 16).val
      routedAddress p a self (endpointRelay R self (s peer).val ordinal)
        (s peer).val (ordinal / (R-2)) := by
  simp [endpointNat,endpoint,Code.block,Code.evalNat,readings,endpointAddress_evalNat,addressOp]

theorem output_sameRange (mode : Role) (pub : Arg → Word w) {s t : Bank w}
    (m : Memory w) (b : Bool) (h : sameRange s t) : mode.output pub t m b = mode.output pub s m b := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  have h16 := h 16 (by decide)
  cases mode <;> simp_all only [Role.output,write,endpointNat_eq]

/-- A selected bit handler realizes exactly the memory update at constant cost. -/
theorem role_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
  have get {es t mt} (h : Runs pub macros mode.bitCode s m es t mt) :
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
    exact ⟨h.cost_le_slots (by cases mode <;> decide), h.sameRange (by cases mode <;> decide)⟩
  cases mode with
  | sharedHere =>
    obtain ⟨es,t,r,_⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,get r⟩
  | dataHere =>
    obtain ⟨es,t,r,_⟩ := localData_runs pub macros s m
    exact ⟨es,t,r,get r⟩
  | receiveA =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 10 13 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | receiveB =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 9 14 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | sendData =>
    obtain ⟨es,t,r⟩ := (send_runs_iff pub macros s m ok.1).mpr ok.2
    exact ⟨es,t,r,get r⟩

/-- Expected memory states while processing a range, with the independent local-wire
bits specified by their offset. -/
def rangeMemory (mode : Role) (pub : Arg → Word w) (s : Bank w) (initial : Memory w)
    (bits : ℕ → Bool) : ℕ → Memory w
  | 0 => initial
  | j+1 => mode.output pub (Function.update s 16 (Fin.ofNat _ j)) (rangeMemory mode pub s initial bits j) (bits j)

/-- Scanning an incident range realizes its ordered sequence of updates with one comparison
and one increment per bit, plus its constant-cost bit handler. -/
theorem scan_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (hone : s 1 = 1) (hzero : s 16 = 0)
    (ok : ∀ j < (s 11).val, ∀ t, sameRange (Function.update s 16 (Fin.ofNat _ j)) t →
      mode.permits pub t (rangeMemory mode pub s m bits j)) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t
        (rangeMemory mode pub s m bits (s 11).val) ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val * (mode.bitCode.slots+2)+1 := by
  let Inv := fun j (t : Bank w) mt =>
    sameRange (Function.update s 16 (Fin.ofNat _ j)) t ∧ mt = rangeMemory mode pub s m bits j ∧ j ≤ (s 11).val
  have fields j t mt (h : Inv j t mt) : (t 16).val = j ∧ (t 11).val = (s 11).val := by
    have hfit := h.2.2.trans_lt (s 11).isLt
    simp only [h.1 16 (by decide),h.1 11 (by decide), Function.update_self, Function.update_of_ne (by decide : (11 : Reg) ≠ 16),
      Fin.val_ofNat,Nat.mod_eq_of_lt hfit,and_self]
  have step j (hj : j < (s 11).val) t mt (h : Inv j t mt) :
      ∃ es z mz, Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) t mt es z mz ∧
        Inv (j+1) z mz ∧ traceCost es ≤ mode.bitCode.slots + 1 := by
    rcases h with ⟨ht,rfl,hj'⟩
    obtain ⟨es,u,ru,cost,low⟩ := role_runs mode pub macros t _ (bits j) (ok j hj t ht)
    let mz := mode.output pub t (rangeMemory mode pub s m bits j) (bits j)
    let z := Function.update u 16 (u 16 + u 1)
    have inc : Runs pub macros (.binary .add 16 16 1) u mz [tick w] z mz := Runs.localStep _ rfl rfl
    refine ⟨_,z,mz,.seq ru inc, ⟨?_,?_,hj⟩,?_⟩
    · intro i hi
      by_cases he : i = 16
      · subst i
        simp only [z, Function.update_self, low 1 (by decide), low 16 (by decide), ht 1 (by decide), ht 16 (by decide),Function.update_of_ne (by decide : (1 : Reg) ≠ 16),hone]
        exact Fin.ext (Nat.add_mod ..).symm
      · simp [z,he,low i hi,ht i hi]
    · exact output_sameRange _ _ _ _ ht
    · rw [cost_append]; exact Nat.add_le_add_right cost 1
  have init : Inv 0 s m := ⟨fun i _ => by by_cases e : i=16 <;> simp [e,hzero],rfl,Nat.zero_le _⟩
  obtain ⟨es,t,mt,r,ht,cost⟩ := loop_runs 16 11 _ _ (fun _ => mode.bitCode.slots+1) Inv fields step 0 (Nat.zero_le _) s m init
  refine ⟨es,t,ht.2.1 ▸ r,?_,?_⟩
  · simpa using ht.1
  · simpa [Nat.mul_comm] using cost

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TransmissionPinsIdentityStep
section
/-! # The native one-bit equality test on the identity branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterDet {c d s m es t mt fs u mu}
    (first : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (both : Runs pub macros (.seq c d) s m fs u mu) :
    ∃ gs, Runs pub macros d t mt gs u mu := by
  cases both with
  | atom h => cases h
  | seq r tail =>
    obtain ⟨_, rfl, rfl⟩ := first.unique_of_deterministic det r
    exact ⟨_, tail⟩

private theorem requireEq_sound {i j s m es t mt} (r : Runs pub macros (requireEq i j) s m es t mt) :
    s i = s j := by
  by_contra hn
  cases r with
  | atom h => cases h
  | ifEq h =>
    rw [ite_eq_right hn] at h
    cases h with | atom h => cases h

/-- The physical comparison has the same truth value as the equality of the two
addressed memory words. On success the sole persistent register change is the increment. -/
private theorem compareOne (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) :
    ((∃ es t mt, Runs pub macros identityPinStep s m es t mt) →
      m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) ∧
    (m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) →
      ∃ es t, Runs pub macros identityPinStep s m es t m ∧ Ready L (x+1) t) := by
  obtain ⟨es, a, first, _, ready, read⟩ := fetchLivePin_run L x pub macros m s h hl ha
  let b := Function.update a (16 : Reg) (a 11 + a 6)
  let c := Function.update b (15 : Reg) (m (b 16).val)
  have add : Runs pub macros (.binary .add 16 11 6) a m [tick w] b m :=
    Runs.localStep m rfl rfl
  have load := Runs.load pub macros 15 16 b m
  have addr : (b 16).val = L.starbase + x := by
    change (Function.update a (16 : Reg) _ 16).val = _
    rw [Function.update_self, Fin.val_add]
    change (readings a 11 + readings a 6) % (2^w) = _
    rw [ready.starbase, ready.cursor, Nat.mod_eq_of_lt hb]
  have actual : c 14 = m (livePinAddress L.teams L.literal L.link x) := by
    simpa (config := { decide := true }) [c, b] using (Fin.ext read : a 14 = _)
  have refVal : c 15 = m (L.starbase+x) := by simp [c, addr]
  constructor
  · rintro ⟨fs, u, mu, both⟩
    obtain ⟨gs, tail⟩ := afterDet first (by decide) both
    obtain ⟨ks, tail⟩ := afterDet add (by decide) tail
    obtain ⟨js, tail⟩ := afterDet load (by decide) tail
    change Runs _ _ (.seq (requireEq 14 15) (.binary .add 6 6 1)) c m _ _ _ at tail
    cases tail with
    | atom hc => cases hc
    | seq chk _ => exact actual.symm.trans ((requireEq_sound chk).trans refVal)
  · intro eqWord
    have same : c 14 = c 15 := actual.trans (eqWord.trans refVal.symm)
    have chk : Runs pub macros (requireEq 14 15) c m [tick w, tick w] c m :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    let t := Function.update c (6 : Reg) (c 6 + c 1)
    have inc : Runs pub macros (.binary .add 6 6 1) c m [tick w] t m := Runs.localStep _ rfl rfl
    refine ⟨_, t, first.seq (add.seq (load.seq (chk.seq inc))), ?_⟩
    have hcursor : (a 6).val = x := ready.cursor
    have hone : (a 1).val = 1 := ready.one
    cases ready
    constructor <;> simp_all (config := { decide := true }) [t, c, b, readings,
      Fin.val_add, Nat.mod_eq_of_lt hx]

/-- If the actual live pin equals the advised reference word, the native step returns
with the cursor advanced and its tick cost bounded by the fixed code size. -/
theorem identityPinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w)
    (he : m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) :
    ∃ es t, Runs pub macros identityPinStep s m es t m ∧
      traceCost es ≤ identityPinStep.slots ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,post⟩ := (compareOne L x pub macros m s h hl ha hb hx).2 he
  exact ⟨es,t,r,r.cost_le_slots (by decide),post⟩

/-- Every returning comparison confirms equality at the actual addresses, preserves
all memory and advances the cursor exactly once within the same fixed tick bound. -/
theorem identityPinStep_sound (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) {es t mt}
    (r : Runs pub macros identityPinStep s m es t mt) :
    m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) ∧
      mt = m ∧ Ready L (x+1) t ∧ traceCost es ≤ identityPinStep.slots := by
  obtain ⟨necessity, sufficient⟩ := compareOne L x pub macros m s h hl ha hb hx
  have same := necessity ⟨_, _, _, r⟩
  obtain ⟨fs,u,rr,post⟩ := sufficient same
  obtain ⟨_,rfl,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨same, rfl, post, r.cost_le_slots (by decide)⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketLayout
section
/-! # Physical arrays of the per-cell sparse input interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

/-- Bases of the source quadruples, two-word cell headers, output triples and
one writable cursor per cell. All counts are in words or records as indicated. -/
structure Layout where
  /-- Base address of the four-word input records, each carrying a cell index and three payload words. -/
  quads : ℕ
  /-- Number of input records to distribute among the cells. -/
  rows : ℕ
  /-- Number of cell buckets in the directory. -/
  cells : ℕ
  /-- Base address of the two-word headers holding each cell’s start and record count. -/
  pairs : ℕ
  /-- Base address of the three-word payload records after stable grouping by cell. -/
  triples : ℕ
  /-- Base address of the writable cursor for each cell during the distribution pass. -/
  cursors : ℕ

/-- Half-open disjoint address ranges, allowing either physical order. -/
def apart (a width b size : ℕ) : Prop := a+width ≤ b ∨ b+size ≤ a

/-- Exact allocated extents, including the zero-row and zero-cell cases. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  literals : 4 < 2^w
  rowCount : l.rows < 2^w
  cellCount : l.cells < 2^w
  quadEnd : l.quads+4*l.rows ≤ 2^w
  pairEnd : l.pairs+2*l.cells ≤ 2^w
  tripleEnd : l.triples+3*l.rows ≤ 2^w
  cursorEnd : l.cursors+l.cells ≤ 2^w
  qp : apart l.quads (4*l.rows) l.pairs (2*l.cells)
  qt : apart l.quads (4*l.rows) l.triples (3*l.rows)
  qc : apart l.quads (4*l.rows) l.cursors l.cells
  pt : apart l.pairs (2*l.cells) l.triples (3*l.rows)
  pc : apart l.pairs (2*l.cells) l.cursors l.cells
  tc : apart l.triples (3*l.rows) l.cursors l.cells

/-- Six persistent register values for all three stable counting-sort passes. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 2 = l.quads ∧ z.reg 3 = l.rows ∧ z.reg 4 = l.cells ∧
    z.reg 5 = l.pairs ∧ z.reg 6 = l.triples ∧ z.reg 7 = l.cursors

/-- The input emission has produced these sparse positive intervals, in public
occurrence order. Positivity of their lengths is checked by the producer. -/
structure Layout.Input (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (payload : Fin l.rows → Fin 3 → ℕ) (mem : ℕ → ℕ) : Prop where
  cell : ∀ i, mem (l.quads+4*i.val) = (tag i).val
  field : ∀ i j, mem (l.quads+4*i.val+1+j.val) = payload i j

/-- Writes within disjoint half-open arrays cannot alter the same address. -/
theorem apart_ne {a b w v i j : ℕ} (h : apart a w b v) (hi : i < w) (hj : j < v) : a+i ≠ b+j := by
  rcases h with h|h <;> omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketPrefixSteps
section
/-! # Native histogram and prefix-scan instructions for sparse interval rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The count field in the header is one word after the start field. -/
def Layout.countAddr (l : Layout) (c : ℕ) := l.pairs + (c+c) + 1

/-- The first word of a cell header holds its exclusive prefix. -/
def Layout.startAddr (l : Layout) (c : ℕ) := l.pairs + (c+c)

/-- All caller-visible register values and all memory outside the two writable arrays survive. -/
structure Layout.Preserved (l : Layout) (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  frame : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
    (a < l.cursors ∨ l.cursors+l.cells ≤ a) → z.mem a = before.mem a

/-- Postcondition after counting and exclusive prefixing, before stable scatter. -/
structure Layout.PrefixReady (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (before z : NatState) : Prop extends l.Preserved before z where
  counts : ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c
  starts : ∀ c : Fin l.cells, z.mem (l.startAddr c.val) = start tag c.val
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val

/-- One cell's histogram entry is zeroed before the input scan. -/
def clearStep : Code := .block [
  .constant 11 1, .constant 12 0, .binary .add 13 10 10, .binary .add 13 5 13,
  .binary .add 13 13 11, .store 13 12, .binary .add 10 10 11]

/-- Read the cell from a four-word row and increment the selected histogram word. -/
def countStep : Code := .block [
  .constant 11 1, .constant 12 4, .binary .mul 13 12 10, .binary .add 13 2 13, .load 14 13,
  .binary .add 13 14 14, .binary .add 13 5 13, .binary .add 13 13 11, .load 14 13,
  .binary .add 14 14 11, .store 13 14, .binary .add 10 10 11]

/-- Install the exclusive prefix in the header and cursor, then add this cell's count. -/
def scanStep : Code := .block [
  .constant 11 1, .binary .add 12 10 10, .binary .add 12 5 12, .binary .add 13 12 11,
  .load 13 13, .store 12 15, .binary .add 14 7 10, .store 14 15,
  .binary .add 15 15 13, .binary .add 10 10 11]

private theorem ready_fixed (l : Layout) {z : NatState} (h : l.Ready z) (c : Code)
    (pub : Arg → ℕ) (keep : c.protects 8 = true) : l.Ready (c.fixedEval pub z) := by
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨(c.fixedEval_protected pub z keep 2 (by decide)).trans h2,
    (c.fixedEval_protected pub z keep 3 (by decide)).trans h3,
    (c.fixedEval_protected pub z keep 4 (by decide)).trans h4,
    (c.fixedEval_protected pub z keep 5 (by decide)).trans h5,
    (c.fixedEval_protected pub z keep 6 (by decide)).trans h6,
    (c.fixedEval_protected pub z keep 7 (by decide)).trans h7⟩

/-- A protected fragment whose writes stay in the two working arrays preserves the caller. -/
theorem preserved_fixed {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (c : Code) (pub : Arg → ℕ) (keep : c.protects 8 = true)
    (unchanged : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
      (a < l.cursors ∨ l.cursors+l.cells ≤ a) → (c.fixedEval pub z).mem a = z.mem a) :
    l.Preserved before (c.fixedEval pub z) := by
  exact ⟨ready_fixed _ p.ready c pub keep, (c.fixedEval_protected pub z keep 0 (by decide)).trans p.root,
    fun a hp hc => (unchanged a hp hc).trans (p.frame a hp hc)⟩

/-- Clearing a cell executes within its straight-line slot bound, with exactly one memory write. -/
theorem clearStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (c : Fin l.cells)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val) :
    BoundedRun pub mac clearStep s m clearStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr c.val) 0) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have bounds := fit.pairEnd
  have cap := fit.cellCount
  have hi := c.isLt
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, idx]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (clearStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr c.val) 0 := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr c.val by unfold Layout.countAddr; omega)]
  · change (clearStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- A prefix cursor cannot exceed the total number of input records. -/
theorem prior_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) (i : ℕ) (c : Fin cells) :
    prior tag i c ≤ n := by
  simpa only [prior, Crossing.Profile.prefixCount, Fintype.card_fin] using ((Crossing.Profile.positions tag c).filter (fun j => j.val < i)).card_le_univ

/-- Each input step increments its cell in place, preserving the source quadruples. -/
theorem countStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (i : Fin l.rows) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = i.val)
    (cell : readings m (l.quads+4*i.val) = (tag i).val)
    (seen : readings m (l.countAddr (tag i).val) = prior tag i.val (tag i)) :
    BoundedRun pub mac countStep s m countStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = i.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr (tag i).val) (prior tag i.val (tag i)+1)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = i.val at idx
  have quad : z.reg 2 = l.quads := p.ready.1
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  change z.mem (l.quads+4*i.val) = (tag i).val at cell
  change z.mem (l.pairs+((tag i).val+(tag i).val)+1) = _ at seen
  have bQ := fit.quadEnd
  have bP := fit.pairEnd
  have bR := fit.rowCount
  have bL := fit.literals
  have hi := i.isLt
  have hc := (tag i).isLt
  have lim := prior_le_rows tag (i.val+1) (tag i)
  rw [prior_step, ite_eq_left rfl] at lim
  have safe : countStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, quad, pair, idx, cell, seen]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (countStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (countStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr (tag i).val) (prior tag i.val (tag i)+1) := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, quad, pair, idx, cell, seen, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr (tag i).val by unfold Layout.countAddr; omega)]
  · change (countStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- Every cell prefix is bounded by the total histogram. -/
theorem start_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) {k : ℕ} (hk : k ≤ cells) :
    start tag k ≤ n := by
  apply le_trans (b := start tag cells) _ (le_of_eq (start_end tag))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk) (fun _ _ _ => Nat.zero_le _)

/-- A prefix step publishes both starting addresses and advances the accumulator. -/
theorem scanStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (c : Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val)
    (acc : (s 15).val = start tag c.val) (seen : readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac scanStep s m scanStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧ z.reg 15 = start tag (c.val+1) ∧
      z.mem = Function.update (Function.update (readings m) (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  change z.reg 15 = start tag c.val at acc
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have curs : z.reg 7 = l.cursors := p.ready.2.2.2.2.2
  change z.mem (l.pairs+(c.val+c.val)+1) = _ at seen
  have bP := fit.pairEnd
  have bC := fit.cursorEnd
  have bN := fit.cellCount
  have bR := fit.rowCount
  have hi := c.isLt
  have sumFits := start_le_rows tag (k := c.val+1) c.isLt
  rw [start_step tag c] at sumFits
  have safe : scanStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, curs, idx, seen, acc]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (scanStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (scanStep.fixedEval (readings pub) z).mem =
      Function.update (Function.update z.mem (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val) := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, curs, idx, acc, Layout.startAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp hcur => ?_), ?_, ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.cursors+c.val by omega),
      Function.update_of_ne (show a ≠ l.startAddr c.val by unfold Layout.startAddr; omega)]
  · change (scanStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]
  · change (scanStep.fixedEval (readings pub) z).reg 15 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, seen, acc, start_step tag c]

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketLoop
section
/-! # Running a native counting-sort pass over its actual finite input bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the actual loop index at zero; the pass body advances it by one. -/
def forEach (idx limit : Reg) (step : Code) : Code :=
  (Code.constant idx 0).seq (.whileLt idx limit step)

/-- Execute a complete bounded native pass with a common constant row charge. -/
theorem forEach_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (idx limit : Reg) (step : Code) (n ticks : ℕ) (I : ℕ → NatState → Prop)
    (s : Bank w) (m : Memory w)
    (init : I 0 ((Code.constant idx 0).fixedEval (readings pub) (.ofWords s m)))
    (fields : ∀ i z, I i z → z.reg idx = i ∧ z.reg limit = n)
    (advance : ∀ i : Fin n, ∀ t : Bank w, ∀ mt : Memory w, I i.val (.ofWords t mt) →
      BoundedRun pub macros step t mt ticks (I (i.val+1))) :
    BoundedRun pub macros (forEach idx limit step) s m (2+n*(ticks+1)) (I n) := by
  have zero := (Code.constant idx 0).runFixed pub macros s m (by
    simp [Code.fixedSafe,Code.safeReadOnly])
  obtain ⟨es,t,mt,first,hcost,eq⟩ := zero
  obtain ⟨fs,u,mu,rest,done,sc⟩ := Transmission.loop_runs idx limit step n (fun _ => ticks)
    (fun i t mt => I i (.ofWords t mt)) (fun i t mt => fields i (.ofWords t mt))
    (fun i hi t mt h => by obtain ⟨fs,u,mu,hr,ht,hp⟩ := advance ⟨i,hi⟩ t mt h; exact ⟨fs,u,mu,hr,hp,ht⟩)
    0 (Nat.zero_le _) t mt (eq ▸ init)
  refine ⟨es++fs,u,mu,.seq first rest,?_,done⟩
  change traceCost es ≤ 1 at hcost
  rw [Transmission.cost_append]
  simp only [Nat.Ico_zero_eq_range,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at sc
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketScatterStep
section
/-! # The fixed ordinary word-RAM scatter of one sparse interval triple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the four source words before storing the three payload words. The cell
cursor is the next record index inside its stable bucket. -/
def scatterStep : Code := .block [
  .constant 24 4,.binary .mul 14 24 13,.binary .add 14 2 14,.load 15 14,
  .binary .add 16 7 15,.load 17 16,.constant 24 3,.binary .mul 18 24 17,.binary .add 18 6 18,
  .constant 11 1,.binary .add 14 14 11,.load 19 14,.binary .add 14 14 11,.load 20 14,
  .binary .add 14 14 11,.load 21 14,
  .store 18 19,.binary .add 18 18 11,.store 18 20,.binary .add 18 18 11,.store 18 21,
  .binary .add 17 17 11,.store 16 17,.binary .add 13 13 11]

/-- The complete shared memory image of one iteration. -/
def scatterWrites (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update mem base (p 0))
    (base+1) (p 1)) (base+2) (p 2)) cursor next

private theorem fit_addresses {l : Layout} {w : ℕ} (fit : l.Fits w) (i next : Fin l.rows) (c : Fin l.cells) :
    l.quads+4*i.val+3 < 2^w ∧ l.triples+3*next.val+2 < 2^w ∧ l.cursors+c.val < 2^w := by
  have hi := i.isLt; have hn := next.isLt; have hc := c.isLt
  obtain ⟨_,_,_,q,_,t,u,_⟩ := fit
  omega

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)

/-- Actual bounded native execution of one scatter row. All persistent registers
and all memory outside its four stores retain their previous values. -/
theorem scatterStep_run (fit : l.Fits w) (i : Fin l.rows) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i.val)
    (input : l.Input tag payload (readings m))
    (cursor : readings m (l.cursors+(tag i).val) = (dest tag i).val) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun z =>
      z.reg 13 = i.val+1 ∧ (∀ j : Reg, j.val < 10 → z.reg j = (s j).val) ∧
      z.mem = scatterWrites (readings m) (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
        ((dest tag i).val+1) (payload i)) := by
  obtain ⟨hq,_,_,_,ht,hc⟩ := ready
  change readings s 2 = l.quads at hq
  change readings s 6 = l.triples at ht
  change readings s 7 = l.cursors at hc
  change readings s 13 = i.val at idx
  have tagRead := input.cell i
  have f0 : readings m (l.quads+(4*i.val+1)) = payload i 0 := by simpa [Nat.add_assoc] using input.field i 0
  have f1 : readings m (l.quads+(4*i.val+2)) = payload i 1 := by simpa [Nat.add_assoc] using input.field i 1
  have f2 : readings m (l.quads+(4*i.val+3)) = payload i 2 := by simpa [Nat.add_assoc] using input.field i 2
  obtain ⟨qin,tin,cin⟩ := fit_addresses fit i (dest tag i) (tag i)
  have rowFit := fit.rowCount
  have dw := (dest tag i).isLt
  have iw := i.isLt
  have cw := fit.literals
  have hw : w ≠ 0 := by rintro rfl; norm_num at cw
  have safe : scatterStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,NatState.ofWords,addressOp,addressOpFits,hq,ht,hc,idx,tagRead,cursor,hw]
    repeat' apply And.intro <;> omega
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,fun j hj => scatterStep.fixedEval_protected (readings pub) (.ofWords s m) (by decide : scatterStep.protects 10 = true) j hj,?_⟩
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,idx]
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,hq,ht,hc,idx,tagRead,cursor,f0,f1,f2,scatterWrites,Nat.add_assoc]

end FragmentBucket

end BorderVNP
end Computability
end OAI
end
end
