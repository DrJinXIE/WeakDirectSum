module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G003
public import OAI.Compact.P011
public import OAI.Compact.P007
public import Mathlib.Tactic.Linarith
public import OAI.Compact.P013
public import OAI.Compact.P017
public import OAI.Fused.B0104
public import Mathlib.Tactic.DeriveFintype
public import OAI.Grouped.G002
public import Mathlib.Data.Fintype.Sigma
public import OAI.Compact.P005

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0157
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryControl
section
/-!
# The finite control for scanning sorted records and both endpoint fields

At each record the previous and current bit streams pass through the same
five field loops. The saved current bits are restored to the predecessor
stack before the next record. At an outgoing interior edge the right-hand
stream comes from the sent field. A missing edge requires all of its bits
to be zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

/-- Stack ports for the sorted block, predecessor, sent record, field width, saved bits, and
slot count. -/
inductive Port where
  | block | previous | sent | width | widthBack | saved | slots
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Select an adjacent-row read check or an outgoing-edge equality check. -/
inductive Mode where
  | row | edge
  deriving DecidableEq

instance : Fintype Mode := derive_fintype% _

/-- Control of the boundary pass, carrying accumulated validity through record scans,
restoration, and endpoint checks. -/
inductive Phase where
  | start
  | checkPrev (ok : Bool)
  | keepPrev (ok bit : Bool)
  | next (ok : Bool)
  | field (mode : Mode) (index : Fin 5) (ok : Bool) (phase : Field.State Flags)
  | restoreSlot (mode : Mode) (ok : Bool)
  | putSlot (mode : Mode) (ok bit : Bool)
  | checkSent (ok : Bool)
  | done (ok : Bool)
  deriving Fintype

/-- Assemble the seven boundary stacks from their bit lists. -/
def store (block previous sent width widthBack saved slots : List Bool) : Stacks Port
  | .block => block
  | .previous => previous
  | .sent => sent
  | .width => width
  | .widthBack => widthBack
  | .saved => saved
  | .slots => slots

/-- Route a field scanner to the predecessor on the left and to the block or sent field on the
right according to the mode. -/
def fieldPorts (m : Mode) : Field.Port → Port
  | .width => .width
  | .widthBack => .widthBack
  | .left => .previous
  | .right => if m = .row then .block else .sent
  | .saved => .saved

theorem fieldPorts_injective (m : Mode) : Function.Injective (fieldPorts m) := by
  intro x y he
  cases m <;> cases x <;> cases y <;> simp_all [fieldPorts]

/-- Advance to the next of five fields, or latch the row or edge check and start restoring the
slot. -/
def afterField (m : Mode) (j : Fin 5) (ok : Bool) (f : Flags) : Phase :=
  if h : j.val+1 < 5 then .field m ⟨j.val+1, h⟩ ok (.tick f)
  else .restoreSlot m (ok && if m = .row then checked f else equalChecked f)

/-- Choose one of four fixed controls using the site's endpoint flags.
Neither the width nor the slot count occurs in the control type. -/
def code (hasPredecessor hasSuccessor : Bool) : StackCode Port Phase
  | .start => .goto (if hasPredecessor then .next true else .checkPrev true)
  | .checkPrev ok => .pop .previous fun b ↦ b.elim (.restoreSlot .row ok) (fun x ↦ .keepPrev (ok && !x) x)
  | .keepPrev ok x => .push .saved x (.checkPrev ok)
  | .next ok => .pop .slots fun b ↦ b.elim
      (if hasSuccessor then .field .edge 0 ok (.tick initial) else .checkSent ok)
      (fun _ ↦ .field .row 0 ok (.tick initial))
  | .field m j ok (.done f) => .goto (afterField m j ok f)
  | .field m j ok q => (Field.code (stepField j) q).rename (fieldPorts m) (.field m j ok)
  | .restoreSlot m ok => .pop .saved fun b ↦ b.elim (if m = .row then .next ok else .done ok)
      (fun x ↦ .putSlot m ok x)
  | .putSlot m ok x => .push .previous x (.restoreSlot m ok)
  | .checkSent ok => .pop .sent fun b ↦ b.elim (.done ok) (fun x ↦ .checkSent (ok && !x))
  | .done ok => .halt ok

theorem update_store (b p s w r t n v : List Bool) (k : Port) :
    Function.update (store b p s w r t n) k v = match k with
      | .block => store v p s w r t n
      | .previous => store b v s w r t n
      | .sent => store b p v w r t n
      | .width => store b p s v r t n
      | .widthBack => store b p s w v t n
      | .saved => store b p s w r v n
      | .slots => store b p s w r t v := by
  funext i
  cases k <;> cases i <;> rfl

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryRecord
section
/-!
# Scanning the five fields of a boundary record

The same field subroutine serves both the adjacent-row check and the outgoing
edge check. After the fifth return the saved stack contains the whole current
record in reverse order, ready for restoration as the next predecessor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

/-- In row mode the right stream is the remaining block. In edge mode it is
the outgoing message. The other stream is left untouched by the field pass. -/
def recordView (m : Mode) (left right other width widthBack saved slots : List Bool) : Stacks Port :=
  match m with
  | .row => store right left other width widthBack saved slots
  | .edge => store other left right width widthBack saved slots

private theorem install_recordView (m : Mode) (left right other width widthBack saved slots : List Bool) :
    installStacks (fieldPorts m) (recordView m [] [] other [] [] [] slots)
      (Field.store width widthBack left right saved) =
    recordView m left right other width widthBack saved slots := by
  funext k
  by_cases hk : ∃ j, fieldPorts m j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [installStacks_at (fieldPorts_injective m)]
    cases m <;> cases j <;> rfl
  · rw [installStacks_outside _ _ (not_exists.mp hk)]
    cases m <;> cases k <;> first
      | rfl
      | exact (hk ⟨.left, rfl⟩).elim
      | exact (hk ⟨.right, rfl⟩).elim
      | exact (hk ⟨.width, rfl⟩).elim
      | exact (hk ⟨.widthBack, rfl⟩).elim
      | exact (hk ⟨.saved, rfl⟩).elim

private theorem field_fold (j : Fin 5) (f : Flags) (xs ys : List Bool) :
    Field.fold (stepField j) f xs ys = foldField j f xs ys := by
  induction xs generalizing f ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => exact ih _ _

private theorem field_run (hasPrev hasNext : Bool) (m : Mode) (j : Fin 5) (ok : Bool)
    (f : Flags) {w : ℕ} (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (7*w+3) (.field m j ok (.tick f))
      (recordView m (BurstRAM.wordBits (a j) ++ leftTail) (BurstRAM.wordBits (b j) ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (afterField m j ok (foldField j f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((BurstRAM.wordBits (b j)).reverse ++ saved) slots) := by
  have h := Field.runs (stepField j) f (BurstRAM.wordBits (a j)) (BurstRAM.wordBits (b j))
    leftTail rightTail saved (by simp)
  have linked := h.lift (target := code hasPrev hasNext) (fieldPorts m) (fieldPorts_injective m)
    (.field m j ok) (recordView m [] [] other [] [] [] slots) (by
      intro q hq
      cases q <;> first | rfl | contradiction)
  simp only [BurstRAM.length_wordBits, install_recordView, field_fold] at linked
  exact linked.trans (.cons (.goto rfl) (.nil ..))

private theorem recordBytes_fields {w : ℕ} (a : RawSlot w) :
    recordBytes a = BurstRAM.wordBits (a 0) ++ (BurstRAM.wordBits (a 1) ++
      (BurstRAM.wordBits (a 2) ++ (BurstRAM.wordBits (a 3) ++ BurstRAM.wordBits (a 4)))) := by
  rw [recordBytes, recordWords, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

/-- A whole record takes five field scans, including one continuation jump
per field. The last continuation chooses the check for the active mode. -/
theorem record_run (hasPrev hasNext : Bool) (m : Mode) (ok : Bool) {w : ℕ}
    (a b : RawSlot w) (leftTail rightTail other saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (5 * (7*w+3)) (.field m 0 ok (.tick initial))
      (recordView m (recordBytes a ++ leftTail) (recordBytes b ++ rightTail)
        other (List.replicate w true) [] saved slots)
      (.restoreSlot m (ok && if m = .row then checked (foldRecord a b) else equalChecked (foldRecord a b)))
      (recordView m leftTail rightTail other (List.replicate w true) []
        ((recordBytes b).reverse ++ saved) slots) := by
  let n := 7*w+3
  rw [show 5 * (7*w+3) = n + (n + (n + (n + n))) by omega]
  simp only [recordBytes_fields, List.append_assoc, List.reverse_append, foldRecord,
    show List.finRange 5 = [0, 1, 2, 3, 4] from rfl, foldFields]
  refine (field_run hasPrev hasNext m 0 ok initial a b _ _ other saved slots).trans ?_
  refine (field_run hasPrev hasNext m 1 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 2 ok _ a b _ _ other _ slots).trans ?_
  refine (field_run hasPrev hasNext m 3 ok _ a b _ _ other _ slots).trans ?_
  exact field_run hasPrev hasNext m 4 ok _ a b leftTail rightTail other _ slots

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryEnds
section
/-!
# Restoring a record and checking zero boundary messages

The incoming edge check saves each inspected bit so that the usual restore
loop reconstructs the predecessor. The outgoing edge check consumes its
message. Each check accumulates the zero test in a single control bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

local macro "boundary_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, update_store, List.head?_cons, List.tail_cons, List.head?_nil,
    List.tail_nil, Option.elim_some, Option.elim_none])

/-- Return the saved slot to the predecessor stack, reversing the order in
which its bits were pushed during the scan. -/
theorem restoreSlot_runs (hasPrev hasNext : Bool) (m : Mode) (ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (2 * saved.length + 1) (.restoreSlot m ok)
      (store block previous sent width widthBack saved slots)
      (if m = .row then .next ok else .done ok)
      (store block (saved.reverse ++ previous) sent width widthBack [] slots) := by
  induction saved generalizing previous with
  | nil => boundary_step; exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    boundary_step
    boundary_step
    exact ih (b :: previous)

/-- Check an incoming boundary message and save the inspected bits. -/
theorem checkPrev_runs (hasPrev hasNext ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (2 * previous.length + 1) (.checkPrev ok)
      (store block previous sent width widthBack saved slots)
      (.restoreSlot .row (ok && previous.all (!·)))
      (store block [] sent width widthBack (previous.reverse ++ saved) slots) := by
  induction previous generalizing saved ok with
  | nil =>
    simp only [List.all_nil, Bool.and_true]
    boundary_step
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.all_cons, ← Bool.and_assoc]
    boundary_step
    boundary_step
    exact ih (ok && !b) (b :: saved)

/-- Check an outgoing boundary message and consume its bit stream. -/
theorem checkSent_runs (hasPrev hasNext ok : Bool)
    (block previous sent width widthBack saved slots : List Bool) :
    StackRuns (code hasPrev hasNext) (sent.length + 1) (.checkSent ok)
      (store block previous sent width widthBack saved slots)
      (.done (ok && sent.all (!·))) (store block previous [] width widthBack saved slots) := by
  induction sent generalizing ok with
  | nil =>
    simp only [List.all_nil, Bool.and_true]
    boundary_step
    exact .nil ..
  | cons b bs ih =>
    simp only [List.length_cons, List.all_cons, ← Bool.and_assoc]
    boundary_step
    exact ih (ok && !b)

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundary
section
/-!
# Finite stack execution of the local predecessor and last-record checks

The sorted input is a contiguous sequence of five-word slots. Each interior
endpoint contributes its raw five-word last-record field. The machine tests
a clamped field for zero on missing edges. Width and slot count come from
unary stacks. Every field loop takes the same number of instructions on
arbitrary data, including after a failure has been latched.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary

open RAMBoundary

variable {w : ℕ}

abbrev tally (n : ℕ) := List.replicate n true

private theorem scanRows (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) (ok : Bool) :
    let result := rows previous xs ok
    StackRuns (code hp hs) (xs.length * (45*w+17)) (.next ok)
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (tally w) [] [] (tally xs.length))
      (.next result.2) (store [] (recordBytes result.1) (recordBytes sent) (tally w) [] [] []) := by
  induction xs generalizing previous ok with
  | nil =>
    simp only [rows, List.length_nil, Nat.zero_mul]
    exact .nil ..
  | cons current xs ih =>
    let n := tally xs.length
    let ok' := ok && checked (foldRecord previous current)
    have hr := record_run hp hs .row ok previous current [] (blockBytes xs) (recordBytes sent) [] n
    simp only [recordView, List.append_nil, ite_true] at hr
    have ht := restoreSlot_runs hp hs .row ok' (blockBytes xs) [] (recordBytes sent) (tally w) []
      (recordBytes current).reverse n
    simp only [ite_true, List.reverse_reverse, List.append_nil, List.length_reverse, length_recordBytes] at ht
    have hnext : StackRuns (code hp hs) 1 (.next ok)
        (store (blockBytes (current :: xs)) (recordBytes previous) (recordBytes sent)
          (tally w) [] [] (true :: n))
        (.field .row 0 ok (.tick initial))
        (store (recordBytes current ++ blockBytes xs) (recordBytes previous)
          (recordBytes sent) (tally w) [] [] n) := by
      refine .cons (.pop rfl) ?_
      simp only [store, update_store, List.head?_cons, List.tail_cons, Option.elim_some]
      exact .nil ..
    have h := ((hnext.trans hr).trans ht).trans (ih current ok')
    change StackRuns _ ((xs.length+1)*(45*w+17)) _ _ _ _
    rw [show (xs.length+1)*(45*w+17) =
      1 + 5*(7*w+3) + (2*(5*w)+1) + xs.length*(45*w+17) by rw [Nat.add_mul, Nat.one_mul]; omega]
    exact h

theorem finish (hp hs : Bool) (last sent : RawSlot w) (ok : Bool) :
    StackRuns (code hp hs) (if hs then 45*w+17 else 5*w+2) (.next ok)
      (store [] (recordBytes last) (recordBytes sent) (tally w) [] [] [])
      (.done (ok && if hs then equalChecked (foldRecord last sent) else (recordBytes sent).all (!·)))
      (store [] (recordBytes (if hs then sent else last)) [] (tally w) [] [] []) := by
  cases hs with
  | false =>
    have h := checkSent_runs hp false ok [] (recordBytes last) (recordBytes sent) (tally w) [] [] []
    simp only [length_recordBytes] at h
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none,
      Bool.false_eq_true, ite_false] using h
  | true =>
    let ok' := ok && equalChecked (foldRecord last sent)
    have hr := record_run hp true .edge ok last sent [] [] [] [] []
    simp only [recordView, List.append_nil, reduceCtorEq, ite_false] at hr
    have ht := restoreSlot_runs hp true .edge ok' [] [] [] (tally w) [] (recordBytes sent).reverse []
    simp only [reduceCtorEq, ite_false, List.reverse_reverse, List.append_nil, List.length_reverse,
      length_recordBytes] at ht
    have h := hr.trans ht
    simp only [ite_true]
    rw [show 45*w+17 = (5*(7*w+3)+(2*(5*w)+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, update_store, List.head?_nil, List.tail_nil, Option.elim_none, ite_true] using h

theorem start (hp hs : Bool) (previous sent : RawSlot w) (block slots : List Bool) :
    let s := store block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    StackRuns (code hp hs) (1 + if hp then 0 else 20*w+2) .start s
      (.next (hp || (recordBytes previous).all (!·))) s := by
  cases hp with
  | true => exact .cons (.goto rfl) (.nil ..)
  | false =>
    have h₁ := checkPrev_runs false hs true block (recordBytes previous) (recordBytes sent) (tally w) [] [] slots
    simp only [length_recordBytes, Bool.true_and, List.append_nil] at h₁
    have h₂ := restoreSlot_runs false hs .row ((recordBytes previous).all (!·)) block []
      (recordBytes sent) (tally w) [] (recordBytes previous).reverse slots
    simp only [ite_true, List.length_reverse, length_recordBytes, List.reverse_reverse, List.append_nil] at h₂
    have h := h₁.trans h₂
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    rw [show 1+(20*w+2) = (2*(5*w)+1+(2*(5*w)+1))+1 by omega]
    exact .cons (.goto rfl) h

/-- Exact number of elementary stack steps, independent of the record bits. -/
def work (hasPredecessor hasSuccessor : Bool) (B w : ℕ) : ℕ :=
  (1 + if hasPredecessor then 0 else 20*w+2) + B*(45*w+17) + if hasSuccessor then 45*w+17 else 5*w+2

theorem work_le (hp hs : Bool) (B w : ℕ) : work hp hs B w ≤ 96*(B+1)*(w+1) := by
  cases hp <;> cases hs <;> simp only [work, ite_true, Bool.false_eq_true, ite_false] <;>
    nlinarith only [Nat.zero_le (B*w), Nat.zero_le B, Nat.zero_le w]

/-- The concrete finite control starts with just the two endpoint fields,
the sorted block, and two unary sizes. It implements all read, outgoing,
and clamping checks. It consumes the sorted block and both scratch stacks
finish empty. -/
theorem runs (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    let result := rows previous xs (hp || (recordBytes previous).all (!·))
    StackRuns (code hp hs) (work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true))
      (.done (decision hp hs previous sent xs))
      (store [] (recordBytes (if hs then sent else result.1)) [] (List.replicate w true) [] [] []) := by
  let ok := hp || (recordBytes previous).all (!·)
  let result := rows previous xs ok
  exact ((start hp hs previous sent (blockBytes xs) (tally xs.length)).trans
    (scanRows hp hs previous sent xs ok)).trans (finish hp hs result.1 sent result.2)

/-- The deterministic pass contributes one accepting path exactly when
the scanned fields pass. The final instruction reads the latched status. -/
theorem path_count (hp hs : Bool) (previous sent : RawSlot w) (xs : List (RawSlot w)) :
    stackPaths (code hp hs) (1 + work hp hs xs.length w) .start
      (store (blockBytes xs) (recordBytes previous) (recordBytes sent) (List.replicate w true) [] []
        (List.replicate xs.length true)) =
      (decision hp hs previous sent xs).toNat := by
  rw [(runs hp hs previous sent xs).paths 1]
  rfl

/-- On a site's actual parsed edge fields the terminal stack program has
one accepting path precisely when the local `checkAt` predicate holds and
the two missing endpoint fields, when present in the physical layout, are zero. -/
theorem path_count_checkAt_iff {B S : ℕ} (hw : 2 ≤ w) (hB : 0 < B)
    (messages : RAMBoundary.Sends S (BurstRAM.Word w)) (v : Fin S)
    (previous sent : RawSlot w) (block : Fin B → RawSlot w)
    (hprev : (RAMSort.parsedSlot hw previous).record = RAMBoundary.receive messages v)
    (hsent : v.val+1 < S → (RAMSort.parsedSlot hw sent).record = RAMBoundary.outgoing messages v) :
    let hp := decide (0 < v.val)
    let hs := decide (v.val+1 < S)
    stackPaths (code hp hs) (1 + work hp hs B w) .start
      (store (blockBytes (List.ofFn block)) (recordBytes previous) (recordBytes sent)
        (List.replicate w true) [] [] (List.replicate B true)) = 1 ↔
      (v.val = 0 → (recordBytes previous).all (!·) = true) ∧
      RAMBoundary.checkAt hB messages v (fun i ↦ (RAMSort.parsedSlot hw (block i)).record) ∧
      (S ≤ v.val+1 → (recordBytes sent).all (!·) = true) := by
  let hp := decide (0 < v.val)
  let hs := decide (v.val+1 < S)
  have hc := path_count hp hs previous sent (List.ofFn block)
  simp only [List.length_ofFn] at hc
  have hedges : (if hs then some (RAMSort.parsedSlot hw sent).record else none) =
      (if v.val+1 < S then some (RAMBoundary.outgoing messages v) else none) := by
    by_cases he : v.val+1 < S <;> simp [hs, he, hsent]
  dsimp only
  rw [hc, Bool.toNat_eq_one, decision_scan hw, hprev, hedges]
  simp only [Bool.and_eq_true, Bool.or_eq_true, hp, hs, decide_eq_true_eq, RAMBoundary.scan_spec hB]
  grind

end RAMTape.Boundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortCompareBits
section
/-!
# Finite bit summaries for physical record comparison

The sorter scans each five-word record from its tag through its probe
ordinal. Within a word, the most recent unequal pair of bits decides the
unsigned order. Only the low two bits and the presence of a higher set bit
matter for tag validation. The summaries therefore use a fixed finite state
space independent of the word width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMSort RAMBoundary TapeWord

/-- A low-order result is retained only while all remaining high bits agree. -/
def orderStep (o : Ordering) (a b : Bool) : Ordering :=
  if a = b then o else if a then .gt else .lt

private def orderWith (a b : ℕ) (tie : Ordering) : Ordering :=
  if a < b then .lt else if b < a then .gt else tie

private theorem order_fold (o : Ordering) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold orderStep o xs ys = orderWith (value xs) (value ys) o := by
  induction xs generalizing ys o with
  | nil => cases ys <;> simp_all [Boundary.Field.fold, orderWith, value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rcases lt_trichotomy (value xs) (value ys) with hlt | he | hgt <;> cases x <;> cases y <;>
        simp [value, orderStep, orderWith] <;> grind

/-- Finite state of one word scan. The bounded tag observations also detect
an all-zero payload word without storing its numerical value. -/
structure WordState where
  /-- Finite tag-decoder state summarizing the bits scanned so far in the left word. -/
  lhs : SuccessorTags.State
  /-- Finite tag-decoder state summarizing the bits scanned so far in the right word. -/
  rhs : SuccessorTags.State
  /-- Unsigned order of the two little-endian prefixes. A later unequal pair of bits supersedes
  the earlier order. -/
  ord : Ordering
  deriving DecidableEq

instance sorterOrderingFintype : Fintype Ordering := ⟨{.lt,.eq,.gt}, fun q ↦ by cases q <;> simp⟩

instance : Fintype WordState := derive_fintype% _

/-- Start a field comparison with both tag decoders empty and the operand words provisionally
equal. -/
def WordState.start : WordState := ⟨.first,.first,.eq⟩

/-- Feed one bit from each operand to its tag decoder and update the unsigned order at this bit
position. -/
def WordState.step (s : WordState) (x y : Bool) : WordState :=
  ⟨SuccessorTags.advance s.lhs x, SuccessorTags.advance s.rhs y, orderStep s.ord x y⟩

private theorem word_fold (s : WordState) (xs ys : List Bool) (h : xs.length = ys.length) :
    Boundary.Field.fold WordState.step s xs ys =
      ⟨xs.foldl SuccessorTags.advance s.lhs, ys.foldl SuccessorTags.advance s.rhs,
        Boundary.Field.fold orderStep s.ord xs ys⟩ := by
  induction xs generalizing ys s with
  | nil => cases ys <;> simp_all [Boundary.Field.fold]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [Boundary.Field.fold, ih _ ys (Nat.succ.inj h)]
      rfl

theorem wordState_spec {w : ℕ} (a b : Word w) :
    let s := Boundary.Field.fold WordState.step WordState.start (wordBits a) (wordBits b)
    SuccessorTags.finish s.lhs = SuccessorTags.Tag.ofNat a.val ∧
      SuccessorTags.finish s.rhs = SuccessorTags.Tag.ofNat b.val ∧
      s.ord = compare a.val b.val := by
  have h : (wordBits a).length = (wordBits b).length := by simp
  simp only [word_fold _ _ _ h, WordState.start, SuccessorTags.finish_fold, order_fold _ _ _ h, value_wordBits, true_and]
  simp only [orderWith, compareOfLessAndEq, compare]
  split_ifs <;> grind

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortDecision
section
/-! # Order and canonicality decisions from the five scanned word fields -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

open BurstRAM RAMBoundary RAMSort RAMSerialization SuccessorTags

/-- Information retained about one field after scanning both words, including each decoded tag
category and their unsigned comparison. -/
structure Observation where
  /-- Tag category assigned to the left word, distinguishing zero, one, two, three and larger
  values. -/
  left : Tag
  /-- Tag category assigned to the right word using the same finite decoder. -/
  right : Tag
  /-- Unsigned ordering of the two field words after the scan completes. -/
  ord : Ordering
  deriving DecidableEq

instance : Fintype Observation := derive_fintype% _

/-- One comparison observation for each of the five fields of the paired records. -/
abbrev RecordInfo := Fin 5 → Observation

/-- Finish both tag decoders and retain the word ordering from the completed field scan. -/
def observe (s : WordState) : Observation := ⟨finish s.lhs, finish s.rhs, s.ord⟩

/-- The five field observations computed directly from two raw records' natural word values. -/
def expected {w : ℕ} (a b : RawSlot w) : RecordInfo := fun i ↦
  ⟨Tag.ofNat (a i).val, Tag.ofNat (b i).val, compare (a i).val (b i).val⟩

theorem observe_fold {w : ℕ} (a b : RawSlot w) (i : Fin 5) :
    observe (Boundary.Field.fold WordState.step WordState.start (BurstRAM.wordBits (a i))
      (BurstRAM.wordBits (b i))) = expected a b i := by
  obtain ⟨hl,hr,ho⟩ := wordState_spec (a i) (b i)
  simp only [observe, expected, hl, hr, ho]

/-- Recognize the three occupied record tags, one through three. -/
def used : Tag → Bool
  | .one | .two | .three => true
  | _ => false

def probe : Tag → Bool
  | .zero | .one => false
  | _ => true

theorem tags (n : ℕ) :
    used (Tag.ofNat n) = decide (0 < n ∧ n ≤ 3) ∧
    (probe (Tag.ofNat n)).toNat = (if 1 < n then 1 else 0) ∧
    (Tag.ofNat n = .zero ↔ n = 0) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | n + 4 =>
    rw [Tag.ofNat_large (by omega)]
    simp [used, probe]

/-- Return the left-first verdict for an unequal comparison and use the supplied secondary
verdict to break equality. -/
def chooseOrder : Ordering → Bool → Bool
  | .lt, _ => true
  | .gt, _ => false
  | .eq, tie => tie

private theorem chooseOrder_compare (a b : ℕ) (tie : Bool) :
    chooseOrder (compare a b) tie = WordCompare.lexBit a b tie := by
  rcases lt_trichotomy a b with hl | he | hg
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, hl, hl.ne]
  · subst b; simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder]
  · simp [compare, compareOfLessAndEq, WordCompare.lexBit, chooseOrder, not_lt_of_gt hg, hg.ne']

/-- The initialized-address flag is between the address and the timestamp.
The value is consulted only after equal timestamp and kind. -/
def leDecision (f : RecordInfo) : Bool :=
  if used (f 0).right then
    if used (f 0).left then
      chooseOrder (f 1).ord (chooseOrder (compare (probe (f 0).left).toNat (probe (f 0).right).toNat)
        (chooseOrder (f 3).ord (chooseOrder (f 4).ord (chooseOrder (f 0).ord (chooseOrder (f 2).ord true)))))
    else false
  else true

/-- On an arbitrary five-word tuple the scan compares the parsed slots,
including the parser's empty value for unknown tags. -/
theorem leDecision_eq {w : ℕ} (hw : 2 ≤ w) (a b : RawSlot w) :
    leDecision (expected a b) = decide (parsedSlot hw a ≤ parsedSlot hw b) := by
  rw [← compareSlots_result, ← compareWords_eq hw a b, WordCompare.compareWords_lex]
  simp only [leDecision, expected, chooseOrder_compare, (tags _).1, (tags _).2.1, decide_eq_true_eq]
  have tail : WordCompare.lexBit (a 2).val (b 2).val true = decide (a 2 ≤ b 2) := by
    by_cases he : (a 2).val = (b 2).val
    · simp [WordCompare.lexBit, he, show a 2 ≤ b 2 from Nat.le_of_eq he]
    · by_cases hl : (a 2).val < (b 2).val
      · simp [WordCompare.lexBit, he, hl, show a 2 ≤ b 2 from hl.le]
      · simp [WordCompare.lexBit, he, hl, show ¬a 2 ≤ b 2 from fun h ↦ by
          change (a 2).val ≤ (b 2).val at h; omega]
  rw [tail]

/-- An occupied tag may carry data fields, while an empty record must have all five fields
zero. -/
def canonical (f : Fin 5 → Tag) : Bool := used (f 0) || decide (∀ j, f j = .zero)

theorem canonical_iff {w : ℕ} (hw : 2 ≤ w) (a : RawSlot w) :
    canonical (fun i ↦ Tag.ofNat (a i).val) = true ↔ ∃ r, (recordFormat hw).words r = a := by
  simp only [canonical, (tags _).1, (tags _).2.2, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
      rcases ht with hi | hr | hw'
      · exact ⟨some ⟨.init,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hi.symm⟩
      · exact ⟨some ⟨.read,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hr.symm⟩
      · exact ⟨some ⟨.write,a 1,a 2,a 3,a 4⟩, funext fun i ↦ by fin_cases i <;> first | rfl | exact Fin.ext hw'.symm⟩
    · exact ⟨none, funext fun j ↦ Fin.ext (h j).symm⟩
  · rintro ⟨_ | ⟨kind,a',v,c,j⟩, rfl⟩
    · exact Or.inr (fun _ ↦ rfl)
    · left
      cases kind with
      | init => change 0 < 1 ∧ 1 ≤ 3; decide
      | read => change 0 < 2 ∧ 2 ≤ 3; decide
      | write => change 0 < 3 ∧ 3 ≤ 3; decide

/-- Check equality of all five fields of the compared records. -/
def equalDecision (f : RecordInfo) : Bool := decide (∀ i, (f i).ord = .eq)

theorem equalDecision_eq {w : ℕ} (a b : RawSlot w) :
    equalDecision (expected a b) = decide (a = b) := by
  apply decide_eq_decide.mpr
  change (∀ i, compare (a i).val (b i).val = .eq) ↔ a = b
  simp only [compare_eq_iff_eq]
  exact ⟨fun h ↦ funext fun i ↦ Fin.ext (h i), fun h i ↦ h ▸ rfl⟩

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortField
section
/-! # Scanning and saving both words of one comparator field -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Sorter

/-- Comparator ports for the two operands, the reversible width counter, saved operand bits,
staging, output block and validity flags. -/
inductive Port where
  | left | right | width | widthBack | savedLeft | savedRight | tmp | next | valid
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Bit-stack contents while a pair of records is scanned, preserved and optionally copied into
the next sorting layer. -/
structure Bank where
  /-- Unread bits of the left record stream. -/
  left : List Bool
  /-- Unread bits of the right record stream. -/
  right : List Bool
  /-- Unary markers limiting the scan of one field to one machine word. -/
  width : List Bool
  /-- Consumed width markers kept for restoring the counter after a field scan. -/
  widthBack : List Bool
  /-- Left operand bits accumulated in reverse order during comparison. -/
  savedLeft : List Bool
  /-- Right operand bits accumulated in reverse order during comparison. -/
  savedRight : List Bool
  /-- Temporary stack used to stage a selected record during the move to the next block. -/
  tmp : List Bool
  /-- Stack accumulating the selected output records for the next sorting layer. -/
  next : List Bool
  /-- Stack of Boolean comparison and format verdicts retained for the final acceptance check. -/
  valid : List Bool

/-- Interpret the named comparator bank as a stack indexed by each physical comparator port. -/
def Bank.stacks (s : Bank) : Stacks Port
  | .left => s.left
  | .right => s.right
  | .width => s.width
  | .widthBack => s.widthBack
  | .savedLeft => s.savedLeft
  | .savedRight => s.savedRight
  | .tmp => s.tmp
  | .next => s.next
  | .valid => s.valid

/-- Replace the bit stack on a single comparator port while retaining the others. -/
def Bank.update (s : Bank) (i : Port) (l : List Bool) : Bank :=
  match i with
  | .left => {s with left := l}
  | .right => {s with right := l}
  | .width => {s with width := l}
  | .widthBack => {s with widthBack := l}
  | .savedLeft => {s with savedLeft := l}
  | .savedRight => {s with savedRight := l}
  | .tmp => {s with tmp := l}
  | .next => {s with next := l}
  | .valid => {s with valid := l}

theorem Bank.update_stacks (s : Bank) (i : Port) (l : List Bool) :
    Function.update s.stacks i l = (s.update i l).stacks := by
  funext j
  cases i <;> cases j <;> rfl

/-- Control for scanning one fixed-width field, comparing and saving its bits, and restoring
the unary width counter. -/
inductive FieldState where
  | tick (s : WordState) | readLeft (s : WordState) | readRight (s : WordState) (x : Bool)
  | saveLeft (s : WordState) (x y : Bool) | saveRight (s : WordState) (y : Bool)
  | mark (s : WordState) | rewind (s : WordState) | restore (s : WordState)
  | done (s : WordState) | reject
  deriving DecidableEq, Fintype

/-- Pop paired operand bits under the unary width counter, update their comparison summary,
save both words and restore the counter. -/
def fieldCode : StackCode Port FieldState
  | .tick s => .pop .width fun mark ↦ mark.elim (.rewind s) fun _ ↦ .readLeft s
  | .readLeft s => .pop .left fun x ↦ x.elim .reject (.readRight s)
  | .readRight s x => .pop .right fun y ↦ y.elim .reject fun b ↦ .saveLeft (s.step x b) x b
  | .saveLeft s x y => .push .savedLeft x (.saveRight s y)
  | .saveRight s y => .push .savedRight y (.mark s)
  | .mark s => .push .widthBack true (.tick s)
  | .rewind s => .pop .widthBack fun mark ↦ mark.elim (.done s) fun _ ↦ .restore s
  | .restore s => .push .width true (.rewind s)
  | .done _ => .halt true
  | .reject => .halt false

local macro "field_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [Bank.stacks, Bank.update_stacks, Bank.update, List.head?_cons, List.tail_cons,
    List.head?_nil, List.tail_nil, Option.elim_some, Option.elim_none])

private theorem readPair (s : WordState) (b : Bank) (x y : Bool) :
    StackRuns fieldCode 6 (.tick s)
      {b with width := true :: b.width, left := x :: b.left, right := y :: b.right}.stacks
      (.tick (s.step x y))
      {b with widthBack := true :: b.widthBack, savedLeft := x :: b.savedLeft, savedRight := y :: b.savedRight}.stacks := by
  field_step
  field_step
  field_step
  field_step
  field_step
  field_step
  exact .nil ..

private theorem collect (s : WordState) (b : Bank) (xs ys : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns fieldCode (6*xs.length+1) (.tick s)
      {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := List.replicate n true}.stacks (.rewind (Boundary.Field.fold WordState.step s xs ys))
      {b with width := [], widthBack := List.replicate (xs.length+n) true, savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight}.stacks := by
  induction xs generalizing s b ys n with
  | nil =>
    have he := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, List.reverse_nil, Nat.zero_add,
      Nat.mul_zero, Boundary.Field.fold]
    field_step; exact .nil ..
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      let c := {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := List.replicate n true}
      have hnext := ih (s.step x y) {b with savedLeft := x :: b.savedLeft, savedRight := y :: b.savedRight}
        ys (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at hnext
      simpa [c, List.replicate_succ, Boundary.Field.fold, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, List.reverse_cons, List.append_assoc] using (readPair s c x y).trans hnext

theorem rewind (s : WordState) (b : Bank) (n : ℕ) :
    StackRuns fieldCode (2*n+1) (.rewind s) {b with widthBack := List.replicate n true}.stacks
      (.done s) {b with width := List.replicate n true ++ b.width, widthBack := []}.stacks := by
  induction n generalizing b with
  | zero =>
    simp only [List.replicate_zero, Nat.mul_zero, List.nil_append]
    field_step; exact .nil ..
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1+1)+1 by omega, List.replicate_succ]
    field_step; field_step
    have hr := ih {b with width := true :: b.width}
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- Both consumed operands remain available on the two saved stacks in
reverse order. The width counter is returned intact. -/
theorem field_runs (s : WordState) (b : Bank) (xs ys : List Bool) (h : xs.length = ys.length) :
    StackRuns fieldCode (8*xs.length+2) (.tick s)
      {b with left := xs ++ b.left, right := ys ++ b.right, width := List.replicate xs.length true, widthBack := []}.stacks (.done (Boundary.Field.fold WordState.step s xs ys))
      {b with width := List.replicate xs.length true, widthBack := [], savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight}.stacks := by
  have hc := collect s b xs ys 0 h
  let endState := Boundary.Field.fold WordState.step s xs ys
  have hr := rewind endState {b with width := [], savedLeft := xs.reverse ++ b.savedLeft, savedRight := ys.reverse ++ b.savedRight} xs.length
  simp only [Nat.add_zero, List.replicate_zero] at hc
  simp only [List.append_nil] at hr
  rw [show 8*xs.length+2 = (6*xs.length+1)+(2*xs.length+1) by omega]
  exact hc.trans hr

end RAMTape.Sorter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowAddressUnary
section
/-! # Converting the sorter’s high-bit-first row offset to a unary count -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRowAddress.Unary

open TapeWord

/-- Stacks for high-bit-first binary input, the unary output and the scratch tally used while
doubling it. -/
inductive Port where | bits | out | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for reading the next bit, doubling the unary accumulator, restoring its marks and
adding the bit. -/
inductive State where
  | read | double (b : Bool) | put₁ (b : Bool) | put₂ (b : Bool)
  | restore (b : Bool) | putBack (b : Bool) | extra | done
  deriving DecidableEq, Fintype

/-- Consume high-order bits first and update the unary offset by doubling and adding the
incoming bit. -/
def code : StackCode Port State
  | .read => .pop .bits fun x => x.elim .done .double
  | .double b => .pop .out fun x => x.elim (.restore b) (fun _ => .put₁ b)
  | .put₁ b => .push .tmp true (.put₂ b)
  | .put₂ b => .push .tmp true (.double b)
  | .restore b => .pop .tmp fun x => x.elim (if b then .extra else .read) (fun _ => .putBack b)
  | .putBack b => .push .out true (.restore b)
  | .extra => .push .out true .read
  | .done => .halt true

/-- Install the remaining binary input and unary encodings of the output and scratch counts. -/
def bank (xs : List Bool) (n k : ℕ) : Stacks Port
  | .bits => xs
  | .out => List.replicate n true
  | .tmp => List.replicate k true

def raw (xs out tmp : List Bool) : Stacks Port
  | .bits => xs
  | .out => out
  | .tmp => tmp

private theorem set_raw (xs out tmp v : List Bool) (p : Port) :
    Function.update (raw xs out tmp) p v = match p with
      | .bits => raw v out tmp
      | .out => raw xs v tmp
      | .tmp => raw xs out v := by
  cases p <;> funext k <;> cases k <;> rfl

local macro "unary_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [raw, List.replicate_succ, List.replicate_zero, List.head?_cons,
    List.head?_nil, List.tail_cons, List.tail_nil, Option.elim_none, Option.elim_some, set_raw])

private theorem double_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (3*n+1) (.double b) (bank xs n k) (.restore b) (bank xs 0 (k+2*n)) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction n generalizing k with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; unary_step; exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    unary_step
    unary_step
    unary_step
    simpa only [List.replicate_zero, List.replicate_succ, show k + (2*n+2) = (k+1+1)+2*n by omega]
      using ih (k+1+1)

private theorem restore_runs (b : Bool) (xs : List Bool) (n k : ℕ) :
    StackRuns code (2*k+1) (.restore b) (bank xs n k) (if b then .extra else .read)
      (bank xs (n+k) 0) := by
  change StackRuns code _ _ (raw xs _ _) _ (raw xs _ _)
  induction k generalizing n with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]; unary_step; exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    unary_step
    unary_step
    simpa only [List.replicate_zero, List.replicate_succ, show n+(k+1) = (n+1)+k by omega] using ih (n+1)

def eval (xs : List Bool) (n : ℕ) : ℕ := xs.foldl (fun a b => 2*a+b.toNat) n

theorem scan (xs : List Bool) (n : ℕ) : ∃ t, t + 7*n ≤ 7*eval xs n + 4*xs.length+1 ∧
    StackRuns code t .read (bank xs n 0) .done (bank [] (eval xs n) 0) := by
  induction xs generalizing n with
  | nil =>
    refine ⟨1, by simp [eval]; omega, ?_⟩
    change StackRuns code 1 _ (raw [] _ _) _ (raw [] _ _)
    unary_step
    exact .nil ..
  | cons b xs ih =>
    obtain ⟨t, ht, tail⟩ := ih (2*n+b.toNat)
    have hd := double_runs b xs n 0
    have hr := restore_runs b xs 0 (2*n)
    simp only [Nat.zero_add] at hd hr
    have start : StackRuns code 1 .read (bank (b :: xs) n 0) (.double b) (bank xs n 0) := by
      change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
      unary_step
      exact .nil ..
    have endStep : StackRuns code b.toNat (if b then .extra else .read)
        (bank xs (2*n) 0) .read (bank xs (2*n+b.toNat) 0) := by
      cases b with
      | false => exact .nil ..
      | true =>
        change StackRuns code 1 _ (raw _ _ _) _ (raw _ _ _)
        unary_step
        exact .nil ..
    refine ⟨_, ?_, (((start.trans hd).trans hr).trans endStep).trans tail⟩
    simp only [eval, List.foldl_cons, List.length_cons] at ht ⊢
    cases b <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem eval_value (xs : List Bool) (n : ℕ) :
    eval xs n = value xs.reverse + 2^xs.length*n := by
  induction xs generalizing n with
  | nil => simp [eval, value]
  | cons b xs ih =>
    change eval xs (2*n+b.toNat) = _
    rw [ih, List.reverse_cons, value_append, List.length_reverse, List.length_cons, pow_succ]
    simp only [value, Nat.mul_zero, Nat.add_zero]
    ring

/-- Convert the possibly toggled row address to the unary count used to fetch its partner
record. -/
def routine : FiniteRoutine Port := FiniteRoutine.ofStackCode code id .read (· == .done)

/-- The accumulator doubles once per bit. Charging each old unary mark to a newly
created mark bounds the total number of stack steps linearly in the final offset. -/
theorem runs (xs : List Bool) : ∃ t ≤ 7*value xs + 4*xs.length+1,
    routine.Runs t (bank xs.reverse 0 0) (bank [] (value xs) 0) := by
  obtain ⟨t, ht, run⟩ := scan xs.reverse 0
  simp only [eval_value, List.reverse_reverse, Nat.mul_zero, Nat.add_zero, List.length_reverse] at ht run
  refine ⟨t, ht, ?_⟩
  exact FiniteRoutine.runs_ofStackCode_framed Function.injective_id rfl rfl
    (fun q h => by simp only [beq_iff_eq] at h; subst q; rfl) run (fun _ => rfl) (fun _ => rfl)
    (fun k h => (h k rfl).elim)

end RAMTape.SortRowAddress.Unary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOffsetsCode
section
/-!
# Fixed stack controls for a physical sorting row counter

The width arrives on a unary stack. Initialization builds a zero word of
that width and restores the width tally. Each advance adds one to the binary
and unary counters. The outgoing carry records when the traversal has reached
the last row, including the one-row case at width zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

/-- Stacks for the unary row width, binary row index, unary row index, temporary bits and
continuation flag. -/
inductive Port | width | index | unary | tmp | again
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control for initializing the binary index from the width, advancing binary and unary row
counts, and recording overflow at the final row. -/
inductive Phase
  | init | zeroBit | saveWidth | restoreWidth | widthMark | start
  | add (carry : Bool) | emit (b carry : Bool)
  | restore (overflow : Bool) | put (b overflow : Bool)
  | next (overflow : Bool) | flag (overflow : Bool)
  | clearIndex | clearUnary | done
  deriving DecidableEq, Fintype

/-- Build a width-sized zero index and execute a carry-propagating row increment while
maintaining its unary copy. -/
def code : StackCode Port Phase
  | .init => .pop .width fun b => b.elim .restoreWidth (fun _ => .zeroBit)
  | .zeroBit => .push .index false .saveWidth
  | .saveWidth => .push .tmp true .init
  | .restoreWidth => .pop .tmp fun b => b.elim .start (fun _ => .widthMark)
  | .widthMark => .push .width true .restoreWidth
  | .start => .push .again true .done
  | .add carry => .pop .index fun b =>
      b.elim (.restore carry) (fun bit => .emit (bit ^^ carry) (bit && carry))
  | .emit b c => .push .tmp b (.add c)
  | .restore ov => .pop .tmp fun b => b.elim (.next ov) (fun bit => .put bit ov)
  | .put b ov => .push .index b (.restore ov)
  | .next ov => .push .unary true (.flag ov)
  | .flag ov => .push .again (!ov) .done
  | .clearIndex => .pop .index fun b => b.elim .clearUnary (fun _ => .clearIndex)
  | .clearUnary => .pop .unary fun b => b.elim .done (fun _ => .clearUnary)
  | .done => .halt true

/-- Install the width, binary index, unary index, scratch and continuation bit lists on the
row-counter ports. -/
def store (w x u tmp again : List Bool) : Stacks Port
  | .width => w
  | .index => x
  | .unary => u
  | .tmp => tmp
  | .again => again

private theorem set_store (w x u t f v : List Bool) (k : Port) :
    Function.update (store w x u t f) k v = match k with
      | .width => store v x u t f
      | .index => store w v u t f
      | .unary => store w x v t f
      | .tmp => store w x u v f
      | .again => store w x u t v := by
  funext j; cases k <;> cases j <;> simp [store]

local macro "offset_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, set_store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none])

/-- Unary encoding of a natural number as that many true bits. -/
abbrev ones (n : ℕ) := List.replicate n true
private abbrev zeros (n : ℕ) := List.replicate n false

private theorem alloc_run (n : ℕ) (x t : List Bool) :
    StackRuns code (3*n+1) .init (store (ones n) x [] t [])
      .restoreWidth (store [] (zeros n ++ x) [] (ones n ++ t) []) := by
  induction n generalizing x t with
  | zero => offset_step; exact .nil ..
  | succ n ih =>
    simp only [Nat.mul_succ]
    change StackRuns code _ _ (store (true :: ones n) x [] t []) _ _
    offset_step; offset_step; offset_step
    simpa only [zeros, ones, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (false :: x) (true :: t)

private theorem width_run (n : ℕ) (w x : List Bool) :
    StackRuns code (2*n+2) .restoreWidth (store w x [] (ones n) []) .done
      (store (ones n ++ w) x [] [] [true]) := by
  induction n generalizing w with
  | zero => offset_step; offset_step; exact .nil ..
  | succ n ih =>
    rw [show 2*(n+1)+2 = (2*n+2)+1+1 by omega]
    change StackRuns code _ _ (store w x [] (true :: ones n) []) _ _
    rw [show ones (n+1) ++ w = ones n ++ true :: w by
      simp [ones, List.replicate_succ', List.append_assoc]]
    offset_step; offset_step
    exact ih (true :: w)

/-- Initialize from the supplied width. -/
theorem initialize_run (h : ℕ) :
    StackRuns code (5*h+3) .init (store (ones h) [] [] [] []) .done
      (store (ones h) (wordBits (0 : Word h)) [] [] [true]) := by
  have h₁ := alloc_run h [] []
  have h₂ := width_run h [] (zeros h)
  simp only [List.append_nil] at h₁ h₂
  simpa only [zeros_wordBits, show 3*h+1+(2*h+2) = 5*h+3 by omega] using h₁.trans h₂

private theorem scan_run (carry : Bool) (w x u t : List Bool) :
    StackRuns code (2*x.length+1) (.add carry) (store w x u t [])
      (.restore (incScan carry x).2) (store w [] u ((incScan carry x).1.reverse ++ t) []) := by
  induction x generalizing carry t with
  | nil => offset_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, incScan, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    offset_step; offset_step
    exact ih (b && carry) ((b ^^ carry) :: t)

private theorem restore_run (ov : Bool) (w x u t : List Bool) :
    StackRuns code (2*t.length+3) (.restore ov) (store w x u t []) .done
      (store w (t.reverse ++ x) (true :: u) [] [!ov]) := by
  induction t generalizing x with
  | nil => offset_step; offset_step; offset_step; exact .nil ..
  | cons b t ih =>
    rw [show 2*(b::t).length+3 = (2*t.length+3)+1+1 by simp [Nat.mul_succ]]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    offset_step; offset_step
    exact ih (b :: x)

/-- Advance both counters and set the continuation flag from the binary carry out. -/
theorem advance_run (w x u : List Bool) :
    StackRuns code (4*x.length+4) (.add true) (store w x u [] []) .done
      (store w (incScan true x).1 (true :: u) [] [!(incScan true x).2]) := by
  have h₁ := scan_run true w x u []
  have h₂ := restore_run (incScan true x).2 w [] u (incScan true x).1.reverse
  simp only [List.append_nil, List.length_reverse, List.reverse_reverse, incScan_length] at h₁ h₂
  simpa only [show 2*x.length+1+(2*x.length+3) = 4*x.length+4 by omega] using h₁.trans h₂

private theorem clear_unary (w u : List Bool) :
    StackRuns code (u.length+1) .clearUnary (store w [] u [] []) .done (store w [] [] [] []) := by
  induction u with
  | nil => offset_step; exact .nil ..
  | cons b u ih => offset_step; exact ih

/-- Clear both counters after the final row. -/
theorem clear_run (w x u : List Bool) :
    StackRuns code (x.length+u.length+2) .clearIndex (store w x u [] []) .done (store w [] [] [] []) := by
  induction x with
  | nil => offset_step; simpa using clear_unary w u
  | cons b x ih =>
    rw [show (b::x).length+u.length+2 = (x.length+u.length+2)+1 by simp; omega]
    offset_step
    exact ih

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortOffsets
section
/-!
# Visiting the physical rows of a sorting layer

A single finite routine visits the offsets in increasing order. The caller
can use the fixed-width binary row for the direction and partner tests and
the unary row to gather its record. The callback's other tape streams pass
from one visit to the next.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOffsets

open BurstRAM UnaryWord TapeWord

variable {K : Type}

/-- Only the row width is occupied between successive traversals. -/
def idle (data : Stacks K) (h : ℕ) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) [] [] [] [])

def row (data : Stacks K) (h i : ℕ) (flag : List Bool) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits (Fin.ofNat (2^h) i)) (ones i) [] flag)

/-- The callback's ports at a physical row. The temporary and loop-flag stacks are empty. -/
def visit (data : Stacks K) {h : ℕ} (i : Fin (2^h)) : Stacks (K ⊕ Port) :=
  Sum.elim data (store (ones h) (wordBits i) (ones i.val) [] [])

def part (q : Phase) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofStackCode code Sum.inr q (· == .done)

def loop (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  FiniteRoutine.ofRoutine (Routine.popLoop (.inr Port.again) id Routine.ret
    (body.followedBy (part (.add true))).body)

/-- Fixed control independent of the input width, row count, and record size. -/
def routine (body : FiniteRoutine (K ⊕ Port)) : FiniteRoutine (K ⊕ Port) :=
  ((part .init).followedBy (loop body)).followedBy (part .clearIndex)

variable [DecidableEq K]

private theorem part_run {q : Phase} (hq : q ≠ .done) {s t : Stacks Port} {m : ℕ}
    (run : StackRuns code m q s .done t) (data : Stacks K) :
    (part q).Runs m (Sum.elim data s) (Sum.elim data t) := by
  apply FiniteRoutine.runs_ofStackCode_framed Sum.inr_injective (normal := (· == .done))
    (by simpa using hq) rfl (fun u h => by simp only [beq_iff_eq] at h; subst u; rfl) run
  · intro; rfl
  · intro; rfl
  · intro p hp; cases p with
    | inl k => rfl
    | inr k => exact (hp k rfl).elim

private theorem pop_flag (data : Stacks K) (h i : ℕ) (b : Bool) :
    Function.update (row data h i [b]) (.inr Port.again) [] = row data h i [] := by
  funext p; cases p with
  | inl k => simp [row]
  | inr p => cases p <;> simp [row, store]

private theorem ofNat_val {h i : ℕ} (hi : i < 2^h) :
    (Fin.ofNat (2^h) i).val = i := Nat.mod_eq_of_lt hi

omit [DecidableEq K] in
private theorem visit_eq_row (data : Stacks K) {h i : ℕ} (hi : i < 2^h) :
    visit data ⟨i,hi⟩ = row data h i [] := by
  simp only [visit, row, show Fin.ofNat (2^h) i = ⟨i,hi⟩ from Fin.ext (ofNat_val hi)]

theorem advance {h i : ℕ} (hi : i < 2^h) (data : Stacks K) :
    (part (.add true)).Runs (4*h+4) (row data h i [])
      (row data h (i+1) [decide (i+1 < 2^h)]) := by
  let x := wordBits (Fin.ofNat (2^h) i)
  have hx : x.length = h := length_wordBits _
  have hv : value x = i := (value_wordBits _).trans (ofNat_val hi)
  have hl : (incScan true x).1.length = h := (incScan_length ..).trans hx
  have ha := incScan_value true x
  rw [hx, hv, Bool.toNat_true] at ha
  have hsmall := value_lt (incScan true x).1
  rw [hl] at hsmall
  have ho : (!(incScan true x).2) = decide (i+1 < 2^h) := by
    cases hh : (incScan true x).2 <;> simp [hh] at ha ⊢ <;> omega
  have hout : (incScan true x).1 = wordBits (Fin.ofNat (2^h) (i+1)) := by
    apply eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [value_wordBits]
    change value (incScan true x).1 = (i+1) % (2^h)
    cases hh : (incScan true x).2
    · simp only [hh, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at ha
      rw [← ha, Nat.mod_eq_of_lt hsmall]
    · simp only [hh, Bool.toNat_true, Nat.mul_one] at ha
      have he : i+1 = 2^h := by omega
      rw [he, Nat.mod_self]
      omega
  have hr := part_run (by decide : Phase.add true ≠ .done) (advance_run (ones h) x (ones i)) data
  simpa only [hx, hout, ho, row, ones, List.replicate_succ] using hr

private theorem loop_run (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i))
    (m i : ℕ) (hs : m+i = 2^h) :
    ∃ t ≤ m*(T+4*h+5)+2, (loop body).Runs t
      (row (data i) h i [decide (i < 2^h)]) (row (data (2^h)) h (2^h) []) := by
  induction m generalizing i with
  | zero =>
    have he : i = 2^h := by omega
    subst i
    simp only [Nat.lt_irrefl, decide_false, Nat.zero_mul, Nat.zero_add]
    refine ⟨2, le_rfl, ?_⟩
    apply Routine.Runs.popLoop_false_stop (.inr Port.again) id Routine.ret
      (body.followedBy (part (.add true))).body (s := row (data (2^h)) h (2^h) [false])
      (n := 1) rfl rfl
    rw [pop_flag]
    exact Routine.runs_ret _
  | succ m ih =>
    have hi : i < 2^h := by omega
    have hre : decide (i < 2^h) = true := decide_eq_true hi
    obtain ⟨t, ht, hb⟩ := bodyRun ⟨i,hi⟩
    simp only [visit_eq_row] at hb
    have ha := advance hi (data (i+1))
    have hr := hb.followedBy ha
    obtain ⟨s, hs', hr'⟩ := ih (i+1) (by omega)
    rw [hre]
    refine ⟨1+(t+(4*h+4))+s, ?_, ?_⟩
    · rw [Nat.succ_mul m]; omega
    · let hiBody := (body.followedBy (part (.add true))).body
      change (Routine.popLoop (.inr Port.again) id Routine.ret hiBody).Runs _ _ _ at hr' ⊢
      exact Routine.Runs.popLoop_true_continue (.inr Port.again) id Routine.ret hiBody
        (s := row (data i) h i [true]) (tail := []) (n := t+(4*h+4)) (m := s)
        (mid := row (data (i+1)) h (i+1) [decide (i+1 < 2^h)]) rfl rfl
        (by rw [pop_flag]; exact hr) hr'

/-- A traversal makes one callback for each physical row, in increasing order.
The additive charge per row is linear in its binary width and includes the
cleanup of the unary offsets after the last callback. -/
theorem runs (body : FiniteRoutine (K ⊕ Port)) (data : ℕ → Stacks K) (h T : ℕ)
    (bodyRun : ∀ i : Fin (2^h), ∃ t ≤ T,
      body.Runs t (visit (data i.val) i) (visit (data (i.val+1)) i)) :
    ∃ t ≤ 6*h+7 + 2^h*(T+4*h+6), (routine body).Runs t (idle (data 0) h) (idle (data (2^h)) h) := by
  have hinit : (part .init).Runs (5*h+3) (idle (data 0) h) (row (data 0) h 0 [true]) :=
    part_run (by decide : Phase.init ≠ .done) (initialize_run h) (data 0)
  obtain ⟨t, ht, hloop⟩ := loop_run body data h T bodyRun (2^h) 0 (by omega)
  rw [decide_eq_true (Nat.two_pow_pos _)] at hloop
  let x := wordBits (Fin.ofNat (2^h) (2^h))
  have hclear := part_run (by decide : Phase.clearIndex ≠ .done)
    (clear_run (ones h) x (ones (2^h))) (data (2^h))
  simp only [x, ones, length_wordBits, List.length_replicate] at hclear
  refine ⟨_, ?_, (hinit.followedBy hloop).followedBy hclear⟩
  rw [show T+4*h+6 = (T+4*h+5)+1 by omega, Nat.mul_succ]
  omega

end RAMTape.SortOffsets

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortLayerDispatch
section
/-! # Choosing the local or cross-site sorting layer

A layer with stride exponent `j` uses the incident stream precisely when
the site holds `2^h` rows and `h ≤ j`. The finite control compares the unary
exponents before any stream is split. It removes one mark from each exponent
per round and saves the number of rounds above a delimiter. It restores the
two exponents and consumes the delimiter before entering the selected branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerDispatch

/-- Unary block-width and stride exponents together with the scratch stack used to compare and
restore them before layer dispatch. -/
inductive Port where
  | width | stride | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

inductive Phase where
  | start | scanWidth | scanStride | save | undoWidth
  | restore (cross : Bool) | putWidth (cross : Bool) | putStride (cross : Bool)
  | report (cross : Bool) | done
  deriving DecidableEq, Fintype

def code : StackCode Port Phase
  | .start => .push .tmp false .scanWidth
  | .scanWidth => .pop .width fun b => b.elim (.restore true) (fun _ => .scanStride)
  | .scanStride => .pop .stride fun b => b.elim .undoWidth (fun _ => .save)
  | .save => .push .tmp true .scanWidth
  | .undoWidth => .push .width true (.restore false)
  | .restore b => .pop .tmp fun mark => if mark = some true then .putWidth b else .report b
  | .putWidth b => .push .width true (.putStride b)
  | .putStride b => .push .stride true (.restore b)
  | .report b => .push .tmp b .done
  | .done => .halt true

abbrev marks (n : ℕ) := List.replicate n true

def bank (width stride tmp : List Bool) : Stacks Port
  | .width => width
  | .stride => stride
  | .tmp => tmp

private theorem set_bank (w j t v : List Bool) (p : Port) :
    Function.update (bank w j t) p v = match p with
      | .width => bank v j t
      | .stride => bank w v t
      | .tmp => bank w j v := by
  funext k
  cases p <;> cases k <;> rfl

local macro "dispatch_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [bank, set_bank, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, Bool.false_ne_true,
    Option.some.injEq, ↓reduceIte])

private theorem scan_pairs (n h j : ℕ) (tmp : List Bool) :
    StackRuns code (3*n) .scanWidth (bank (marks (h+n)) (marks (j+n)) tmp)
      .scanWidth (bank (marks h) (marks j) (marks n ++ tmp)) := by
  induction n generalizing tmp with
  | zero => exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_succ, Nat.add_succ]
    change StackRuns _ _ _ (bank (true :: marks (h+n)) (true :: marks (j+n)) tmp) _ _
    dispatch_step
    dispatch_step
    dispatch_step
    simpa only [marks, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (true :: tmp)

private theorem restore_pairs (b : Bool) (n h j : ℕ) (tmp : List Bool) :
    StackRuns code (3*n+2) (.restore b)
      (bank (marks h) (marks j) (marks n ++ false :: tmp))
      .done (bank (marks (h+n)) (marks (j+n)) (b :: tmp)) := by
  induction n generalizing h j with
  | zero =>
    change StackRuns _ 2 _ (bank _ _ (false :: tmp)) _ _
    dispatch_step
    dispatch_step
    exact .nil ..
  | succ n ih =>
    rw [Nat.mul_succ, show 3*n+3+2 = (3*n+2)+1+1+1 by omega]
    change StackRuns _ _ _ (bank _ _ (true :: (marks n ++ false :: tmp))) _ _
    dispatch_step
    dispatch_step
    dispatch_step
    simpa only [marks, List.replicate_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih (h+1) (j+1)

private theorem scan_cross (h d : ℕ) (tmp : List Bool) :
    StackRuns code (6*h+4) .start (bank (marks h) (marks (d+h)) tmp)
      .done (bank (marks h) (marks (d+h)) (true :: tmp)) := by
  have pairs := scan_pairs h 0 d (false :: tmp)
  have restore := restore_pairs true h 0 d tmp
  simp only [Nat.zero_add] at pairs restore
  have finish : StackRuns code ((3*h+2)+1) .scanWidth
      (bank [] (marks d) (marks h ++ false :: tmp)) .done
      (bank (marks h) (marks (d+h)) (true :: tmp)) := by
    dispatch_step
    exact restore
  rw [show 6*h+4 = (3*h + ((3*h+2)+1))+1 by omega]
  dispatch_step
  exact pairs.trans finish

private theorem scan_local (j d : ℕ) (tmp : List Bool) :
    StackRuns code (6*j+6) .start (bank (marks (d+1+j)) (marks j) tmp)
      .done (bank (marks (d+1+j)) (marks j) (false :: tmp)) := by
  have pairs := scan_pairs j (d+1) 0 (false :: tmp)
  have restore := restore_pairs false j (d+1) 0 tmp
  simp only [Nat.zero_add] at pairs restore
  have finish : StackRuns code ((3*j+2)+1+1+1) .scanWidth
      (bank (true :: marks d) [] (marks j ++ false :: tmp)) .done
      (bank (marks (d+1+j)) (marks j) (false :: tmp)) := by
    dispatch_step
    dispatch_step
    dispatch_step
    exact restore
  rw [show 6*j+6 = (3*j + ((3*j+2)+1+1+1))+1 by omega]
  dispatch_step
  exact pairs.trans finish

variable {K : Type}

def test (ports : Port → K) : FiniteRoutine K :=
  FiniteRoutine.ofStackCode code ports .start (· == .done)

def branch (tmp : K) (cross sameSite : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase tmp (Routine.halt false) sameSite.body cross.body)

/-- The branch callback receives the full caller store, with both exponents
and the previous contents of the temporary stack restored. -/
def routine (ports : Port → K) (cross sameSite : FiniteRoutine K) : FiniteRoutine K :=
  (test ports).followedBy (branch (ports .tmp) cross sameSite)

variable [DecidableEq K]

private theorem test_runs (ports : Port → K) (hp : Function.Injective ports)
    {h j n : ℕ} {b : Bool} (s : Stacks K) (hh : s (ports .width) = marks h)
    (hj : s (ports .stride) = marks j)
    (run : StackRuns code n .start (bank (marks h) (marks j) (s (ports .tmp)))
      .done (bank (marks h) (marks j) (b :: s (ports .tmp)))) :
    (test ports).Runs n s (Function.update s (ports .tmp) (b :: s (ports .tmp))) := by
  apply FiniteRoutine.runs_ofStackCode_framed hp (normal := (· == .done)) rfl rfl
    (fun q e => by simp only [beq_iff_eq] at e; subst q; rfl) run
  · intro p
    cases p <;> first | assumption | rfl
  · intro p
    cases p <;> simp [hp.eq_iff, bank, hh, hj]
  · intro k hk
    exact Function.update_of_ne (hk .tmp).symm ..

/-- Cross-site stride, including the equality boundary. -/
theorem cross_runs (ports : Port → K) (hp : Function.Injective ports)
    (cross sameSite : FiniteRoutine K) {s out : Stacks K} {h j t : ℕ}
    (hh : s (ports .width) = List.replicate h true)
    (hj : s (ports .stride) = List.replicate j true) (hc : h ≤ j)
    (hr : cross.Runs t s out) :
    (routine ports cross sameSite).Runs (6*h+5+t) s out := by
  have scan := scan_cross h (j-h) (s (ports .tmp))
  rw [Nat.sub_add_cancel hc] at scan
  have first := test_runs ports hp s hh hj scan
  let mid := Function.update s (ports .tmp) (true :: s (ports .tmp))
  have pick : (branch (ports .tmp) cross sameSite).Runs (t+1) mid out := by
    apply Routine.runs_popCase_true (ports .tmp) (Routine.halt false) sameSite.body cross.body (s := mid)
      (Function.update_self ..)
    simpa only [mid, Function.update_idem, Function.update_eq_self] using hr
  rw [show 6*h+5+t = (6*h+4)+(t+1) by omega]
  exact first.followedBy pick

/-- Strides strictly below the site's row width use its materialized block. -/
theorem local_runs (ports : Port → K) (hp : Function.Injective ports)
    (cross sameSite : FiniteRoutine K) {s out : Stacks K} {h j t : ℕ}
    (hh : s (ports .width) = List.replicate h true)
    (hj : s (ports .stride) = List.replicate j true) (hl : j < h)
    (hr : sameSite.Runs t s out) :
    (routine ports cross sameSite).Runs (6*j+7+t) s out := by
  have scan := scan_local j (h-j-1) (s (ports .tmp))
  rw [show h-j-1+1+j = h by omega] at scan
  have first := test_runs ports hp s hh hj scan
  let mid := Function.update s (ports .tmp) (false :: s (ports .tmp))
  have pick : (branch (ports .tmp) cross sameSite).Runs (t+1) mid out := by
    apply Routine.runs_popCase_false (ports .tmp) (Routine.halt false) sameSite.body cross.body (s := mid)
      (Function.update_self ..)
    simpa only [mid, Function.update_idem, Function.update_eq_self] using hr
  rw [show 6*j+7+t = (6*j+6)+(t+1) by omega]
  exact first.followedBy pick

end RAMTape.SortLayerDispatch

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISAComparison
section
/-!
# Register comparisons for the conditional-jump dispatcher

The two operands are copied into independent work stacks before the scan,
even if both names refer to the same register. The scan returns one Boolean
at work port zero and empties the rest of its scratch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ}

def comparisonPorts : ScanPort → Port r k
  | .left => .work 0
  | .right => .work 1
  | .tmp => .work 2
  | .out => .work 3

private theorem comparisonPorts_injective : Function.Injective (comparisonPorts (r := r) (k := k)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact False.elim (of_decide_eq_false rfl (Port.work.inj h))

def testRoutine (op : Comparison.Op) : FiniteRoutine (Port r k) := FiniteRoutine.ofRoutine {
  entry := Comparison.State.scan (.left op.initial)
  code := fun
    | .done bit => .push (.work 0) bit none
    | q@(.scan _) => (Comparison.code op q).rename comparisonPorts some }

/-- Stage both operands, run the comparison, and return with one decision bit. -/
def compareRegs (op : Comparison.Op) (x y : Fin r) : FiniteRoutine (Port r k) :=
  ((loadOperand (.reg x) (.work 0)).followedBy (loadOperand (.reg y) (.work 1))).followedBy
    (testRoutine op)

theorem compareRegs_run (op : Comparison.Op) (x y : Fin r) (pub : Fin k → Word w)
    (persistent : Word w) (reg : Fin r → Word w) (log : WriteLog w) :
    (compareRegs op x y).Runs (20 * w + 10) (bank pub persistent reg log)
      (Function.update (bank pub persistent reg log) (.work 0) [op.eval (reg x) (reg y)]) := by
  let s := bank pub persistent reg log
  let s₁ := Function.update s (.work 0) (wordBits (reg x))
  let s₂ := Function.update s₁ (.work 1) (wordBits (reg y))
  have hx : (loadOperand (.reg x) (.work 0)).Runs (7*w+3) s s₁ := by
    simpa only [s, s₁, bank, List.length_nil, Nat.zero_add, length_wordBits] using
      loadOperand_runs (src := .reg x) (dst := .work 0) (by simp)
        (by simp [copySafe]) (by simp [copySafe]) s rfl rfl
  have hy : (loadOperand (.reg y) (.work 1)).Runs (7*w+3) s₁ s₂ := by
    have h := loadOperand_runs (src := .reg y) (dst := .work 1) (by simp)
      (by simp [copySafe]) (by simp [copySafe]) s₁ (by rfl) (by rfl)
    change (loadOperand _ _).Runs (0 + 7 * (wordBits (reg y)).length + 3) s₁ s₂ at h
    simpa only [length_wordBits, Nat.zero_add] using h
  let kernel := testRoutine (r := r) (k := k) op
  let flag := op.eval (reg x) (reg y)
  have rows (q : Comparison.State) (hq : (Comparison.code op q).returns = false) :
      kernel.body.standalone (some q) = (Comparison.code op q).rename comparisonPorts some := by
    cases q with
    | scan => rfl
    | done => contradiction
  have scan := (Comparison.word_run op (reg x) (reg y)).lift comparisonPorts
    comparisonPorts_injective some s rows
  have hin : installStacks comparisonPorts s (scanStacks (wordBits (reg x)) (wordBits (reg y)) [] []) =
      s₂ := by
    apply installStacks_frame comparisonPorts_injective
    · intro i
      cases i <;> rfl
    · intro j hj
      exact (Function.update_of_ne (Ne.symm (hj .right)) ..).trans
        (Function.update_of_ne (Ne.symm (hj .left)) ..)
  have hout : installStacks comparisonPorts s (scanStacks [] [] [] []) = s :=
    installStacks_eq comparisonPorts_injective s _ (fun i => by cases i <;> rfl)
  rw [hin, hout] at scan
  have push : StackRuns kernel.body.standalone 1 (some (.done flag)) s none
      (Function.update s (.work 0) [flag]) := .cons (.push rfl) (.nil ..)
  have test : kernel.Runs ((6*w+3)+1) s₂ (Function.update s (.work 0) [flag]) := scan.trans push
  rw [show 20 * w + 10 = (7*w+3 + (7*w+3)) + ((6*w+3)+1) by omega]
  exact FiniteRoutine.Runs.followedBy (FiniteRoutine.Runs.followedBy hx hy) test

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeISASemantics
section
/-!
# Instruction dispatch and its typed exits

A local instruction updates the register or private-log bank before reporting
the next program counter. Binary choices and external reads and writes are
returned to the call controller. This separates their charging and bit choices
from the deterministic work of fetching and interpreting the instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open BurstRAM PrivateRAM TapeWord

/-- Typed instruction exit carrying the next counter, a choice, an external access, a returned
state, or a halt decision. -/
inductive Callback (p r : ℕ) where
  | next (pc : Fin p)
  | choose (yes no : Fin p)
  | read (dst addr : Fin r) (next : Fin p)
  | write (addr src : Fin r) (next : Fin p)
  | returnState (src : Fin r)
  | accept
  | reject
  deriving DecidableEq, Fintype

variable {v w p r k : ℕ}

/-- Native continuation represented by the exit label and the resulting
architectural bank. The outer call controller handles the read answer and the
binary choice. -/
def Callback.action (cb : Callback p r) (c : LogConfig w p r) : CallAction w (LogConfig w p r) :=
  match cb with
  | .next j => .localStep {c with pc := j}
  | .choose yes no => .branch fun b => {c with pc := if b then yes else no}
  | .read dst addr j => .read (c.reg addr) fun x => {c with pc := j, reg := Function.update c.reg dst x}
  | .write addr src j => .write (c.reg addr) (c.reg src) {c with pc := j}
  | .returnState src => .finish (some (c.reg src))
  | .accept => .finish none
  | .reject => .reject

/-- The fields written by deterministic instruction preparation. The program
counter belongs to the finite control and is set by `Callback.action`. -/
def post (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) : LogConfig w p r :=
  match i with
  | .constant dst val _ => {c with reg := Function.update c.reg dst (Fin.ofNat _ val.val)}
  | .publicWord dst j _ => {c with reg := Function.update c.reg dst (pub j)}
  | .stateWord dst _ => {c with reg := Function.update c.reg dst c.persistent}
  | .copy dst src _ => {c with reg := Function.update c.reg dst (c.reg src)}
  | .binary op dst x y _ => {c with reg := Function.update c.reg dst (op.eval (c.reg x) (c.reg y))}
  | .loadPrivate dst addr _ => {c with reg := Function.update c.reg dst (WriteLog.memory c.writes (c.reg addr))}
  | .storePrivate addr src _ => {c with writes := (c.reg addr, c.reg src) :: c.writes}
  | _ => c

theorem post_writes (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (post i pub c).writes = (i.resize w).nextLog c := by cases i <;> rfl

theorem post_writes_length_le (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (post i pub c).writes.length ≤ c.writes.length + 1 := by
  rw [post_writes]
  exact Instr.nextLog_length_le ..

/-- Determine an instruction’s typed exit, using the supplied test bit to select the target of
a conditional jump. -/
def exitFor (i : Instr v p r k) (test : Bool) : Callback p r :=
  match i with
  | .constant _ _ j | .publicWord _ _ j | .stateWord _ j | .copy _ _ j | .binary _ _ _ _ j
  | .loadPrivate _ _ j | .storePrivate _ _ j => .next j
  | .jumpEq _ _ yes no | .jumpLt _ _ yes no => .next (if test then yes else no)
  | .choose yes no => .choose yes no
  | .readExternal dst addr j => .read dst addr j
  | .writeExternal addr src j => .write addr src j
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

/-- Only conditional jumps leave a single-bit test result for the dispatcher. -/
def jumpTest (i : Instr v p r k) (c : LogConfig w p r) : Option Bool :=
  match i with
  | .jumpEq x y _ _ => some (Comparison.Op.eq.eval (c.reg x) (c.reg y))
  | .jumpLt x y _ _ => some (Comparison.Op.lt.eval (c.reg x) (c.reg y))
  | _ => none

theorem callback_action (i : Instr v p r k) (pub : Fin k → Word w) (c : LogConfig w p r) :
    (exitFor i ((jumpTest i c).getD false)).action (post i pub c) = (i.resize w).runLogged pub c := by
  cases i <;> simp [jumpTest, exitFor, Callback.action, post, Instr.resize, Instr.runLogged,
    Instr.run, LogConfig.denote, Instr.nextLog, CallAction.mapState, Config.put, Config.store,
    Comparison.Op.eval] <;> rfl

end RAMTape.ISA

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSuccessorDispatch
section
/-!
# Dispatch on the two end conditions of a site

A fixed finite routine first scans the site's address, preserving its bits.
The two resulting flags select one of four finite continuations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SuccessorEnds

open BurstRAM

variable {K : Type}

abbrev Labels (body : Bool → Bool → FiniteRoutine K) :=
  State ⊕ (Σ flags : Bool × Bool, (body flags.1 flags.2).State)

/-- Scan the address for outgoing and incoming edges, restore it, then enter the continuation
selected by the two flags. -/
def dispatch (src tmp : K) (body : Bool → Bool → FiniteRoutine K) : FiniteRoutine K :=
  FiniteRoutine.ofRoutine ({
    entry := .inl (.read false false)
    code
      | .inl (.done outgoing incoming) =>
        .goto (some (.inr ⟨(outgoing, incoming), (body outgoing incoming).body.entry⟩))
      | .inl q => (code src tmp q).rename id (some ∘ Sum.inl)
      | .inr ⟨f, q⟩ => (body f.1 f.2).body.install (fun q ↦ .inr ⟨f, q⟩) none q
    } : Routine K (Labels body))

theorem dispatch_runs [DecidableEq K] {d : ℕ} (src tmp : K) (hne : src ≠ tmp)
    (body : Bool → Bool → FiniteRoutine K) (s : Stacks K) (v : Word d)
    (hv : s src = BurstRAM.wordBits v) (ht : s tmp = []) {n : ℕ} {out : Stacks K}
    (hb : (body (decide (v.val + 1 < 2 ^ d)) (decide (0 < v.val))).Runs n s out) :
    (dispatch src tmp body).Runs (4 * d + 3 + n) s out := by
  let r := (dispatch src tmp body).body
  let f := (decide (v.val + 1 < 2 ^ d), decide (0 < v.val))
  have he := (word_run src tmp hne s v hv ht).lift id Function.injective_id
    (fun q ↦ some (Sum.inl q)) s (target := r.standalone)
    (by intro q h; cases q <;> first | rfl | contradiction)
  have hframe : installStacks id s s = s := funext fun i ↦ installStacks_at Function.injective_id s s i
  rw [hframe] at he
  have hj : StackStep r.standalone (some (.inl (.done f.1 f.2))) s
      (some (.inr ⟨f, (body f.1 f.2).body.entry⟩)) s := .goto rfl
  have hrun := hb.link r (fun q ↦ .inr ⟨f, q⟩) none (fun _ ↦ rfl)
  rw [show 4 * d + 3 + n = (4 * d + 2) + (n + 1) by omega]
  exact he.trans (.cons hj hrun)

end RAMTape.SuccessorEnds

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0158b
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortGatherPreserve
section
/-! # Indexed sort lookup preserving the row counter

Copy the live row tally into the gather routine's private offset register
before fetching the record. The gather's width scratch is free during this
copy, and the original row tally is available to the next row instruction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

variable {K : Type}

/-- Copy the live unary row index into private scratch before fetching the record, preserving
the caller's index for the next operation. -/
def fetchPreserving (ports : Port → K) (index : K) : FiniteRoutine K :=
  (SuccessorFields.prependCopy index (ports .offset) (ports .widthBack)).followedBy
    (fetch.onPorts ports)

variable [DecidableEq K]

theorem fetchPreserving_runs (ports : Port → K) (hp : Function.Injective ports) (index : K)
    (hdist : ∀ j, index ≠ ports j) (w i : ℕ) (s : Stacks K) (pre data tail : List Bool)
    (hpre : pre.length = i*(5*w)) (hdata : data.length = 5*w)
    (hb : s (ports .block) = pre ++ data ++ tail) (hi : s index = List.replicate i true)
    (ho : s (ports .offset) = []) (hw : s (ports .width) = List.replicate w true)
    (ht : s (ports .widthBack) = []) (hs : s (ports .saved) = []) (hr : s (ports .recordBack) = []) :
    (fetchPreserving ports index).Runs (5*i+2 + cost i w) s
      (Function.update s (ports .output) (data++s (ports .output))) := by
  let m := Function.update s (ports .offset) (List.replicate i true)
  have copy := SuccessorFields.prependCopy_runs index (ports .offset) (ports .widthBack)
    (hdist _) (hdist _) (hp.ne (by decide)) s ht
  rw [hi, ho, List.append_nil, List.length_replicate] at copy
  have neq (p : Port) (h : p ≠ .offset) : m (ports p) = s (ports p) :=
    Function.update_of_ne (hp.ne h) ..
  have run := fetch_runs w i (m ∘ ports) pre data tail hpre hdata
    ((neq _ (by decide)).trans hb) (Function.update_self ..) ((neq _ (by decide)).trans hw)
    ((neq _ (by decide)).trans ht) ((neq _ (by decide)).trans hs) ((neq _ (by decide)).trans hr)
  have lifted : (fetch.onPorts ports).Runs (cost i w) m
      (Function.update s (ports .output) (data++s (ports .output))) := by
    apply fetch.runs_onPorts_framed hp run (fun _ => rfl)
    · intro j
      cases j <;> simp [m, Function.comp_def, hp.eq_iff, ho]
    · intro j hj
      simp [m, Ne.symm (hj .output), Ne.symm (hj .offset)]
  exact FiniteRoutine.Runs.followedBy copy lifted

end RAMTape.SortGather

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortRowPorts
section
/-!
# Fetching comparison operands at one physical sorting row

The row traversal retains its unary row offset. A local stride additionally
fetches its XOR partner from the same materialized block. At a cross-site
stride the two remote fields are instead consumed as record streams.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open Boundary RAMSort RAMBoundary

/-- Stacks for a sorting row, including the current and next blocks, remote streams, row
offsets, comparator orientation, and validity flags. -/
inductive Port
  | current | next | crossSend | crossReceive | width | row | partner | orientation | localFlag
  | lookup | saved | widthBack | recordBack | left | right | savedLeft | savedRight | selectTmp | flags
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Which locally fetched record to stage, the current row's record or its partner's. -/
inductive Operand | first | other
  deriving DecidableEq

/-- Select the unary row offset or partner offset used to fetch this operand. -/
def Operand.index : Operand → Port | .first => .row | .other => .partner
/-- Select the left or right staging stack for the fetched operand. -/
def Operand.destination : Operand → Port | .first => .left | .other => .right

/-- Connect the block reader to the current block, scratch stacks, and this operand's
destination. -/
def fetchPorts (operand : Operand) : SortGather.Port → Port
  | .block => .current
  | .offset => .lookup
  | .width => .width
  | .widthBack => .widthBack
  | .saved => .saved
  | .recordBack => .recordBack
  | .output => operand.destination

/-- Fetch the indexed record from the current block while preserving the operand's offset. -/
def fetch (operand : Operand) : FiniteRoutine Port :=
  SortGather.fetchPreserving (fetchPorts operand) operand.index

/-- Scratch and the word-width register required by a materialized array lookup. -/
structure FetchReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  lookup : s .lookup = []
  widthBack : s .widthBack = []
  saved : s .saved = []
  recordBack : s .recordBack = []

theorem fetch_runs {w B : ℕ} (o : Operand) (s : Stacks Port) (block : Fin B → RawSlot w)
    (i : Fin B) (hready : FetchReady w s) (hblock : s .current = blockBytes (List.ofFn block))
    (hidx : s o.index = List.replicate i.val true) :
    (fetch o).Runs (5*i.val+2+SortGather.cost i.val w) s
      (Function.update s o.destination (recordBytes (block i) ++ s o.destination)) := by
  let rows := List.ofFn block
  have hi : i.val < rows.length := by simp [rows]
  have hs := List.take_append_drop i.val rows
  rw [List.drop_eq_getElem_cons hi] at hs
  have he : s .current = blockBytes (rows.take i.val) ++ recordBytes (block i) ++
      blockBytes (rows.drop (i.val+1)) := by
    rw [hblock]
    have h := congrArg blockBytes hs
    simpa only [blockBytes, List.flatMap_append, List.flatMap_cons, rows, List.getElem_ofFn,
      List.append_assoc] using h.symm
  have hinj : Function.Injective (fetchPorts o) := by cases o <;> decide
  have hdis : ∀ j, o.index ≠ fetchPorts o j := by cases o <;> decide
  apply SortGather.fetchPreserving_runs _ hinj _ hdis w i.val s
    (blockBytes (rows.take i.val)) (recordBytes (block i)) (blockBytes (rows.drop (i.val+1)))
  · simp [rows]
  · exact length_recordBytes _
  · exact he
  · exact hidx
  · exact hready.lookup
  · exact hready.width
  · exact hready.widthBack
  · exact hready.saved
  · exact hready.recordBack

/-- The computed partner offset is private to one row. Discard it when
returning control to the outer traversal. -/
def clearPartner : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop Port.partner (fun _ => true) Routine.ret Routine.ret)

theorem clearPartner_runs (s : Stacks Port) :
    clearPartner.Runs (2*(s .partner).length+1) s (Function.update s .partner []) := by
  generalize hx : s .partner = xs
  induction xs generalizing s with
  | nil =>
    have he : Function.update s .partner [] = s := by rw [← hx, Function.update_eq_self]
    rw [he]
    simpa [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs] using Routine.Runs.popLoop_empty Port.partner (fun _ => true) Routine.ret Routine.ret hx
  | cons b xs ih =>
    let mid := Function.update s Port.partner xs
    have h := Routine.Runs.popLoop_continue Port.partner (fun _ => true) Routine.ret Routine.ret hx rfl
      (mid := mid) (n := 1) (by cases b <;> exact Routine.runs_ret mid)
      (ih mid (Function.update_self ..))
    rw [show 1+1+(2*xs.length+1) = 2*(xs.length+1)+1 by omega] at h
    simpa only [clearPartner, FiniteRoutine.ofRoutine, FiniteRoutine.Runs, List.length_cons,
      mid, Function.update_idem] using h

end RAMTape.SortRow

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorRadixDivision
section
/-!
# Binary-to-radix conversion for the streamed evaluator

The input exponent is a most-significant-bit-first binary stack. A fixed
restoring division table handles a divisor of any positive value, independently
of the dividend width. One division round returns the quotient in the original
input format and prepends a divisor-width little-endian remainder to the digit
stack. The loop count is supplied on a unary stack. Hence the output starts
with the most significant requested digit, including leading zero digits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace EvaluatorRadixDivision

open RAMTape TapeWord

/-- The restoring-division registers, the unary count of remaining divisions and the stack of
accumulated radix digits. -/
inductive Port where
  | word (k : DivisionStack.Port)
  | rounds
  | digits
  deriving DecidableEq, Fintype

/-- The control consumes the source in head order, pushing onto the destination. -/
def reverseOnto {K : Type} (src dst : K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop src (fun _ => true) (Routine.push dst false) (Routine.push dst true))

theorem reverseOnto_runs {K : Type} [DecidableEq K] {src dst : K} (hne : src ≠ dst)
    (s u : Stacks K) (hs : u src = []) (hd : u dst = (s src).reverse ++ s dst)
    (hframe : ∀ k, k ≠ src → k ≠ dst → u k = s k) :
    (reverseOnto src dst).Runs (2 * (s src).length + 1) s u := by
  generalize hx : s src = xs at *
  induction xs generalizing s with
  | nil =>
    have hu : u = s := by
      funext k
      by_cases h : k = src
      · subst k; exact hs.trans hx.symm
      by_cases h' : k = dst
      · subst k; simpa using hd
      exact hframe k h h'
    rw [hu]
    exact Routine.Runs.popLoop_empty src (fun _ => true) (Routine.push dst false) (Routine.push dst true) hx
  | cons b xs ih =>
    let a := Function.update s src xs
    let v := Function.update a dst (b :: s dst)
    have va : v src = xs := by simp [v, a, hne]
    have ad : a dst = s dst := Function.update_of_ne hne.symm ..
    have hpush : (Routine.push dst b).Runs 1 a v := by
      simpa only [v, ad] using Routine.runs_push dst b a
    have hrest : (reverseOnto src dst).Runs (2 * xs.length + 1) v u := by
      apply ih v
      all_goals first
        | exact va
        | simpa [v, List.reverse_cons, List.append_assoc] using hd
        | exact fun k hk hk' => by simpa [v, a, hk, hk'] using hframe k hk hk'

    have run := Routine.Runs.popLoop_continue src (fun _ => true) (Routine.push dst false)
      (Routine.push dst true) hx rfl (by cases b <;> exact hpush) hrest
    rw [show 2 * (b :: xs).length + 1 = 1 + 1 + (2 * xs.length + 1) by
      simp only [List.length_cons]; omega]
    exact run

/-- The machine's integer inputs and scratch are precisely the division word
ports. The counter and the growing digit string belong to the caller's loop. -/
def bank (rounds : ℕ) (w : DivisionStack.Data) (acc : List Bool) : Stacks Port
  | .word k => w.stacks k
  | .rounds => List.replicate rounds true
  | .digits => acc

/-- The bank at a division-round boundary, containing the reversed dividend, divisor,
remaining-round tally and accumulated digits. -/
def ready (rounds : ℕ) (x d acc : List Bool) : Stacks Port :=
  bank rounds ⟨[], x.reverse, d, [], [], [], [], []⟩ acc

def divRoutine : FiniteRoutine Port :=
  .ofStackCode DivisionStack.code Port.word .reverseInput (· == .done)

/-- One radix-conversion round. Divide the dividend, install the quotient for the next round
and prepend the remainder bits to the digit stack. -/
def digitRoutine : FiniteRoutine Port :=
  let input := reverseOnto (.word .feed) (.word .input)
  let quot := reverseOnto (.word .quotient) (.word .feed)
  let save := reverseOnto (.word .remainder) (.word .original)
  let emit := reverseOnto (.word .original) .digits
  (((input.followedBy divRoutine).followedBy quot).followedBy save).followedBy emit

/-- Positive-divisor division accepts arbitrary, possibly unequal widths. -/
theorem divide_spec (x d : List Bool) (h : 0 < value d) :
    let t := divideWords x d
    t.1.length = x.length ∧ t.2.length = d.length ∧
    value t.1 = value x / value d ∧ value t.2 = value x % value d := by
  have hd := (anyBit_iff d).mpr h
  obtain ⟨h₁, h₂, hlt, he⟩ := dividePass_spec d x h
  simp only [divideWords, hd, ↓reduceIte]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [← he, Nat.mul_add_div h, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [← he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- One complete divide-and-emit pass, measured in elementary bit instructions. -/
def digitTicks (z w : ℕ) := z * (10*w+10) + 9*w + 8

private theorem framed_divide (rounds : ℕ) (x d acc : List Bool) :
    let out := divideWords x d
    divRoutine.Runs (DivisionStack.ticks x d) (bank rounds ⟨x,[],d,[],[],[],[],[]⟩ acc)
      (bank rounds ⟨[],[],d,out.2,out.1,[],[],[]⟩ acc) := by
  have hh (q : DivisionStack.State) (h : (q == DivisionStack.State.done) = true) :
      (DivisionStack.code q).returns = true := by
    have : q = DivisionStack.State.done := by simpa using h
    subst q; rfl
  apply FiniteRoutine.runs_ofStackCode_framed (normal := (· == DivisionStack.State.done))
    (ports := Port.word) (fun _ _ => Port.word.inj) (by decide) (by decide) hh (DivisionStack.divideRun x d)
  · intro k; rfl
  · intro k; rfl
  · intro k hk
    cases k with
    | word j => exact (hk j rfl).elim
    | rounds | digits => rfl

local macro "frame_cases" : tactic =>
  `(tactic| (intro k hk hk'; cases k with
    | word j => cases j <;> first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim
    | rounds | digits => first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim))

theorem digitRoutine_runs (rounds : ℕ) (x d acc : List Bool) (hd : 0 < value d) :
    let out := divideWords x d
    digitRoutine.Runs (digitTicks x.length d.length) (ready rounds x d acc)
      (ready rounds out.1 d (out.2 ++ acc)) := by
  let out := divideWords x d
  let a := bank rounds ⟨x,[],d,[],[],[],[],[]⟩ acc
  let b := bank rounds ⟨[],[],d,out.2,out.1,[],[],[]⟩ acc
  let c := bank rounds ⟨[],out.1.reverse,d,out.2,[],[],[],[]⟩ acc
  let e := bank rounds ⟨[],out.1.reverse,d,[],[],[],out.2.reverse,[]⟩ acc
  have h₁ := reverseOnto_runs (src := Port.word .feed) (dst := .word .input) (by decide)
    (ready rounds x d acc) a rfl
    (show x = x.reverse.reverse ++ [] by simp) (by frame_cases)
  have h₂ : divRoutine.Runs (DivisionStack.ticks x d) a b := framed_divide rounds x d acc
  have h₃ := reverseOnto_runs (src := Port.word .quotient) (dst := .word .feed) (by decide)
    b c rfl (show out.1.reverse = out.1.reverse ++ [] by simp) (by frame_cases)
  have h₄ := reverseOnto_runs (src := Port.word .remainder) (dst := .word .original) (by decide)
    c e rfl (show out.2.reverse = out.2.reverse ++ [] by simp) (by frame_cases)
  have h₅ := reverseOnto_runs (src := Port.word .original) (dst := .digits) (by decide)
    e (ready rounds out.1 d (out.2 ++ acc)) rfl
    (show out.2 ++ acc = out.2.reverse.reverse ++ acc by simp) (by frame_cases)
  obtain ⟨hq, hr, _, _⟩ := divide_spec x d hd
  have ht := (((h₁.followedBy h₂).followedBy h₃).followedBy h₄).followedBy h₅
  have hc : digitTicks x.length d.length =
      2 * x.reverse.length + 1 + DivisionStack.ticks x d + (2*out.1.length+1) +
      (2*out.2.length+1) + (2*out.2.reverse.length+1) := by
    simp only [digitTicks, DivisionStack.ticks, (anyBit_iff d).mpr hd, ↓reduceIte, out,
      List.length_reverse, hq, hr]
    ring
  dsimp only
  rw [hc]
  exact ht

/-- A fixed number of base-`Q` digits, ordered from the most to the least
significant, as in the Frobenius evaluator. -/
def radixDigits (Q : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, e => radixDigits Q k (e / Q) ++ [e % Q]

/-- The digit in place `j` is the residue of the quotient by `Q ^ j`. The
stack exposes the highest place first. -/
theorem radixDigits_eq (Q rounds e : ℕ) :
    radixDigits Q rounds e =
      (List.range rounds).reverse.map (fun j => e / Q^j % Q) := by
  induction rounds generalizing e with
  | zero => rfl
  | succ k ih =>
    simp [radixDigits, ih, List.range_succ_eq_map, List.map_reverse, List.map_map,
      Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']

/-- Fixed-width little-endian encoding of each digit, concatenated without
separators. A reader knows the field width from the divisor. -/
def encodedDigits (w Q rounds e : ℕ) :=
  (radixDigits Q rounds e).flatMap (PrimedCounter.digits w)

@[simp] theorem encodedDigits_length (w Q rounds e : ℕ) :
    (encodedDigits w Q rounds e).length = rounds * w := by
  induction rounds generalizing e with
  | zero => simp [encodedDigits, radixDigits]
  | succ k ih =>
    simp only [encodedDigits, radixDigits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, PrimedCounter.digits, BurstRAM.length_wordBits]
    rw [← encodedDigits, ih, Nat.succ_mul]

theorem digit_lt {Q : ℕ} (hq : 0 < Q) (rounds e : ℕ) {a : ℕ} (ha : a ∈ radixDigits Q rounds e) :
    a < Q := by
  induction rounds generalizing e with
  | zero => simp [radixDigits] at ha
  | succ k ih =>
    simp only [radixDigits, List.mem_append, List.mem_singleton] at ha
    exact ha.elim (ih _) (fun he => he ▸ Nat.mod_lt _ hq)

private theorem bits_value (x : List Bool) :
    PrimedCounter.digits x.length (value x) = x := by
  apply eq_of_length_value
  · simp [PrimedCounter.digits]
  · simp only [PrimedCounter.digits, value_wordBits, Fin.ofNat, Nat.mod_eq_of_lt (value_lt x)]

/-- Positive counter marks launch a divide-and-emit pass. Empty input to
the loop returns immediately. -/
def radixRoutine : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop .rounds (fun _ => true) (Routine.halt false) digitRoutine.body)

/-- Instruction count for the specified number of restoring-division rounds on a z-bit dividend
with a w-bit divisor. -/
def radixTicks (rounds z w : ℕ) := rounds * (digitTicks z w + 1) + 1

private theorem pop_round (rounds : ℕ) (x d acc : List Bool) :
    Function.update (ready (rounds + 1) x d acc) Port.rounds (List.replicate rounds true) =
      ready rounds x d acc := by
  funext k
  cases k <;> rfl

/-- Exact normal return of the fixed finite routine. It preserves the divisor,
retains the high quotient after the requested rounds, and emits exactly one
fixed-width binary block per round. -/
theorem radixRoutine_runs (rounds : ℕ) (x d acc : List Bool) (hd : 0 < value d) :
    radixRoutine.Runs (radixTicks rounds x.length d.length) (ready rounds x d acc)
      (ready 0 (PrimedCounter.digits x.length (value x / value d ^ rounds)) d
        (encodedDigits d.length (value d) rounds (value x) ++ acc)) := by
  induction rounds generalizing x acc with
  | zero =>
    simp only [pow_zero, Nat.div_one, bits_value]
    simpa [radixRoutine, FiniteRoutine.Runs, FiniteRoutine.ofRoutine, radixTicks, encodedDigits, radixDigits] using
      (Routine.Runs.popLoop_empty Port.rounds (fun _ => true) (Routine.halt false) digitRoutine.body
        (s := ready 0 x d acc) rfl)
  | succ k ih =>
    let t := divideWords x d
    obtain ⟨hq, hr, hvq, hvr⟩ := divide_spec x d hd
    have hdigit : t.2 = PrimedCounter.digits d.length (value x % value d) := by
      simpa only [t, hr, hvr] using (bits_value t.2).symm
    have hb := digitRoutine_runs k x d acc hd
    have h := Routine.Runs.popLoop_true_continue Port.rounds (fun _ => true)
      (Routine.halt false) digitRoutine.body
      (s := ready (k+1) x d acc) (mid := ready k t.1 d (t.2 ++ acc))
      (show ready (k+1) x d acc .rounds = true :: List.replicate k true from List.replicate_succ ..)
      rfl (by rw [pop_round]; exact hb) (ih t.1 (t.2 ++ acc))
    have hcost : radixTicks (k+1) x.length d.length =
        1 + digitTicks x.length d.length + radixTicks k t.1.length d.length := by
      simp only [radixTicks, t, hq, Nat.succ_mul]
      omega
    rw [hcost]
    simpa only [radixRoutine, FiniteRoutine.Runs, FiniteRoutine.ofRoutine, encodedDigits, radixDigits,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc, hdigit, t, hq, hvq, Nat.div_div_eq_div_mul, pow_succ'] using h

/-- A full input bit width of base-`Q` rounds suffices whenever `Q ≥ 2`.
Every such run leaves a zero quotient and all the digits of the exponent. -/
theorem full_radixRoutine_runs (x d acc : List Bool) (hq : 2 ≤ value d) :
    radixRoutine.Runs (radixTicks x.length x.length d.length) (ready x.length x d acc)
      (ready 0 (PrimedCounter.digits x.length 0) d
        (encodedDigits d.length (value d) x.length (value x) ++ acc)) := by
  have hfit := (value_lt x).trans_le (Nat.pow_le_pow_left hq x.length)
  simpa only [Nat.div_eq_of_lt hfit] using radixRoutine_runs x.length x d acc (by omega)

end EvaluatorRadixDivision

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeSortBoundary
section
/-! # The physical block moves between sorting layers

Before a cross-site layer, split the outgoing block off the incident stream.
The received block and all later fields stay in order on the incident stack.
After the row loop, release the previous local block and expose the accumulated
next block in increasing row order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortBoundary

open EvaluatorRadixDivision (reverseOnto reverseOnto_runs)

/-- Stacks holding the current and next blocks, sent and received incident data, word width,
slot count and two temporary buffers. -/
inductive Port where
  | current | next | crossSend | crossReceive | width | slots | scratch1 | scratch2
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

def gatherPorts : SortGather.Port → Port
  | .block => .crossReceive
  | .offset => .scratch1
  | .width => .width
  | .widthBack => .crossSend
  | .saved => .scratch2
  | .recordBack => .current
  | .output => .next

private theorem injective_gatherPorts : Function.Injective gatherPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h

def copySlots := SuccessorFields.prependCopy Port.slots .scratch1 .scratch2

/-- Separate the leading block of the incident stream in forward bit order. -/
def splitCross : FiniteRoutine Port :=
  (copySlots.followedBy (SortGather.skip.onPorts gatherPorts)).followedBy
    (reverseOnto .scratch2 .crossSend)

/-- Tick cost for separating a complete outgoing block of five-word records from the incident
stream and restoring it in forward bit order. -/
def splitCost (slots w : ℕ) := slots*(40*w+17)+4

theorem splitCross_runs (n w : ℕ) (s : Stacks Port) (data tail : List Bool)
    (hlen : data.length = n*(5*w)) (hb : s .crossReceive = data ++ tail)
    (hc : s .crossSend = []) (hw : s .width = List.replicate w true)
    (hn : s .slots = List.replicate n true) (ht : s .scratch1 = []) (hu : s .scratch2 = []) :
    splitCross.Runs (splitCost n w) s
      (Function.update (Function.update s .crossReceive tail) .crossSend data) := by
  let m := Function.update s Port.scratch1 (List.replicate n true)
  have copy := SuccessorFields.prependCopy_runs Port.slots .scratch1 .scratch2
    (by decide) (by decide) (by decide) s hu
  rw [hn, ht, List.append_nil, List.length_replicate] at copy
  let u := Function.update (Function.update s Port.crossReceive tail) .scratch2 data.reverse
  have move := SortGather.skip_runs w n data tail [] (s .current) (s .next) hlen
  simp only [List.append_nil] at move
  have lifted : (SortGather.skip.onPorts gatherPorts).Runs (n*(30*w+12)+1) m u := by
    apply SortGather.skip.runs_onPorts_framed injective_gatherPorts move
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, m, hb, hw, hu, hc]
    · intro j
      cases j <;> simp [gatherPorts, SortGather.store, u, ht, hw, hc]
    · intro j hj
      have h₁ := Ne.symm (hj .block)
      have h₂ := Ne.symm (hj .saved)
      have h₃ := Ne.symm (hj .offset)
      simp only [gatherPorts] at h₁ h₂ h₃
      simp [u, m, h₁, h₂, h₃]
  let out := Function.update (Function.update s Port.crossReceive tail) .crossSend data
  have rewind := reverseOnto_runs (src := Port.scratch2) (dst := .crossSend) (by decide) u out
    (by simp [out, hu]) (by simp [u, out, hc]) (by
      intro j h₁ h₂
      simp [u, out, h₁, h₂])
  simp only [u, Function.update_self, List.length_reverse, hlen] at rewind
  have h := (FiniteRoutine.Runs.followedBy copy lifted).followedBy rewind
  unfold splitCross copySlots
  convert h using 1
  unfold splitCost
  ring

def clearCurrent : FiniteRoutine Port := .ofRoutine {
  entry := ()
  code := fun _ => .pop .current fun b => b.map fun _ => () }

private theorem clearCurrent_runs (s : Stacks Port) :
    clearCurrent.Runs ((s .current).length+1) s (Function.update s .current []) := by
  generalize hx : s Port.current = xs
  induction xs generalizing s with
  | nil =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    exact .cons hp (.nil ..)
  | cons b xs ih =>
    have hp := StackStep.pop (s := s) (code := clearCurrent.body.standalone)
      (q := some clearCurrent.body.entry)
      (show clearCurrent.body.standalone (some clearCurrent.body.entry) =
          .pop .current (fun b => b.map fun _ => ()) from rfl)
    rw [hx] at hp
    have hr := ih (Function.update s .current xs) (Function.update_self ..)
    rw [Function.update_idem] at hr
    exact .cons hp hr

/-- Install the completed row outputs as the input of the following layer. -/
def advance : FiniteRoutine Port := clearCurrent.followedBy (reverseOnto .next .current)

theorem advance_runs (s : Stacks Port) :
    advance.Runs ((s .current).length + 2*(s .next).length + 2) s
      (Function.update (Function.update s .next []) .current (s .next).reverse) := by
  let m := Function.update s Port.current []
  let out := Function.update (Function.update s Port.next []) .current (s .next).reverse
  have move := reverseOnto_runs (src := Port.next) (dst := .current) (by decide) m out
    (by simp [out]) (by simp [out, m]) (by intro j h₁ h₂; simp [m, out, h₁, h₂])
  have h := FiniteRoutine.Runs.followedBy (clearCurrent_runs s) move
  change advance.Runs ((s .current).length+1+(2*(s .next).length+1)) s out at h
  exact (show (s .current).length+1+(2*(s .next).length+1) = (s .current).length+2*(s .next).length+2
    by omega) ▸ h

end RAMTape.SortBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.AdviceInterpreter
section
/-!
# A fixed bit-stack interpreter for Boolean circuit advice

The stream contains a gate tag followed by one or two unary operand addresses.
Each lookup preserves the valuation stack. The gate body removes its operand
bits from scratch and prepends its result to the valuation stack. The control
and the four stacks are fixed independently of the circuit, input and gate count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.AdviceInterpreter

open AdviceCircuit
open AdviceBitLookup (Port store)

def reject : Routine Port Unit := Routine.halt false
def put (v : Bool) : Routine Port Unit := Routine.push .values v

def unaryBody := Routine.popCase .result reject (put true) (put false)
def second (v : Bool) := Routine.popCase .result reject (put false) (put v)
def binaryBody := Routine.popCase .result reject (second false) (second true)

def unaryGate : FiniteRoutine Port :=
  AdviceBitLookup.routine.followedBy (.ofRoutine unaryBody)

def binaryGate : FiniteRoutine Port :=
  (AdviceBitLookup.routine.followedBy AdviceBitLookup.routine).followedBy (.ofRoutine binaryBody)

/-- Executable instruction loop. An exhausted advice stream returns to the caller. -/
def routine : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop .stream (fun _ ↦ true) unaryGate.body binaryGate.body)

private theorem update_stream (a v s r t : List Bool) :
    Function.update (store a v s r) .stream t = store t v s r := by funext i; cases i <;> simp [store]

private theorem update_values (a v s r t : List Bool) :
    Function.update (store a v s r) .values t = store a t s r := by funext i; cases i <;> simp [store]

private theorem update_result (a v s r t : List Bool) :
    Function.update (store a v s r) .result t = store a v s t := by funext i; cases i <;> simp [store]

private theorem put_runs (b : Bool) (s v : List Bool) :
    (put b).Runs 1 (store s v [] []) (store s (b :: v) [] []) := by
  simpa only [put, update_values, store] using Routine.runs_push Port.values b (store s v [] [])

private theorem unary_runs (b : Bool) (s v : List Bool) :
    unaryBody.Runs 2 (store s v [] [b]) (store s ((!b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put true) (put false) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem second_runs (a b : Bool) (s v : List Bool) :
    (second b).Runs 2 (store s v [] [a]) (store s ((a && b) :: v) [] []) := by
  cases a
  · apply Routine.runs_popCase_false (s := store s v [] [false]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true]) (t := 1) .result reject
      (put false) (put b) rfl
    rw [update_result]; exact put_runs _ _ _

private theorem binary_runs (a b : Bool) (s v : List Bool) :
    binaryBody.Runs 3 (store s v [] [b,a]) (store s ((a && b) :: v) [] []) := by
  cases b
  · apply Routine.runs_popCase_false (s := store s v [] [false, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _
  · apply Routine.runs_popCase_true (s := store s v [] [true, a]) (t := 2) .result reject
      (second false) (second true) rfl
    rw [update_result]; exact second_runs _ _ _ _

private theorem unaryGate_runs (a : ℕ) (s v : List Bool) (ha : a < v.length) :
    unaryGate.Runs (5*a+7) (store (unary a ++ s) v [] []) (store s ((!v[a]) :: v) [] []) := by
  simpa only [unaryGate, unary, List.append_assoc, List.singleton_append, Nat.add_assoc] using
    FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v s [] a ha)
      (show (FiniteRoutine.ofRoutine unaryBody).Runs 2 _ _ from unary_runs v[a] s v)

private theorem binaryGate_runs (a b : ℕ) (s v : List Bool) (ha : a < v.length) (hb : b < v.length) :
    binaryGate.Runs (5*a+5+(5*b+5)+3) (store (unary a ++ unary b ++ s) v [] [])
      (store s ((v[a] && v[b]) :: v) [] []) := by
  simpa only [binaryGate, unary, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
    FiniteRoutine.Runs.followedBy
      (FiniteRoutine.Runs.followedBy (AdviceBitLookup.routine_runs v (unary b ++ s) [] a ha)
        (by simpa only [unary, List.append_assoc, List.singleton_append] using
          AdviceBitLookup.routine_runs v s [v[a]] b hb))
      (show (FiniteRoutine.ofRoutine binaryBody).Runs 3 _ _ from binary_runs v[a] v[b] s v)

/-- A successful abstract execution is implemented by at most sixteen stack
instructions per advice bit, including the final end-of-stream test. -/
theorem routine_runs (p : List Instruction) (v u : List Bool) (hu : run p v = some u) :
    ∃ t ≤ 16 * ((encode p).length + 1), routine.Runs t (store (encode p) v [] []) (store [] u [] []) := by
  induction p generalizing v with
  | nil =>
    obtain rfl : v = u := Option.some.inj hu
    refine ⟨1, by simp [encode], ?_⟩
    change (Routine.popLoop Port.stream (fun _ ↦ true) unaryGate.body binaryGate.body).Runs
      1 (store [] v [] []) (store [] v [] [])
    exact Routine.Runs.popLoop_empty (s := store [] v [] []) Port.stream (fun _ ↦ true)
      unaryGate.body binaryGate.body rfl
  | cons i p ih =>
    cases i with
    | not a =>
      by_cases ha : a < v.length
      · have val : (Instruction.not a).value v = some (!v[a]) := by
          simp [Instruction.value, List.getElem?_eq_getElem ha]
        rw [run_cons val] at hu
        obtain ⟨t, ht, hh⟩ := ih _ hu
        refine ⟨1+(5*a+7)+t, ?_, ?_⟩
        · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
            List.length_cons, List.length_nil, List.length_replicate] at *
          omega
        · refine Routine.Runs.popLoop_false_continue (s := store (encode (.not a :: p)) v [] [])
            (tail := unary a ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
            rfl rfl ?_ hh
          rw [update_stream]
          exact unaryGate_runs a (encode p) v ha
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu
    | and a b =>
      by_cases ha : a < v.length
      · by_cases hb : b < v.length
        · have val : (Instruction.and a b).value v = some (v[a] && v[b]) := by
            simp [Instruction.value, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
          rw [run_cons val] at hu
          obtain ⟨t, ht, hh⟩ := ih _ hu
          refine ⟨1+(5*a+5+(5*b+5)+3)+t, ?_, ?_⟩
          · simp only [encode, List.flatMap_cons, Instruction.encode, unary, List.length_append,
              List.length_cons, List.length_nil, List.length_replicate] at *
            omega
          · refine Routine.Runs.popLoop_true_continue (s := store (encode (.and a b :: p)) v [] [])
              (tail := (unary a ++ unary b) ++ encode p) .stream (fun _ ↦ true) unaryGate.body binaryGate.body
              rfl rfl ?_ hh
            rw [update_stream]
            exact binaryGate_runs a b (encode p) v ha hb
        · simp [run, Instruction.value, List.getElem?_eq_getElem ha,
            List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ b)] at hu
      · simp [run, Instruction.value, List.getElem?_eq_none_iff.mpr (by omega : v.length ≤ a)] at hu

end RAMTape.AdviceInterpreter

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.EvaluatorInputBank
section
/-!
# Loading evaluator advice and exponents from a binary input

Each fixed port receives a separate field. A zero tag ends the field and a one
tag precedes a payload bit. Sending payloads in reverse order puts the original
lists on their stacks with one push per bit. The parser's finite control is
fixed by the ordered port names, independently of field lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Evaluator.InputBank

open RAMTape

def tagged : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagged bs

/-- A self-delimiting raw input field. -/
def fieldBits (bs : List Bool) : List Bool := tagged bs.reverse

private theorem length_tagged (bs : List Bool) : (tagged bs).length = 2*bs.length+1 := by
  induction bs <;> simp [tagged, *]
  omega

theorem length_fieldBits (bs : List Bool) : (fieldBits bs).length = 2*bs.length+1 := by
  simp [fieldBits, length_tagged]

private theorem tagged_pair (xs : List Bool) (i : Fin xs.length) :
    (tagged xs)[2*i.val]'(by rw [length_tagged]; omega) = true ∧
      (tagged xs)[2*i.val+1]'(by rw [length_tagged]; omega) = xs[i.val] := by
  induction xs with
  | nil => exact i.elim0
  | cons b bs ih =>
    cases i using Fin.cases with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      simp only [Fin.val_succ, Nat.mul_succ, tagged, List.getElem_cons_succ]
      exact ih j

private theorem tagged_end (xs : List Bool) :
    (tagged xs)[2*xs.length]'(by rw [length_tagged]; omega) = false := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simpa only [List.length_cons, Nat.mul_succ, tagged, List.getElem_cons_succ] using ih

theorem fieldBits_tag (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val]'(by rw [length_fieldBits]; omega) = true :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).1

theorem fieldBits_payload (xs : List Bool) (i : Fin xs.length) :
    (fieldBits xs)[2*i.val+1]'(by rw [length_fieldBits]; omega) = xs.reverse[i.val]'(by simp) :=
  (tagged_pair xs.reverse ⟨i.val, by simp⟩).2

theorem fieldBits_end (xs : List Bool) :
    (fieldBits xs)[2*xs.length]'(by rw [length_fieldBits]; omega) = false := by
  simpa only [fieldBits, List.length_reverse] using tagged_end xs.reverse

/-- Finite control for reading tagged input fields and pushing each payload bit onto its named
stack. -/
inductive Phase where
  | tag | bit | push (b : Bool) | reject
  deriving DecidableEq, Fintype

/-- Port `none` contains the raw input. All output ports have the form
`some k`, so reading a field never overwrites an unread input bit. -/
def readField {K : Type} (k : K) : Routine (Option K) Phase where
  entry := .tag
  code
    | .tag => .pop none fun b ↦ match b with
      | none => some .reject | some false => none | some true => some .bit
    | .bit => .pop none fun b ↦ some (b.elim .reject .push)
    | .push b => .push (some k) b (some .tag)
    | .reject => .halt false

/-- Place the raw stream on the input stack and a bank on the output stacks. -/
def frame {K : Type} (raw : List Bool) (bank : Stacks K) : Stacks (Option K)
  | none => raw
  | some k => bank k

variable {K : Type} [DecidableEq K]

private theorem put_raw (raw raw' : List Bool) (bank : Stacks K) :
    Function.update (frame raw bank) none raw' = frame raw' bank := by
  funext k
  cases k <;> simp [frame]

private theorem put_port (raw bs : List Bool) (bank : Stacks K) (k : K) :
    Function.update (frame raw bank) (some k) bs = frame raw (Function.update bank k bs) := by
  funext j
  cases j with
  | none => simp [frame]
  | some i => by_cases h : i = k <;> simp [frame, h]

private theorem read_tagged (k : K) (bits tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bits.length+1) (frame (tagged bits ++ tail) bank)
      (frame tail (Function.update bank k (bits.reverse ++ bank k))) := by
  induction bits generalizing bank with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append,
      Function.update_eq_self]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, tagged, List.cons_append, List.nil_append, List.head?_cons, List.tail_cons, put_raw]
    exact .nil ..
  | cons b bits ih =>
    rw [show 3*(b::bits).length+1 = ((3*bits.length+1)+1)+1+1 by simp; omega]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [tagged, List.cons_append, frame, List.head?_cons, List.tail_cons, put_raw]
    apply StackRuns.cons (StackStep.pop (code := (readField k).standalone) rfl)
    simp only [frame, List.head?_cons, List.tail_cons, put_raw, Option.elim_some]
    apply StackRuns.cons (StackStep.push (code := (readField k).standalone) rfl)
    have h := ih (Function.update bank k (b::bank k))
    simp only [Function.update_self, Function.update_idem] at h
    simp only [frame, put_port, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact h

/-- Reading one field consumes its terminator and leaves the next field at
the top of the input. It uses three instructions per bit and one for the tag. -/
theorem readField_runs (k : K) (bs tail : List Bool) (bank : Stacks K) :
    (readField k).Runs (3*bs.length+1) (frame (fieldBits bs ++ tail) bank)
      (frame tail (Function.update bank k (bs ++ bank k))) := by
  simpa [fieldBits] using read_tagged k bs.reverse tail bank

/-- The ordered fields are fixed when the input parser is compiled. -/
def reader : List K → FiniteRoutine (Option K)
  | [] => .ret
  | k :: ks => (FiniteRoutine.ofRoutine (readField k)).followedBy (reader ks)

/-- Raw binary serialization of the selected ports, in their specified order. -/
def rawInput (ks : List K) (data : Stacks K) : List Bool :=
  ks.flatMap (fun k ↦ fieldBits (data k))

private def load (data : Stacks K) : List K → Stacks K → Stacks K
  | [], bank => bank
  | k :: ks, bank => load data ks (Function.update bank k (data k ++ bank k))

private theorem reader_runs (ks : List K) (data bank : Stacks K) (tail : List Bool) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data ++ tail) bank) (frame tail (load data ks bank)) := by
  induction ks generalizing bank with
  | nil => exact Routine.runs_ret _
  | cons k ks ih =>
    have h := FiniteRoutine.Runs.followedBy (a := .ofRoutine (readField k))
      (readField_runs k (data k) (rawInput ks data ++ tail) bank) (ih _)
    simpa only [reader, rawInput, load, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.append_assoc, Nat.add_assoc] using h

private theorem load_apply (ks : List K) (data bank : Stacks K) (hks : ks.Nodup) (k : K) :
    load data ks bank k = if k ∈ ks then data k ++ bank k else bank k := by
  induction ks generalizing bank with
  | nil => simp [load]
  | cons j ks ih =>
    rw [load, ih _ hks.of_cons]
    by_cases he : k = j
    · subst k
      simp [hks.notMem]
    · simp [he]

/-- From the raw input alone, restore the complete named evaluator bank.
Advice fields and runtime exponent fields have independent data and lengths. -/
theorem load_input_runs (ks : List K) (hks : ks.Nodup) (hall : ∀ k, k ∈ ks) (data : Stacks K) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    simp only [load_apply ks data _ hks k, hall k, ite_true, List.append_nil]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

/-- Initially empty scratch stacks need no fields in the raw stream. -/
theorem load_selected_runs (ks : List K) (hks : ks.Nodup) (data : Stacks K)
    (outside : ∀ k, k ∉ ks → data k = []) :
    (reader ks).Runs ((ks.map (fun k ↦ 3*(data k).length+1)).sum+1)
      (frame (rawInput ks data) (fun _ ↦ [])) (frame [] data) := by
  have h : load data ks (fun _ ↦ []) = data := by
    funext k
    rw [load_apply ks data _ hks k]
    by_cases hk : k ∈ ks <;> simp [hk, outside]
  simpa only [List.append_nil, h] using reader_runs ks data (fun _ ↦ []) []

omit [DecidableEq K] in
/-- Encoding the advice block and the exponent block separately concatenates
their raw streams; changing an exponent does not change any advice field. -/
theorem rawInput_append (advice exponents : List K) (data : Stacks K) :
    rawInput (advice ++ exponents) data = rawInput advice data ++ rawInput exponents data :=
  List.flatMap_append ..

end Evaluator.InputBank

end VPVNP
end Computability
end OAI
end
end
