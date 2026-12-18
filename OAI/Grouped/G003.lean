module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Compact.P013
public import OAI.Compact.P007
public import Mathlib.Data.Set.Finite.List
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import OAI.Compact.P009
public import OAI.Compact.P012
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import OAI.Fused.B0104
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

-- CLEAN MODULE OAI.Compact.P023
section


-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMFinite
section


/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

deriving instance Fintype for Event

/-- A report list with boundedly many calls, each of which fits its instruction fuel. -/
abbrev BoundedReports (w fuel maxCalls : ℕ) :=
  {rs : List (Report w) // rs.length ≤ maxCalls ∧ ∀ r ∈ rs, r.events.length < fuel}

theorem finite_shortReports (w fuel : ℕ) :
    Finite {r : Report w // r.events.length < fuel} := by
  let : Finite {es : List (Event w) // es.length < fuel} := List.finite_length_lt _ _
  let encode (r : {r : Report w // r.events.length < fuel}) :
      {es : List (Event w) // es.length < fuel} × Option (Word w) :=
    (⟨r.val.events, r.property⟩, r.val.result)
  apply Finite.of_injective encode
  rintro ⟨⟨es, s⟩, _⟩ ⟨⟨fs, t⟩, _⟩ h
  simpa [encode] using h

instance (w fuel maxCalls : ℕ) : Finite (BoundedReports w fuel maxCalls) := by
  let Short := {r : Report w // r.events.length < fuel}
  let : Finite Short := finite_shortReports w fuel
  let : Finite {rs : List Short // rs.length ≤ maxCalls} := List.finite_length_le _ _
  let encode (rs : BoundedReports w fuel maxCalls) : {rs : List Short // rs.length ≤ maxCalls} :=
    ⟨rs.val.attachWith _ rs.property.2, List.length_attachWith.le.trans rs.property.1⟩
  apply Finite.of_injective encode
  intro rs ts he
  apply Subtype.ext
  simpa [encode, Short] using congrArg (fun xs => xs.val.map (Subtype.val : Short → Report w)) he

/-- Every locally replayed call obeys its own instruction bound. -/
theorem localSegment_event_bound {P : Program w C} {fuel s rs}
    (h : LocalSegment P fuel s rs) : ∀ r ∈ rs, r.events.length < fuel := by
  induction rs generalizing s with
  | nil => simp
  | cons a rs ih =>
    cases s with
    | none => contradiction
    | some s =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h.1.length_lt
      · exact ih h.2 _ hmem

/-- The cost cap bounds the total number of calls, including calls without probes. -/
theorem boundedReports_of_localSegment {P : Program w C} {fuel maxCalls s rs}
    (h : LocalSegment P fuel s rs) (hc : RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    rs.length ≤ maxCalls ∧ ∀ r ∈ rs, r.events.length < fuel := by
  rw [RAMBuckets.cost_eq_length_add_probes] at hc
  exact ⟨by omega, localSegment_event_bound h⟩

theorem finite_verifiedReports {P : Program w C} {fuel initial m withinCaps maxCalls}
    (hcap : ∀ rs, withinCaps rs → RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    Finite (VerifiedReports P fuel initial m withinCaps) := by
  let encode (r : VerifiedReports P fuel initial m withinCaps) : BoundedReports w fuel maxCalls :=
    ⟨r.val, boundedReports_of_localSegment r.property.1 (hcap _ r.property.2.2.2)⟩
  exact Finite.of_injective encode fun _ _ he => Subtype.ext (congrArg (fun t : BoundedReports w fuel maxCalls => t.val) he)

theorem finite_actualPaths {P : Program w C} {fuel initial m withinCaps maxCalls}
    (hcap : ∀ rs, withinCaps rs → RAMBuckets.cost Report.probes rs ≤ maxCalls) :
    Finite (ActualPaths P fuel initial m withinCaps) := by
  let := finite_verifiedReports (P := P) (fuel := fuel) (initial := initial) (m := m) hcap
  exact Finite.of_equiv _ (reportEquiv P fuel initial m withinCaps).symm

/-- Pairing a shared assignment with separate local witnesses enforces precisely
all the local checks on the pair. -/
def siteWitnessEquiv {Shared Site : Type*} {Local : Site → Type*}
    (valid : Shared → (i : Site) → Local i → Prop) :
    {t : Shared × ((i : Site) → Local i) // ∀ i, valid t.1 i (t.2 i)} ≃
      ((b : Shared) × ((i : Site) → {r : Local i // valid b i r})) where
  toFun t := ⟨t.val.1, fun i => ⟨t.val.2 i, t.property i⟩⟩
  invFun t := ⟨⟨t.1, fun i => (t.2 i).val⟩, fun i => (t.2 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Counting independent local witnesses after fixing the shared assignment
turns the number of transcripts into a sum of products. -/
theorem card_siteWitnesses {Shared Site : Type*} [Fintype Shared] [Fintype Site]
    {Local : Site → Type*} [∀ i, Finite (Local i)] (valid : Shared → (i : Site) → Local i → Prop) :
    Nat.card {t : Shared × ((i : Site) → Local i) // ∀ i, valid t.1 i (t.2 i)} =
      ∑ b, ∏ i, Nat.card {r : Local i // valid b i r} := by
  rw [Nat.card_congr (siteWitnessEquiv valid), Nat.card_sigma]
  simp only [Nat.card_pi]

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0075x0
section


-- SOURCE OAI.Computability.VPVNP.RAMTapeBoundaryField
section
/-!
# Scanning one field of adjacent boundary records

A unary stack determines the field width. The control reads one pair of bits
per mark, saves the right bit, and moves the mark to a second stack. On reaching
the end of the width stack, it restores all marks for the next field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Boundary.Field

/-- Ports for two field streams, the unary width and its temporary copy, and saved right-hand
bits. -/
inductive Port where
  | width | widthBack | left | right | saved
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Construct the field-scanner bank from the width, restoration, input, and saved-bit stacks. -/
def store (width widthBack left right saved : List Bool) : Stacks Port
  | .width => width
  | .widthBack => widthBack
  | .left => left
  | .right => right
  | .saved => saved

/-- Field-scanning control carrying a comparison accumulator through paired reads, bit saving,
and width restoration. -/
inductive State (F : Type*) where
  | tick (f : F)
  | readLeft (f : F)
  | readRight (f : F) (a : Bool)
  | save (f : F) (b : Bool)
  | mark (f : F)
  | rewindWidth (f : F)
  | restoreMark (f : F)
  | done (f : F)
  | reject
  deriving DecidableEq, Fintype

variable {F : Type*} (step : F → Bool → Bool → F)

/-- Consume one bit pair per width mark, apply the comparison update, save the right bit, and
restore the width for the next field. -/
def code : StackCode Port (State F)
  | .tick f => .pop .width fun x => x.elim (.rewindWidth f) fun _ => .readLeft f
  | .readLeft f => .pop .left fun x => x.elim .reject (.readRight f)
  | .readRight f a => .pop .right fun x => x.elim .reject fun b => .save (step f a b) b
  | .save f b => .push .saved b (.mark f)
  | .mark f => .push .widthBack true (.tick f)
  | .rewindWidth f => .pop .widthBack fun x => x.elim (.done f) fun _ => .restoreMark f
  | .restoreMark f => .push .width true (.rewindWidth f)
  | .done _ => .halt true
  | .reject => .halt false

/-- Apply the field comparison update to consecutive bit pairs until either list ends. -/
def fold : F → List Bool → List Bool → F
  | f, a :: xs, b :: ys => fold (step f a b) xs ys
  | f, _, _ => f

private theorem update_width (w v l r s u : List Bool) :
    Function.update (store w v l r s) .width u = store u v l r s := by
  funext p; cases p <;> rfl

private theorem update_back (w v l r s u : List Bool) :
    Function.update (store w v l r s) .widthBack u = store w u l r s := by
  funext p; cases p <;> rfl

private theorem update_left (w v l r s u : List Bool) :
    Function.update (store w v l r s) .left u = store w v u r s := by
  funext p; cases p <;> rfl

private theorem update_right (w v l r s u : List Bool) :
    Function.update (store w v l r s) .right u = store w v l u s := by
  funext p; cases p <;> rfl

private theorem update_saved (w v l r s u : List Bool) :
    Function.update (store w v l r s) .saved u = store w v l r u := by
  funext p; cases p <;> rfl

private theorem readPair (f : F) (a b : Bool) (w v l r s : List Bool) :
    StackRuns (code step) 5 (.tick f) (store (true :: w) v (a :: l) (b :: r) s)
      (.tick (step f a b)) (store w (true :: v) l r (b :: s)) := by
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_width]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_left]
  refine .cons (.pop rfl) ?_
  simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_right]
  refine .cons (.push rfl) ?_
  simp only [store, update_saved]
  refine .cons (.push rfl) ?_
  simp only [store, update_back]
  exact .nil ..

private theorem collect (f : F) (xs ys l r s : List Bool) (n : ℕ)
    (h : xs.length = ys.length) :
    StackRuns (code step) (5 * xs.length + 1) (.tick f)
      (store (List.replicate xs.length true) (List.replicate n true) (xs ++ l) (ys ++ r) s)
      (.rewindWidth (fold step f xs ys))
      (store [] (List.replicate (xs.length + n) true) l r (ys.reverse ++ s)) := by
  induction xs generalizing f ys n s with
  | nil =>
    have hy : ys = [] := List.length_eq_zero_iff.mp h.symm
    subst ys
    simp only [List.length_nil, List.replicate_zero, List.nil_append, Nat.zero_add, Nat.mul_zero,
      List.reverse_nil, fold]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, update_width]
    exact .nil ..
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have h₁ := readPair step f a b (List.replicate xs.length true) (List.replicate n true)
        (xs ++ l) (ys ++ r) s
      have h₂ := ih (step f a b) ys (b :: s) (n+1) (Nat.succ.inj h)
      rw [List.replicate_succ (n := n)] at h₂
      simpa [List.replicate_succ, fold, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        List.reverse_cons, List.append_assoc] using h₁.trans h₂

private theorem rewind (f : F) (n : ℕ) (w l r s : List Bool) :
    StackRuns (code step) (2 * n + 1) (.rewindWidth f) (store w (List.replicate n true) l r s)
      (.done f) (store (List.replicate n true ++ w) [] l r s) := by
  induction n generalizing w with
  | zero =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.replicate_zero, List.head?_nil, List.tail_nil, Option.elim_none, update_back,
      List.nil_append]
    exact .nil ..
  | succ n ih =>
    have hh : 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 := by omega
    rw [hh, List.replicate_succ]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, List.tail_cons, Option.elim_some, update_back]
    refine .cons (.push rfl) ?_
    simp only [store, update_width]
    have hr := ih (true :: w)
    rw [← List.singleton_append (x := true), ← List.append_assoc, ← List.replicate_succ'] at hr
    exact hr

/-- A field of width `xs.length` takes five instructions per pair and two per
restored mark. The two additional pops detect the ends of the width stacks. -/
theorem runs (f : F) (xs ys leftTail rightTail saved : List Bool) (h : xs.length = ys.length) :
    StackRuns (code step) (7 * xs.length + 2) (.tick f)
      (store (List.replicate xs.length true) [] (xs ++ leftTail) (ys ++ rightTail) saved)
      (.done (fold step f xs ys))
      (store (List.replicate xs.length true) [] leftTail rightTail (ys.reverse ++ saved)) := by
  have h₁ := collect step f xs ys leftTail rightTail saved 0 h
  have h₂ := rewind step (fold step f xs ys) xs.length [] leftTail rightTail (ys.reverse ++ saved)
  simp only [List.replicate_zero, Nat.add_zero] at h₁
  simp only [List.append_nil] at h₂
  exact (show 5 * xs.length + 1 + (2 * xs.length + 1) = 7 * xs.length + 2 by omega) ▸ h₁.trans h₂

end RAMTape.Boundary.Field

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackScan
section
/-!
# Seeking an addressed bit stack

The finite counter counts delimiters. Every saved cell, including an internal
blank, takes exactly three physical transitions and two scratch cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem scan_cell (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (x : Symbol)
    (data saved : List Symbol) :
    Runs (rows code) 3 (.seek q i) (tapeList (x :: data)) (tapeList (scratch saved))
      (.seek q (remaining i x)) (tapeList data) (tapeList (scratch (x :: saved))) := by
  apply Runs.cons (show rows code (.seek q i) (tapeList (x :: data)).head
    (tapeList (scratch saved)).head = .one (.next (.stash q (remaining i x) x) 0 2
    (tapeList (scratch saved)).head 1) by simp [rows, hi])
  simp only [pop_cell, left_for_push]
  apply Runs.cons rfl
  simp only [update_stay, write_left]
  apply Runs.cons rfl
  simp only [update_stay, replace_top]
  exact .nil ..

private theorem scan_field (q : Q) (i : Fin (k+1)) (hi : i.val ≠ 0) (s : List Bool)
    (data saved : List Symbol) :
    Runs (rows code) (3 * (s.length + 1)) (.seek q i) (tapeList (s.map bit ++ 0 :: data))
      (tapeList (scratch saved)) (.seek q (remaining i 0)) (tapeList data)
      (tapeList (scratch (0 :: (s.map bit).reverse ++ saved))) := by
  induction s generalizing saved with
  | nil => exact scan_cell code q i hi 0 data saved
  | cons b s ih =>
    have hcell := scan_cell code q i hi (bit b) (s.map bit ++ 0 :: data) saved
    have hbit : remaining i (bit b) = i := by cases b <;> simp [bit, remaining]
    rw [hbit] at hcell
    have h := hcell.trans (ih (bit b :: saved))
    simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, List.append_assoc] using h

/-- The target stack follows the explicitly listed prefix of stacks. -/
theorem seek_run (q : Q) (ss : List (List Bool)) (hs : ss.length ≤ k) (data saved : List Symbol) :
    Runs (rows code) (3 * (fields ss).length) (.seek q ⟨ss.length, by omega⟩)
      (tapeList (fields ss ++ data)) (tapeList (scratch saved))
      (.seek q 0) (tapeList data) (tapeList (scratch ((fields ss).reverse ++ saved))) := by
  induction ss generalizing saved with
  | nil => exact .nil ..
  | cons s ss ih =>
    let i : Fin (k+1) := ⟨ss.length+1, by simp only [List.length_cons] at hs; omega⟩
    have hr : remaining i 0 = ⟨ss.length, by simp at hs; omega⟩ := by
      apply Fin.ext
      simp [remaining, i]
    have hfield := scan_field code q i (by simp [i]) s (fields ss ++ data) saved
    rw [hr] at hfield
    have htail := ih (by simp at hs; omega) (0 :: (s.map bit).reverse ++ saved)
    simpa [i, Nat.mul_add, Nat.mul_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hfield.trans htail

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackAccess
section
/-!
# A literal stack operation at any address

The machine returns to the beginning of the packed stack bank with empty
scratch. The exact cost depends on the number of preceding cells, not on
the value stored in the addressed stack.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

/-- The primary tape's complete representation of a finite stack bank. -/
def packed (s : Stacks (Fin k)) := fields (List.ofFn s)

/-- Stack fields before the selected ordinal in the packed bank. -/
def before (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).take i.val
/-- Stack fields after the selected ordinal in the packed bank. -/
def later (s : Stacks (Fin k)) (i : Fin k) := (List.ofFn s).drop (i.val+1)

theorem length_before (s : Stacks (Fin k)) (i : Fin k) : (before s i).length = i.val := by
  simp [before]

private theorem fields_append (ss tt : List (List Bool)) :
    fields (ss ++ tt) = fields ss ++ fields tt := List.flatMap_append ..

private theorem ofFn_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    List.ofFn (Function.update s i a) = (List.ofFn s).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [List.getElem_ofFn, List.getElem_set]
  by_cases he : i.val = j
  · subst j
    simp
  · simp [he, Function.update_of_ne (show (⟨j, by simpa using hj⟩ : Fin k) ≠ i by
      intro h; exact he (congrArg Fin.val h).symm)]

theorem packed_set (s : Stacks (Fin k)) (i : Fin k) (a : List Bool) :
    packed (Function.update s i a) = fields (before s i) ++ a.map bit ++ 0 :: fields (later s i) := by
  simp only [packed, ofFn_set, List.set_eq_take_append_cons_drop, List.length_ofFn,
    i.isLt, ↓reduceIte, fields_append, fields_cons, List.append_assoc, before, later]

theorem packed_split (s : Stacks (Fin k)) (i : Fin k) :
    packed s = fields (before s i) ++ (s i).map bit ++ 0 :: fields (later s i) := by
  simpa using packed_set s i (s i)

private theorem reach (q : Q) (s : Stacks (Fin k)) (i : Fin k)
    (h : ∀ a b, rows code (.ready q) a b = .one (.next (.seek q i.castSucc) a 0 b 0)) :
    Runs (rows code) (3 * (fields (before s i)).length + 1) (.ready q) (tapeList (packed s))
      (tapeList []) (.seek q 0) (tapeList ((s i).map bit ++ 0 :: fields (later s i)))
      (tapeList (scratch (fields (before s i)).reverse)) := by
  apply Runs.cons (h _ _)
  simp only [update_stay]
  rw [packed_split s i, List.append_assoc]
  have hp := seek_run code q (before s i) (by simp [length_before]) ((s i).map bit ++ 0 :: fields (later s i)) []
  have hi : (⟨(before s i).length, by rw [length_before]; omega⟩ : Fin (k+1)) = i.castSucc :=
    Fin.ext (length_before s i)
  rw [hi] at hp
  simpa [scratch] using hp

theorem push_run {q q' : Q} {i : Fin k} {b : Bool} (h : code q = .push i b q')
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 4) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready q') (tapeList (packed (Function.update s i (b :: s i)))) (tapeList []) := by
  let pre := fields (before s i)
  let data := (s i).map bit ++ 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 2 (.seek q 0) (tapeList data) (tapeList (scratch pre.reverse))
      (.restore q') (tapeList (bit b :: data)) (tapeList (scratch pre.reverse)) := by
    apply Runs.cons (show rows code (.seek q 0) _ _ = .one (.next (.pushing q' b) (tapeList data).head 1 (tapeList (scratch pre.reverse)).head 0)
      by simp [rows, h])
    simp only [left_for_push, update_stay]
    apply Runs.cons rfl
    simp only [replace_top, update_stay]
    exact .nil ..
  have hs := (hr.trans hp).trans (restore_run code q' pre.reverse (bit b :: data))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc, List.map_cons, List.cons_append]
  convert hs using 1
  dsimp [pre]
  omega

theorem pop_run {q : Q} {i : Fin k} {f : Option Bool → Q} (h : code q = .pop i f)
    (s : Stacks (Fin k)) :
    Runs (rows code) (6 * (fields (before s i)).length + 3) (.ready q) (tapeList (packed s)) (tapeList [])
      (.ready (f (s i).head?)) (tapeList (packed (Function.update s i (s i).tail))) (tapeList []) := by
  let pre := fields (before s i)
  let suffix := 0 :: fields (later s i)
  have hr := reach code q s i (by simp [rows, h])
  have hp : Runs (rows code) 1 (.seek q 0) (tapeList ((s i).map bit ++ suffix))
      (tapeList (scratch pre.reverse)) (.restore (f (s i).head?))
      (tapeList ((s i).tail.map bit ++ suffix)) (tapeList (scratch pre.reverse)) := by
    cases hh : s i with
    | nil =>
      have hs := Runs.single (code := rows code) (q := .seek q 0) (t := tapeList suffix)
        (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f none)) (tapeList suffix).head 0 (tapeList (scratch pre.reverse)).head 0) by simp [rows, h, suffix])
      simpa [update_stay] using hs
    | cons b bs =>
      have hs := Runs.single (code := rows code) (q := .seek q 0)
        (t := tapeList (bit b :: (bs.map bit ++ suffix))) (u := tapeList (scratch pre.reverse))
        (show rows code (.seek q 0) _ _ = .one (.next (.restore (f (some b))) 0 2 (tapeList (scratch pre.reverse)).head 0)
          by cases b <;> simp [rows, h, bit])
      simpa [pop_cell, update_stay] using hs
  have hs := (hr.trans hp).trans (restore_run code (f (s i).head?) pre.reverse ((s i).tail.map bit ++ suffix))
  simp only [List.length_reverse, List.reverse_reverse] at hs
  rw [packed_set, List.append_assoc]
  convert hs using 1
  dsimp [pre]
  omega

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackClock
section
/-!
# Path counts and clock of the physical stack interpreter

At most one packed cell is added by each stack instruction. Seeking and
restoring any stack costs at most six transitions per preceding cell, plus
four for dispatch and the operation itself. Every virtual choice is a
single literal two-record row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

variable {k : ℕ} {Q : Type*} (code : StackCode (Fin k) Q)

private theorem before_le (s : Stacks (Fin k)) (i : Fin k) :
    (fields (before s i)).length ≤ (packed s).length := by
  rw [packed_split s i]
  simp

theorem step_size {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    (packed s').length ≤ (packed s).length + 1 := by
  cases h with
  | goto => omega
  | push =>
    rename_i i b _
    rw [packed_set, packed_split s i]
    simp
    omega
  | pop =>
    rename_i i _ _
    rw [packed_set, packed_split s i]
    simp
    omega

theorem step_run {s s' : Stacks (Fin k)} {q q' : Q} (h : StackStep code q s q' s') :
    ∃ ticks ≤ 6*(packed s).length+4, Runs (rows code) ticks
      (.ready q) (tapeList (packed s)) (tapeList []) (.ready q') (tapeList (packed s')) (tapeList []) := by
  cases h with
  | push h =>
    exact ⟨_, Nat.add_le_add_right (Nat.mul_le_mul_left 6 (before_le ..)) _, push_run code h s⟩
  | pop h =>
    rename_i i f
    have hb := before_le s i
    exact ⟨_, by omega, pop_run code h s⟩
  | goto h =>
    refine ⟨1, by omega, ?_⟩
    apply Runs.cons (show rows code (.ready q) _ _ =
      .one (.next (.ready q') (tapeList (packed s)).head 0 (tapeList []).head 0) by simp [rows, h])
    simp only [update_stay]
    exact .nil ..

variable [Fintype Q]

/-- Accepting path count on the packed primary tape and initially empty scratch tape. -/
noncomputable abbrev physical (start : Q) (ticks : ℕ) (q : Q) (s : Stacks (Fin k)) :=
  count (.ready start) (rows code) ticks (.ready q) (tapeList (packed s)) (tapeList [])

private theorem count_step (start : Q) {t B ticks : ℕ} {q s q' s'}
    (h : StackStep code q s q' s') (hsize : (packed s).length+t+1 ≤ B)
    (hclock : (t+1)*(6*B+4) ≤ ticks)
    (ih : ∀ left, (packed s').length+t ≤ B → t*(6*B+4) ≤ left →
      physical code start left q' s' = stackPaths code t q' s') :
    physical code start ticks q s = stackPaths code t q' s' := by
  obtain ⟨d, hd, run⟩ := step_run code h
  have hg := step_size code h
  have hb : d ≤ 6*B+4 := by omega
  rw [Nat.succ_mul] at hclock
  have he : ticks - d + d = ticks := by omega
  have hr := run.count (.ready start) (ticks-d)
  rw [he] at hr
  exact hr.trans (ih _ (by omega) (by omega))

/-- All virtual leaves have been reached by the indicated physical clock.
This compares the actual integer path counts, with repeated targets counted
once per incoming branch slot. -/
theorem physical_eq (start : Q) (t : ℕ) (q : Q) (s : Stacks (Fin k)) (B ticks : ℕ)
    (stops : StopsWithin code t q s) (hsize : (packed s).length+t ≤ B)
    (hclock : t*(6*B+4) ≤ ticks) :
    physical code start ticks q s = stackPaths code t q s := by
  induction t generalizing q s ticks with
  | zero => exact stops.elim
  | succ t ih =>
    cases h : code q with
    | push i b r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.push h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | pop i f =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.pop h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | goto r =>
      simp only [StopsWithin, h] at stops
      simp only [stackPaths, h]
      exact count_step code start (.goto h) (by omega) hclock (fun _ => ih _ _ _ stops)
    | choose low high =>
      simp only [StopsWithin, h] at stops
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, update_stay, stackPaths]
      exact congrArg₂ Nat.add (ih low s ticks stops.1 (by omega) (by omega))
        (ih high s ticks stops.2 (by omega) (by omega))
    | halt b =>
      rw [Nat.succ_mul] at hclock
      obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
      change count _ _ (ticks+1) _ _ _ = _
      rw [paths_step]
      simp only [rows, h, after, stackPaths]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeCeilLog
section
/-!
# A finite stack control for the physical site address width

The source stack holds the input length in unary. A round consumes pairs
of marks, returning one mark per pair, including a final singleton. Every
round with at least two source marks prepends a fixed number of output
marks. The last round consumes zero or one source mark and returns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.CeilLog

/-- Stack labels for the unary length, its rounded half, and accumulated address-width marks. -/
inductive Port where
  | src | tmp | out
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Control of the repeated ceiling-halving rounds, with a finite counter for the fixed output
marks per nontrivial round. -/
inductive Phase (B : ℕ) where
  | scan | second | firstHalf
  | pair | save | skip
  | emit (marks : Fin (B+1))
  | transfer | put | done
  deriving DecidableEq, Fintype

/-- Each nontrivial round emits the fixed `B` bits. The changing count is
stored in unary on the stacks. -/
def code (B : ℕ) : StackCode Port (Phase B)
  | .scan => .pop .src fun b ↦ b.elim .done (fun _ ↦ .second)
  | .second => .pop .src fun b ↦ b.elim .done (fun _ ↦ .firstHalf)
  | .firstHalf => .push .tmp true .pair
  | .pair => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .save)
  | .save => .push .tmp true .skip
  | .skip => .pop .src fun b ↦ b.elim (.emit (Fin.last B)) (fun _ ↦ .pair)
  | .emit i => if h : i.val = 0 then .goto .transfer
    else .push .out true (.emit ⟨i.val - 1, by have := i.isLt; omega⟩)
  | .transfer => .pop .tmp fun b ↦ b.elim .scan (fun _ ↦ .put)
  | .put => .push .src true .transfer
  | .done => .halt true

/-- Place the supplied bit lists on the length, intermediate, and width-output stacks. -/
def store (src tmp out : List Bool) : Stacks Port
  | .src => src
  | .tmp => tmp
  | .out => out

private abbrev ones (n : ℕ) := List.replicate n true

private theorem update_store (x t o v : List Bool) (k : Port) :
    Function.update (store x t o) k v = match k with
      | .src => store v t o
      | .tmp => store x v o
      | .out => store x t v := by
  funext i
  cases k <;> cases i <;> simp [store]

local macro "stack_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, update_store])

private theorem pairs_run (B n : ℕ) (t o : List Bool) :
    StackRuns (code B) (n + (n+1)/2 + 1) .pair (store (ones n) t o)
      (.emit (Fin.last B)) (store [] (ones ((n+1)/2) ++ t) o) := by
  induction n using Nat.twoStepInduction generalizing t with
  | zero => stack_step; exact .nil ..
  | one => stack_step; stack_step; stack_step; exact .nil ..
  | more n ih _ =>
    have hhalf : (n+2+1)/2 = (n+1)/2 + 1 := by omega
    rw [hhalf, show n+2+((n+1)/2+1)+1 = (n+(n+1)/2+1)+1+1+1 by omega]
    change StackRuns _ _ _ (store (true :: true :: ones n) t o) _ _
    stack_step
    stack_step
    stack_step
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using
      ih (true :: t)

private theorem emit_run (B : ℕ) (k : ℕ) (hk : k ≤ B) (t o : List Bool) :
    StackRuns (code B) (k+1) (.emit ⟨k, by omega⟩) (store [] t o)
      .transfer (store [] t (ones k ++ o)) := by
  induction k generalizing o with
  | zero => exact .cons (.goto (by simp [code])) (.nil ..)
  | succ k ih =>
    have h : code B (.emit ⟨k+1, by omega⟩) = .push .out true (.emit ⟨k, by omega⟩) := by
      simp [code]
    refine .cons (.push h) ?_
    simpa only [ones, store, update_store, List.replicate_succ', List.append_assoc, List.singleton_append]
      using ih (by omega) (true :: o)

private theorem transfer_run (B k : ℕ) (x o : List Bool) :
    StackRuns (code B) (2*k+1) .transfer (store x (ones k) o) .scan (store (ones k ++ x) [] o) := by
  induction k generalizing x with
  | zero => stack_step; exact .nil ..
  | succ k ih =>
    simp only [Nat.mul_succ]
    change StackRuns _ _ _ (store x (true :: ones k) o) _ _
    stack_step
    stack_step
    simpa only [ones, List.replicate_succ', List.append_assoc, List.singleton_append] using ih (true :: x)

private theorem round_run (B n : ℕ) (o : List Bool) :
    let m := (n+2+1)/2
    StackRuns (code B) (n+2 + 3*m + B + 3) .scan (store (ones (n+2)) [] o)
      .scan (store (ones m) [] (ones B ++ o)) := by
  let m := (n+2+1)/2
  have hp := pairs_run B n [true] o
  have hstack : ones ((n+1)/2) ++ [true] = ones m := by
    rw [show m = (n+1)/2+1 by dsimp [m]; omega]
    exact List.replicate_succ'.symm
  rw [hstack] at hp
  have he := emit_run B B le_rfl (ones m) o
  have ht := transfer_run B m [] (ones B ++ o)
  rw [List.append_nil] at ht
  have h := (hp.trans he).trans ht
  change StackRuns _ (n+2+3*m+B+3) _ (store (true :: true :: ones n) [] o) _ _
  rw [show n+2+3*m+B+3 = ((n+(n+1)/2+1 + (B+1)) + (2*m+1))+1+1+1 by dsimp [m]; omega]
  stack_step
  stack_step
  stack_step
  exact h

/-- The output stack receives exactly the site's address width
`B * Nat.clog 2 n` in unary. The source and temporary stacks finish empty.
The exact instruction count is `cost B n`, bounded by `cost_le`. -/
theorem runs (B n : ℕ) (out : List Bool) :
    StackRuns (code B) (cost B n) .scan (store (List.replicate n true) [] out)
      .done (store [] [] (List.replicate (B * Nat.clog 2 n) true ++ out)) := by
  induction n using Nat.strong_induction_on generalizing out with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [cost_zero, Nat.clog_zero_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      stack_step
      exact .nil ..
    | 1 =>
      simp only [cost_one, Nat.clog_one_right, Nat.mul_zero, List.replicate_zero, List.nil_append]
      stack_step
      stack_step
      exact .nil ..
    | n + 2 =>
      let m := (n+2+1)/2
      have h := (round_run B n out).trans (ih m (by dsimp [m]; omega) (ones B ++ out))
      rw [cost_step B (by omega : 2 ≤ n+2), clog_step (by omega : 2 ≤ n+2), Nat.mul_succ,
        List.replicate_add (B * Nat.clog 2 m) B, List.append_assoc]
      exact h

end RAMTape.CeilLog

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMUniform
section
/-!
# A single burst instruction table at different word widths

The public parameters and the machine word width depend on the input length.
The instruction destinations, operand registers, and literal constants of a
fixed program do not. A table in the finite literal format can be instantiated
at every width. Increasing the width past the literal width preserves each
constant's natural value.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.PrivateRAM

variable {p r k v w : ℕ}

/-- Resize just the immediate constants of an instruction. No opcode, register,
public-data location, jump target, or branch order is changed. -/
def Instr.resize (w : ℕ) : Instr v p r k → Instr w p r k
  | .constant dst value next => .constant dst (Fin.ofNat _ value.val) next
  | .publicWord dst i next => .publicWord dst i next
  | .stateWord dst next => .stateWord dst next
  | .copy dst src next => .copy dst src next
  | .binary op dst x y next => .binary op dst x y next
  | .loadPrivate dst a next => .loadPrivate dst a next
  | .storePrivate a src next => .storePrivate a src next
  | .jumpEq x y yes no => .jumpEq x y yes no
  | .jumpLt x y yes no => .jumpLt x y yes no
  | .choose yes no => .choose yes no
  | .readExternal dst a next => .readExternal dst a next
  | .writeExternal a src next => .writeExternal a src next
  | .returnState src => .returnState src
  | .accept => .accept
  | .reject => .reject

theorem resize_literal (hv : v ≤ w) (a : Word v) :
    (Fin.ofNat (2^w) a.val).val = a.val :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hv))

/-- The finite, length-independent part of a call program. -/
structure Template (p r k : ℕ) where
  /-- Bit width in which the fixed instruction table stores its literal constants. -/
  literalWidth : ℕ
  /-- First instruction address of this table, shared by all word-width instantiations. -/
  entry : Fin p
  /-- Instruction stored at each bounded program counter, with constants encoded at the
  template's literal width. -/
  code : Fin p → Instr literalWidth p r k

/-- Resize the table's literal constants to the runtime word width and install the supplied
public operands. -/
def Template.instantiate (t : Template p r k) (w : ℕ) (pub : Fin k → Word w) : Machine w p r k where
  entry := t.entry
  code i := (t.code i).resize w
  publicData := pub

theorem Template.constant_value (t : Template p r k) (w : ℕ) (pub : Fin k → Word w)
    (i : Fin p) (dst : Fin r) (a : Word t.literalWidth) (next : Fin p)
    (h : t.code i = .constant dst a next) (hw : t.literalWidth ≤ w) :
    (t.instantiate w pub).code i = .constant dst
      ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw)⟩ next := by
  simp [instantiate, h, Instr.resize, Fin.ext_iff, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hw))]

end BurstRAM.PrivateRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedStackRAMCode
section
/-!
# Straight-line word code for the preorder counter

Each operation emits one instruction of the finite burst machine. Guards jump to
the program's reject instruction. The same block may occupy any prescribed
sequence of program counters, so stack and counter operations can be inserted
between the loops which read nondeterministic grammar choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedStackRAM

open BurstRAM BurstRAM.PrivateRAM

variable {p r k w : ℕ}

/-- Operands of a straight-line instruction, with a two-bit literal format. -/
inductive Op (r k : ℕ) where
  | constant (dst : Fin r) (value : Word 2)
  | publicWord (dst : Fin r) (i : Fin k)
  | stateWord (dst : Fin r)
  | copy (dst src : Fin r)
  | binary (op : BinaryOp) (dst lhs rhs : Fin r)
  | read (dst addr : Fin r)
  | write (addr src : Fin r)
  | guardEq (lhs rhs : Fin r)
  | guardLt (lhs rhs : Fin r)

/-- Translate one line using the successor and rejecting program counters. -/
def Op.emit (next bad : Fin p) : Op r k → Instr 2 p r k
  | .constant dst v => .constant dst v next
  | .publicWord dst i => .publicWord dst i next
  | .stateWord dst => .stateWord dst next
  | .copy dst src => .copy dst src next
  | .binary op dst x y => .binary op dst x y next
  | .read dst a => .readExternal dst a next
  | .write a s => .writeExternal a s next
  | .guardEq x y => .jumpEq x y next bad
  | .guardLt x y => .jumpLt x y next bad

/-- Contents of the `r` private registers, each holding a width-`w` word. -/
abbrev Regs (w r : ℕ) := Fin r → Word w
/-- Continuation that takes the current register file and external memory and returns an
optional burst report. -/
abbrev Cont (w r : ℕ) := Regs w r → Memory w → Option (Report w)

/-- Register, external-memory and event semantics of one line. -/
def Op.effect (pub : Fin k → Word w) (state : Word w) (op : Op r k)
    (regs : Regs w r) (mem : Memory w) : Option (Event w × Regs w r × Memory w) :=
  match op with
  | .constant dst v => some (.tick, Function.update regs dst (Fin.ofNat _ v.val), mem)
  | .publicWord dst i => some (.tick, Function.update regs dst (pub i), mem)
  | .stateWord dst => some (.tick, Function.update regs dst state, mem)
  | .copy dst src => some (.tick, Function.update regs dst (regs src), mem)
  | .binary op dst x y => some (.tick, Function.update regs dst (op.eval (regs x) (regs y)), mem)
  | .read dst a =>
    let v := mem (regs a).val
    some (.read (regs a) v, Function.update regs dst v, mem)
  | .write a s => some (.write (regs a) (regs s), regs, writeMemory mem (regs a) (regs s))
  | .guardEq x y => if regs x = regs y then some (.tick, regs, mem) else none
  | .guardLt x y => if regs x < regs y then some (.tick, regs, mem) else none

/-- Execute one straight-line operation, pass the resulting registers and memory to the
continuation, and prepend its event to a successful report. -/
def Op.run (pub : Fin k → Word w) (state : Word w) (op : Op r k) (next : Cont w r) :
    Cont w r := fun regs mem ↦ (op.effect pub state regs mem).bind fun (e, rs, m) =>
      (next rs m).map (Report.prepend e)

/-- Execute the straight-line block in list order before invoking the continuation with its
final registers and memory. -/
def run (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    Cont w r := ops.foldr (Op.run pub state) next

theorem run_append (a b : List (Op r k)) (pub : Fin k → Word w) (state : Word w) (next : Cont w r) :
    run (a ++ b) pub state next = run a pub state (run b pub state next) := by simp [run]

/-- Evaluate a whole block, retaining the post-state for a subsequent block. -/
def trace (pub : Fin k → Word w) (state : Word w) :
    List (Op r k) → Regs w r → Memory w → Option (List (Event w) × Regs w r × Memory w)
  | [], rs, m => some ([], rs, m)
  | op :: rest, rs, m => do
    let (e, rs, m) ← op.effect pub state rs m
    let (es, rs, m) ← trace pub state rest rs m
    return (e :: es, rs, m)

theorem run_eq_trace (ops : List (Op r k)) (pub : Fin k → Word w) (state : Word w)
    (next : Cont w r) (regs : Regs w r) (mem : Memory w) :
    run ops pub state next regs mem =
      (trace pub state ops regs mem).bind fun (es, rs, m) =>
        (next rs m).map fun t => ⟨es ++ t.events, t.result⟩ := by
  induction ops generalizing regs mem with
  | nil => simp [run, trace]
  | cons op ops ih =>
    change op.run pub state (run ops pub state next) regs mem = _
    cases he : op.effect pub state regs mem with
    | none => simp [Op.run, trace, he]
    | some a =>
      obtain ⟨e, rs, m⟩ := a
      cases ht : trace pub state ops rs m with
      | none => simp [Op.run, trace, he, ih rs m, ht]
      | some a =>
        obtain ⟨es, rs', m'⟩ := a
        cases hn : next rs' m' <;> simp [Op.run, trace, he, ih rs m, ht, hn, Report.prepend]

/-- Concatenation runs the two blocks with the actual intermediate registers and memory. -/
theorem trace_append (pub : Fin k → Word w) (state : Word w) (a b : List (Op r k))
    (regs : Regs w r) (mem : Memory w) :
    trace pub state (a ++ b) regs mem =
      (trace pub state a regs mem).bind fun (es, rs, m) =>
        (trace pub state b rs m).map fun (fs, rs', m') => (es ++ fs, rs', m') := by
  induction a generalizing regs mem with
  | nil => simp [trace]
  | cons op a ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he]
    | some t =>
      obtain ⟨e, rs, m⟩ := t
      cases ht : trace pub state a rs m with
      | none => simp [trace, he, ih, ht]
      | some t =>
        obtain ⟨es, rs', m'⟩ := t
        cases hf : trace pub state b rs' m' <;> simp [trace, he, ih, ht, hf]

/-- Registers available to surrounding blocks when no line names them as its destination. -/
def Op.destination : Op r k → Option (Fin r)
  | .constant i _ | .publicWord i _ | .stateWord i | .copy i _
  | .binary _ i _ _ | .read i _ => some i
  | .write .. | .guardEq .. | .guardLt .. => none

theorem trace_preserves {pub : Fin k → Word w} {state : Word w} {ops : List (Op r k)}
    {regs rs : Regs w r} {mem m : Memory w} {es : List (Event w)} {i : Fin r}
    (hw : ∀ op ∈ ops, op.destination ≠ some i)
    (ht : trace pub state ops regs mem = some (es, rs, m)) : rs i = regs i := by
  induction ops generalizing regs mem es with
  | nil => simp [trace] at ht; rw [ht.2.1]
  | cons op ops ih =>
    cases he : op.effect pub state regs mem with
    | none => simp [trace, he] at ht
    | some t =>
      obtain ⟨e, r₁, m₁⟩ := t
      cases hs : trace pub state ops r₁ m₁ with
      | none => simp [trace, he, hs] at ht
      | some t =>
        obtain ⟨es', r₂, m₂⟩ := t
        simp [trace, he, hs] at ht
        obtain ⟨_, rfl, rfl⟩ := ht
        rw [ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) hs]
        have hd := hw op (List.mem_cons_self ..)
        cases op <;> simp [Op.effect, Op.destination] at he hd
        all_goals first
          | exact congrFun he.2.1.symm i
          | rw [← he.2.1]; exact Function.update_of_ne (Ne.symm hd) _ _
          | exact congrFun he.2.2.1.symm i

/-- Occurrence of a block inside a possibly larger, looping instruction table. -/
inductive Contains (M : Machine w p r k) (bad : Fin p) : Fin p → List (Op r k) → Fin p → Prop
  | nil (pc : Fin p) : Contains M bad pc [] pc
  | cons {pc next stop op ops}
      (head : M.code pc = (Op.emit next bad op).resize w)
      (tail : Contains M bad next ops stop) : Contains M bad pc (op :: ops) stop

private theorem execute_reject (M : Machine w p r k) (c : Config w p r) (mem : Memory w)
    (bits : List Bool) (f : ℕ) (hb : M.code c.pc = .reject) :
    execute M.program f c mem bits = none := by
  cases f <;> simp [execute, Machine.program, hb, Instr.run]

private theorem program_step (M : Machine w p r k) (c : Config w p r) :
    M.program.step c = (M.code c.pc).run M.publicData c := rfl

/-- Native execution consumes one instruction of fuel per line and agrees
with the block semantics on registers, external memory and every event. -/
theorem Contains.execute {M : Machine w p r k} {bad start stop : Fin p} {ops : List (Op r k)}
    (h : Contains M bad start ops stop) (hb : M.code bad = .reject)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w)
    (mem : Memory w) (bits : List Bool) (f : ℕ) :
    BurstRAM.execute M.program (f + ops.length) ⟨start, state, regs, priv⟩ mem bits =
      run ops M.publicData state
        (fun regs mem ↦ BurstRAM.execute M.program f ⟨stop, state, regs, priv⟩ mem bits) regs mem := by
  induction h generalizing regs mem with
  | nil => rfl
  | @cons pc next stop op ops hhead htail ih =>
    have hre : BurstRAM.execute M.program (f + ops.length) ⟨bad, state, regs, priv⟩ mem bits = none :=
      execute_reject _ _ _ _ _ hb
    cases op <;>
      simp only [List.length_cons, BurstRAM.execute, program_step, hhead,
        Op.emit, Instr.resize, Instr.run, Config.put, run, List.foldr_cons, Op.run, Op.effect, Option.bind_some]
    all_goals first | exact congrArg (fun z => Option.map _ z) (ih _ _) | split <;> simp_all [run]

/-- Compile a whole block into a fixed table with a return and a reject instruction. -/
def template (ops : List (Op r k)) (result : Fin r) : Template (ops.length + 2) r k where
  literalWidth := 2
  entry := ⟨0, by omega⟩
  code i := if hi : i.val < ops.length then
      (ops[i.val]).emit ⟨i.val + 1, by omega⟩ ⟨ops.length + 1, by omega⟩
    else if i.val = ops.length then .returnState result else .reject

private theorem contains_indexed (M : Machine w p r k) (bad : Fin p) (ops : List (Op r k))
    (pc : Fin (ops.length+1) → Fin p)
    (hc : ∀ i : Fin ops.length, M.code (pc i.castSucc) =
      (Op.emit (pc i.succ) bad ops[i.val]).resize w) :
    Contains M bad (pc 0) ops (pc (Fin.last ops.length)) := by
  induction ops with
  | nil => exact .nil _
  | cons o ops ih =>
    apply Contains.cons (next := pc (⟨0, by simp⟩ : Fin (o :: ops).length).succ) (hc ⟨0, by simp⟩)
    exact ih (fun i => pc i.succ) (fun i => hc i.succ)

/-- The compiler places the complete block before its two terminal instructions. -/
theorem template_contains (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w) :
    Contains ((template ops result).instantiate w pub) ⟨ops.length + 1, by omega⟩
      ⟨0, by omega⟩ ops ⟨ops.length, by omega⟩ := by
  apply contains_indexed _ _ ops (fun i => ⟨i.val, by have := i.isLt; omega⟩)
  intro i
  simp [template, Template.instantiate, i.isLt]

/-- Start at the entry of the actual opcode table. Registers may be supplied
by a preceding part of the same call. A standalone call supplies all zeros. -/
theorem execute_template (ops : List (Op r k)) (result : Fin r) (pub : Fin k → Word w)
    (state : Word w) (regs : Regs w r) (priv : Word w → Word w) (mem : Memory w) :
    let M := (template ops result).instantiate w pub
    BurstRAM.execute M.program (1 + ops.length) ⟨M.entry, state, regs, priv⟩ mem [] =
      run ops pub state (fun rs _ => some ⟨[], some (rs result)⟩) regs mem := by
  let M := (template ops result).instantiate w pub
  have hb : M.code ⟨ops.length + 1, by omega⟩ = .reject := by
    simp [M, template, Template.instantiate, Instr.resize, show ¬ops.length+1 < ops.length by omega]
  have he := (template_contains ops result pub).execute hb state regs priv mem [] 1
  have hret : M.code ⟨ops.length, by omega⟩ = .returnState result := by
    simp [M, template, Template.instantiate, Instr.resize]
  change _ = run ops M.publicData state _ regs mem
  apply he.trans
  congr 1
  funext rs m
  change BurstRAM.execute M.program 1 ⟨_, state, rs, priv⟩ m [] = _
  simp [BurstRAM.execute, program_step, hret, Instr.run]

end PrimedStackRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMValidatorBoundaryWord
section


/-!
# Word tests for the boundary records of a RAM transcript

A read uses the preceding slot's value exactly when that slot is occupied and has
its address. At a successor edge the sender also compares the entire transmitted
slot with its final slot. Both word programs respect the parser on all input tuples.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open BurstRAM RAMMemory RAMSort RAMSort.WordCompare RAMSerialization

/-- A transcript slot after decoding, either empty or holding a word-valued RAM record. -/
abbrev Slot (w : ℕ) := Option (Record (Word w))
/-- Five machine words making up a physical slot before occupancy and record fields are
decoded. -/
abbrev RawSlot (w : ℕ) := Fin 5 → Word w

private abbrev Fields := Fin 5 → ℕ

def occupied (side : Bool) : Expr :=
  .select (.eq (.field side 0) (.const 0)) (.const 0) (.le (.field side 0) (.const 3))

def sameField (i : Fin 5) : Expr := .eq (.field false i) (.field true i)

def readProgram : Expr :=
  .select (.eq (.field true 0) (.const 2))
    (.eq (.field true 2) (.select (occupied false)
      (.select (sameField 1) (.field false 2) (.const 0)) (.const 0)))
    (.const 1)

def requireSame (i : Fin 5) (rest : Expr) : Expr :=
  .select (sameField i) rest (.const 0)

def equalProgram : Expr :=
  .select (occupied false)
    (requireSame 0 (requireSame 1 (requireSame 2 (requireSame 3 (sameField 4)))))
    (.select (occupied true) (.const 0) (.const 1))

variable {w : ℕ}

def typedRun (e : Expr) (a b : Slot w) : Bool × ℕ :=
  (decide (e.eval (inputs (slotWords ⟨a⟩) (slotWords ⟨b⟩)) ≠ 0), e.steps)

/-- Check the value of an occupied read against the preceding physical slot. -/
def readOK (prev curr : Slot w) : Bool × ℕ := typedRun readProgram prev curr

/-- Compare two physical slots, including the timestamp and ordinal of a probe. -/
def equalSlot (a b : Slot w) : Bool × ℕ := typedRun equalProgram a b

theorem readOK_cost (prev curr : Slot w) : (readOK prev curr).2 ≤ 35 := by
  change readProgram.steps ≤ 35
  decide

theorem equalSlot_cost (a b : Slot w) : (equalSlot a b).2 ≤ 55 := by
  change equalProgram.steps ≤ 55
  decide

private def Used (x : Fields) := 0 < x 0 ∧ x 0 ≤ 3

private instance (x : Fields) : Decidable (Used x) :=
  inferInstanceAs (Decidable (0 < x 0 ∧ x 0 ≤ 3))

private theorem occupied_eval (x : Input) (side : Bool) :
    (occupied side).eval x = if Used (x side) then 1 else 0 := by
  by_cases hz : x side 0 = 0
  · simp [occupied, Expr.eval, Used, hz]
  · simp [occupied, Expr.eval, Used, hz, Nat.pos_of_ne_zero hz]

private theorem read_eval (a b : Fields) :
    readProgram.eval (inputs a b) ≠ 0 ↔
      (b 0 = 2 → b 2 = if Used a ∧ a 1 = b 1 then a 2 else 0) := by
  by_cases hr : b 0 = 2 <;> by_cases ha : Used a <;> by_cases he : a 1 = b 1 <;>
    simp [readProgram, sameField, Expr.eval, occupied_eval, inputs, hr, ha, he]

private theorem requireSame_eval (i : Fin 5) (tail : Expr) (a b : Fields) :
    (requireSame i tail).eval (inputs a b) ≠ 0 ↔ a i = b i ∧ tail.eval (inputs a b) ≠ 0 := by
  by_cases h : a i = b i <;> simp [requireSame, sameField, Expr.eval, inputs, h]

private theorem equal_eval (a b : Fields) :
    equalProgram.eval (inputs a b) ≠ 0 ↔
      if Used a then a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 ∧ a 3 = b 3 ∧ a 4 = b 4 else ¬Used b := by
  have hleft : (occupied false).eval (inputs a b) = if Used a then 1 else 0 :=
    occupied_eval ..
  have hright : (occupied true).eval (inputs a b) = if Used b then 1 else 0 :=
    occupied_eval ..
  by_cases ha : Used a
  · simp only [equalProgram, Expr.eval, hleft, ite_eq_left ha, one_ne_zero, ite_false,
      requireSame_eval]
    by_cases h : a 4 = b 4 <;> simp [sameField, Expr.eval, inputs, h]
  · by_cases hb : Used b <;> simp [equalProgram, Expr.eval, hleft, hright, ha, hb]

private theorem words_none : slotWords (⟨none⟩ : OrderedSlot (Word w)) = fun _ ↦ 0 := rfl

private theorem words_some (r : Record (Word w)) :
    slotWords ⟨some r⟩ = ![r.kind.code + 1, r.address, r.value.val, r.startCost, r.ordinal] := by
  rcases r with ⟨k, _, _, _, _⟩
  cases k <;> rfl

theorem readOK_spec (prev curr : Slot w) : (readOK prev curr).1 = true ↔
    ∀ r ∈ curr, r.kind = .read → r.value = previousValue prev r.address := by
  simp only [readOK, typedRun, decide_eq_true_eq, read_eval]
  rcases curr with _ | ⟨k, a, v, c, j⟩
  · simp [words_none]
  · cases k <;> rcases prev with _ | ⟨k', a', v', c', j'⟩
    all_goals try cases k'
    all_goals simp [words_none, words_some, Used, Kind.code, previousValue]
    all_goals split_ifs <;> first | exact Fin.ext_iff.symm | simp

theorem equalSlot_spec (a b : Slot w) : (equalSlot a b).1 = true ↔ a = b := by
  simp only [equalSlot, typedRun, decide_eq_true_eq, equal_eval]
  rcases a with _ | ⟨k, _, _, _, _⟩ <;> rcases b with _ | ⟨k', _, _, _, _⟩
  all_goals try cases k
  all_goals try cases k'
  all_goals simp [words_none, words_some, Used, Kind.code]
  all_goals intros; exact Fin.ext_iff.symm

def rawRun (hw : 2 ≤ w) (e : Expr) (a b : RawSlot w) : Bool × ℕ :=
  let output := e.runWord hw (fun side ↦ if side then b else a)
  (decide (output.1.val ≠ 0), output.2)

/-- Execute the predecessor test on two arbitrary five-word tuples. -/
def readRaw (hw : 2 ≤ w) (prev curr : RawSlot w) : Bool × ℕ := rawRun hw readProgram prev curr

/-- Execute whole-slot equality on two arbitrary five-word tuples. -/
def equalRaw (hw : 2 ≤ w) (a b : RawSlot w) : Bool × ℕ := rawRun hw equalProgram a b

private def values (a : RawSlot w) : Fields := fun i ↦ (a i).val

private theorem rawRun_eq (hw : 2 ≤ w) (e : Expr) (a b : RawSlot w) :
    rawRun hw e a b = (decide (e.eval (inputs (values a) (values b)) ≠ 0), e.steps) := by
  have spec := e.runWord_spec hw (fun side ↦ if side then b else a)
  have h : (fun side i ↦ ((if side then b else a) i).val) = inputs (values a) (values b) := by
    funext side i
    cases side <;> rfl
  simp only [rawRun, spec.1, spec.2, h]

private def normalize (x : Fields) : Fields := if Used x then x else fun _ ↦ 0

private theorem words_parsed (hw : 2 ≤ w) (a : RawSlot w) :
    slotWords ⟨(parsedSlot hw a).record⟩ = normalize (values a) := by
  by_cases h : Used (values a)
  · rw [normalize, ite_eq_left h]
    change 0 < (a 0).val ∧ (a 0).val ≤ 3 at h
    have ht : (a 0).val = 1 ∨ (a 0).val = 2 ∨ (a 0).val = 3 := by omega
    rcases ht with ht | ht | ht <;> funext i <;> fin_cases i <;>
      simp [parsedSlot, recordFormat, WordRecord.record, words_some, Kind.code, ht, values]
  · rw [normalize, ite_eq_right h]
    change ¬(0 < (a 0).val ∧ (a 0).val ≤ 3) at h
    have h₁ : (a 0).val ≠ 1 := by omega
    have h₂ : (a 0).val ≠ 2 := by omega
    have h₃ : (a 0).val ≠ 3 := by omega
    simp [parsedSlot, recordFormat, words_none]

private theorem zero_unused : ¬Used (fun _ ↦ 0) := by simp [Used]

private theorem read_normalize (a b : Fields) :
    readProgram.eval (inputs a b) ≠ 0 ↔ readProgram.eval (inputs (normalize a) (normalize b)) ≠ 0 := by
  rw [read_eval, read_eval]
  by_cases hb : Used b
  · by_cases ha : Used a <;> simp [normalize, ha, hb, zero_unused]
  · have hread : b 0 ≠ 2 := fun ht ↦ hb (by simp [Used, ht])
    simp [normalize, hb, hread]

private theorem equal_normalize (a b : Fields) :
    equalProgram.eval (inputs a b) ≠ 0 ↔ equalProgram.eval (inputs (normalize a) (normalize b)) ≠ 0 := by
  rw [equal_eval, equal_eval]
  by_cases ha : Used a <;> by_cases hb : Used b
  · simp [normalize, ha, hb]
  · have hne : a 0 ≠ b 0 := fun h ↦ hb (by simpa [Used, ← h] using ha)
    have hnz : a 0 ≠ 0 := Nat.ne_of_gt ha.1
    simp [normalize, ha, hb, hnz, hne]
  · simp [normalize, ha, hb, zero_unused]
  · simp [normalize, ha, hb, zero_unused]

theorem readRaw_eq (hw : 2 ≤ w) (prev curr : RawSlot w) :
    readRaw hw prev curr = readOK (parsedSlot hw prev).record (parsedSlot hw curr).record := by
  simp only [readRaw, rawRun_eq, readOK, typedRun, words_parsed]
  exact Prod.ext (decide_eq_decide.mpr (read_normalize _ _)) rfl

theorem equalRaw_eq (hw : 2 ≤ w) (a b : RawSlot w) :
    equalRaw hw a b = equalSlot (parsedSlot hw a).record (parsedSlot hw b).record := by
  simp only [equalRaw, rawRun_eq, equalSlot, typedRun, words_parsed]
  exact Prod.ext (decide_eq_decide.mpr (equal_normalize _ _)) rfl

end RAMBoundary

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0105x1
section


-- SOURCE OAI.Computability.VPVNP.RAMValidatorBoundary
section
/-!
# A single pass over the local sorted RAM block

The predecessor register starts at the received last record. At each physical
slot the validator checks a possible read, latches the status, and replaces
the predecessor even if the current slot is padding. At the end it compares
this register with the outgoing field on sites that have a successor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory BurstRAM

variable {B S w : ℕ} {α β V : Type*}

def finish (equal : α → α → Bool × ℕ) (expected : Option α) (previous : α)
    (ok : Bool) (work : ℕ) : Bool × ℕ :=
  match expected with
  | none => (ok, work + 3)
  | some sent =>
    let checked := equal sent previous
    (ok && checked.1, work + checked.2 + 4)

/-- The address argument counts the slots *after* the next slot, decreasing
from `B - 1` to zero. The physical offset is its reversal in `Fin B`. This
passes a constant-size index into a fixed buffer on each iteration. -/
def loop (read equal : α → α → Bool × ℕ) (expected : Option α) (get : Fin B → α) :
    (k : ℕ) → k ≤ B → α → Bool → ℕ → Bool × ℕ
  | 0, _, previous, ok, work => finish equal expected previous ok work
  | k + 1, hk, previous, ok, work =>
    let current := get ⟨k, hk⟩
    let checked := read previous current
    -- Offset subtraction, record loads and register copies, status and loop control.
    loop read equal expected get k (by omega) current (ok && checked.1) (work + checked.2 + 16)

private def remaining (get : Fin B → α) (k : ℕ) (hk : k ≤ B) : List α :=
  List.ofFn fun i : Fin k ↦ get (i.rev.castLE hk)

private theorem remaining_succ (get : Fin B → α) (k : ℕ) (hk : k+1 ≤ B) :
    remaining get (k+1) hk = get ⟨k, hk⟩ :: remaining get k (by omega) := by
  rw [remaining, List.ofFn_succ, Fin.rev_zero]
  simp only [remaining, Fin.rev_succ]
  rfl

private theorem remaining_full (block : Fin B → α) :
    remaining (fun i ↦ block i.rev) B le_rfl = List.ofFn block := by
  simp [remaining]

private theorem loop_spec [Zero V]
    (read equal : Option (Record V) → Option (Record V) → Bool × ℕ)
    (hr : ∀ p c, (read p c).1 = true ↔ ∀ r ∈ c, r.kind = .read → r.value = previousValue p r.address)
    (he : ∀ a b, (equal a b).1 = true ↔ a = b)
    (expected : Option (Option (Record V))) (get : Fin B → Option (Record V))
    (k : ℕ) (hk : k ≤ B) (previous : Option (Record V)) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).1 = true ↔
      ok = true ∧ PaddedCheck previous (remaining get k hk) ∧
        ∀ x ∈ expected, x = (remaining get k hk).getLast?.getD previous := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected <;> simp [loop, finish, remaining, PaddedCheck, he]
  | succ k ih =>
    rw [loop, ih, remaining_succ, List.getLast?_cons, Option.getD_some, Bool.and_eq_true, hr]
    cases hc : get ⟨k, hk⟩ <;> simp [PaddedCheck, and_assoc]

private theorem loop_cost (read equal : α → α → Bool × ℕ)
    (hr : ∀ p c, (read p c).2 ≤ 48) (he : ∀ a b, (equal a b).2 ≤ 60)
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    (loop read equal expected get k hk previous ok work).2 ≤ work + 64 * k + 64 := by
  induction k generalizing previous ok work with
  | zero =>
    cases expected with
    | none => simp [loop, finish]
    | some s =>
      simp only [loop, finish, Nat.mul_zero, Nat.add_zero]
      have := he s previous
      omega
  | succ k ih =>
    rw [loop]
    have := hr previous (get ⟨k, hk⟩)
    exact (ih (by omega) _ _ _).trans (by omega)

private theorem loop_map (f : α → β) (read equal : α → α → Bool × ℕ)
    (read' equal' : β → β → Bool × ℕ) (hr : ∀ p c, read p c = read' (f p) (f c))
    (he : ∀ a b, equal a b = equal' (f a) (f b))
    (expected : Option α) (get : Fin B → α) (k : ℕ) (hk : k ≤ B)
    (previous : α) (ok : Bool) (work : ℕ) :
    loop read equal expected get k hk previous ok work =
      loop read' equal' (expected.map f) (fun i ↦ f (get i)) k hk (f previous) ok work := by
  induction k generalizing previous ok work with
  | zero => cases expected <;> simp [loop, finish, he]
  | succ k ih => simp only [loop, hr, ih]

/-- The loop counter is decremented by one in the machine word type. -/
def decrement (hw : 2 ≤ w) (counter : Word w) : Word w :=
  let one : Word w := ⟨1, by have := Nat.pow_le_pow_right (by decide : 0 < 2) hw; omega⟩
  counter - one

theorem decrement_val (hw : 2 ≤ w) (counter : Word w) (hn : counter.val ≠ 0) :
    (decrement hw counter).val = counter.val - 1 :=
  Fin.sub_val_of_le (by change 1 ≤ counter.val; omega)

/-- Machine-word offset of the next record in the allocated local array. -/
def wordOffset (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    Fin width.val :=
  ⟨(width - counter).val, by rw [Fin.sub_val_of_le hc]; change counter.val ≤ width.val at hc; omega⟩

private theorem wordOffset_val (width counter : Word w) (hc : counter ≤ width) (hn : counter.val ≠ 0) :
    (wordOffset width counter hc hn).val = width.val - counter.val := Fin.sub_val_of_le hc

/-- An executable loop over a materialized array. The counter, the decrement,
and the subtraction that produces the next array offset use the machine word
type. Loop termination follows from the counter value. -/
def wordLoop (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (counter : Word w) (hc : counter ≤ width) (previous : α) (ok : Bool) (work : ℕ) : Bool × ℕ :=
  if hz : counter.val = 0 then finish equal expected previous ok work else
    let offset := wordOffset width counter hc hz
    let current := buffer[offset.val]'(hwidth ▸ offset.isLt)
    let checked := read previous current
    wordLoop hw read equal expected buffer width hwidth (decrement hw counter)
      (by change (decrement hw counter).val ≤ width.val; rw [decrement_val _ _ hz]
          exact (Nat.sub_le ..).trans hc) current (ok && checked.1) (work + checked.2 + 16)
termination_by counter.val
decreasing_by rw [decrement_val _ _ hz]; omega

private theorem wordLoop_eq (hw : 2 ≤ w) (read equal : α → α → Bool × ℕ) (expected : Option α)
    (buffer : Array α) (width : Word w) (hwidth : width.val = buffer.size)
    (k : ℕ) (hk : k ≤ buffer.size) (counter : Word w) (hc : counter ≤ width) (hcount : counter.val = k)
    (previous : α) (ok : Bool) (work : ℕ) :
    wordLoop hw read equal expected buffer width hwidth counter hc previous ok work =
      loop read equal expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) k hk previous ok work := by
  induction k generalizing counter previous ok work with
  | zero => rw [wordLoop, dite_eq_left hcount, loop]
  | succ k ih =>
    have hn : counter.val ≠ 0 := by omega
    rw [wordLoop, dite_eq_right hn, loop]
    have hn' : (decrement hw counter).val = k := by rw [decrement_val _ _ hn]; omega
    have hoff : (wordOffset width counter hc hn).val = (⟨k, hk⟩ : Fin buffer.size).rev.val := by
      rw [wordOffset_val, Fin.val_rev, hwidth, hcount]
    simp only [hoff]
    exact ih _ _ _ hn' _ _ _

/-- Scan the site's sorted slots in increasing order. The second argument is
absent at the final site. A present field can itself contain padding. -/
def scan (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) : Bool × ℕ :=
  loop readOK equalSlot expected (fun i ↦ block i.rev) B le_rfl previous true 0

/-- The status for independently supplied incoming and outgoing fields. -/
theorem scan_ok_iff (hB : 0 < B) (previous : Slot w) (expected : Option (Slot w))
    (block : Fin B → Slot w) :
    (scan previous expected block).1 = true ↔
      PaddedCheck previous (List.ofFn block) ∧ ∀ x ∈ expected, x = lastSlot hB block := by
  have hlast : (List.ofFn block).getLast? = some (lastSlot hB block) := by
    rw [List.getLast?_eq_some_getLast (mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)), List.getLast_ofFn]
    rfl
  simpa only [scan, remaining_full, hlast, Option.getD_some, true_and] using
    loop_spec readOK equalSlot readOK_spec equalSlot_spec expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The counted local scan implements the boundary predicate of Lemma 10.1
on all message and record assignments. -/
theorem scan_spec (hB : 0 < B) (sent : Sends S (Word w)) (v : Fin S) (block : Fin B → Slot w) :
    (scan (receive sent v) (if v.val + 1 < S then some (outgoing sent v) else none) block).1 = true ↔
      checkAt hB sent v block := by
  rw [scan_ok_iff hB]
  by_cases hv : v.val + 1 < S <;> simp [checkAt, hv]

/-- Every slot is visited once, including slots after a failing read check. -/
theorem scan_cost (previous : Slot w) (expected : Option (Slot w)) (block : Fin B → Slot w) :
    (scan previous expected block).2 ≤ 64 * B + 64 := by
  simpa only [scan, Nat.zero_add] using
    loop_cost readOK equalSlot (fun p c ↦ (readOK_cost p c).trans (by decide))
      (fun a b ↦ (equalSlot_cost a b).trans (by decide)) expected (fun i ↦ block i.rev) B
      le_rfl previous true 0

/-- The five fields of a physical slot occupy a fixed-size array. -/
abbrev WordTuple (w : ℕ) := Vector (Word w) 5

/-- Execute the same pass directly on a finite array of five-word tuples.
The bound on the buffer length is the representability of the initial word
counter. Every subsequent counter and offset fits by construction. -/
def scanWords (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) : Bool × ℕ :=
  let width : Word w := ⟨buffer.size, hfit⟩
  wordLoop hw (fun p c ↦ readRaw hw p.get c.get) (fun a b ↦ equalRaw hw a.get b.get)
    expected buffer width rfl width le_rfl previous true 0

/-- Both decision and work agree with the parsed-slot scan. Unknown tags and
noncanonical payloads are included, with the parser's interpretation of each
tuple. Canonicality is enforced when loading shared messages. -/
theorem scanWords_eq (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    let parse := fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record
    scanWords hw previous expected buffer hfit =
      scan (parse previous) (expected.map parse) (fun i : Fin buffer.size ↦ parse buffer[i.val]) := by
  let width : Word w := ⟨buffer.size, hfit⟩
  let read := fun p c : WordTuple w ↦ readRaw hw p.get c.get
  let equal := fun a b : WordTuple w ↦ equalRaw hw a.get b.get
  exact (wordLoop_eq hw read equal expected buffer width rfl buffer.size
    le_rfl width le_rfl rfl previous true 0).trans
    (loop_map (fun r : WordTuple w ↦ (RAMSort.parsedSlot hw r.get).record) read equal readOK
      equalSlot (fun p c ↦ readRaw_eq hw p.get c.get) (fun a b ↦ equalRaw_eq hw a.get b.get)
      expected (fun i : Fin buffer.size ↦ buffer[i.rev.val]) buffer.size le_rfl previous true 0)

theorem scanWords_cost (hw : 2 ≤ w) (previous : WordTuple w) (expected : Option (WordTuple w))
    (buffer : Array (WordTuple w)) (hfit : buffer.size < 2 ^ w) :
    (scanWords hw previous expected buffer hfit).2 ≤ 64 * buffer.size + 64 := by
  rw [scanWords_eq]
  exact scan_cost ..

end RAMBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCost
section
/-!
# Word work of the local bitonic validator

A site materializes its next block in a second array, scanning every local
offset once per layer. At a cross-site stride it reads both five-word fields
from the site's incident bit array. It validates both encodings, checks the
send against the current record, and uses the receive in the comparator.
Malformed fields set a failure flag. All loop lengths are public, including
on paths that have already set this flag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

open BurstRAM RAMSerialization RAMMemory

variable {h d w : ℕ}

abbrev Slot (w : ℕ) := OrderedSlot (Word w)

def orderedRecord (r : Option (WordRecord w)) : Slot w := ⟨r.map WordRecord.record⟩

/-- Parse one record at its exact linear address in the incident bit array.
In addition to the word scan, each of its `5*w` reads adds the record's base
to the within-record bit index. -/
def readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : Option (OrderedSlot (Word w)) × ℕ :=
  let start := fieldStart h w s.phase s.stride dir.val i.val
  let decoded := decodeSlot hw (fun bit ↦ incident (start.eval + bit.val))
  (decoded.1.map orderedRecord, start.work + 5*w + decoded.2)

theorem readSlot_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (dir : Fin 2)
    (i : Fin (2 ^ h)) : (readSlot hw incident s dir i).2 ≤ 21 + 5*w + 64*(w+1) := by
  unfold readSlot
  simp only [fieldStart_work]
  exact Nat.add_le_add_left (decodeSlot_cost ..) _

def emptySlot : Slot w := ⟨none⟩

def exchange (keepMin : Bool) (x y : Slot w) : Slot w × ℕ :=
  let cmp := compareSlots x y
  -- One Boolean equality, a branch and five word copies.
  (if cmp.1 == keepMin then x else y, cmp.2 + 7)

private theorem exchange_value (keepMin : Bool) (x y : Slot w) :
    (exchange keepMin x y).1 = if keepMin then min x y else max x y := by
  by_cases hle : x ≤ y
  · cases keepMin <;> simp [exchange, compareSlots_result, hle]
  · have hy := le_of_not_ge hle
    cases keepMin <;> simp [exchange, compareSlots_result, hle, min_eq_right hy, max_eq_left hy]

/-- Result of processing one wire offset in a local sorting layer, with its selected record,
validation flag, and work charge. -/
structure SiteRow (w : ℕ) where
  /-- Padded record selected by the comparator for this wire in the next layer. -/
  slot : OrderedSlot (Word w)
  /-- Per-offset validation flag. At a cross-site layer it checks both encodings and agreement
  of the outgoing record with the current wire. -/
  ok : Bool
  /-- Word operations charged to addressing, reading, checking, and comparing the records at
  this offset. -/
  steps : ℕ

/-- One bounded per-offset operation. Local strides have no incident fields.
The additional constant steps cover tag-presence checks, Boolean operations,
five output writes and offset-loop control. -/
def scanRow (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) : SiteRow w :=
  let g := wireIndex h v.val i.val
  let p := wirePartner h v.val i.val s.stride
  let dir := directionBit h v.val i.val s.phase
  let keepMin := decide (g.eval < p.eval) == decide (dir.eval = 0)
  let addressWork := g.work + p.work + dir.work + 2
  if hc : h ≤ s.stride then
    let out := readSlot hw incident s 0 i
    let inc := readSlot hw incident s 1 i
    let sent := out.1.getD emptySlot
    let ab := compareSlots sent (current i)
    let ba := compareSlots (current i) sent
    let next := exchange keepMin (current i) (inc.1.getD emptySlot)
    ⟨next.1, out.1.isSome && inc.1.isSome && ab.1 && ba.1,
      addressWork + out.2 + inc.2 + ab.2 + ba.2 + next.2 + 20⟩
  else
    let other := current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
    let next := exchange keepMin (current i) other
    -- Shift/xor for the local partner, plus writes and loop control.
    ⟨next.1, true, addressWork + next.2 + 12⟩

/-- What the local send and receive field parsers return for this layer.
The receive field comes from the unique designated partner. -/
def Loads (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (send : Sends h d s (Slot w))
    (v : Fin (2^d)) : Prop :=
  ∀ hc : h ≤ s.stride, ∀ i,
    (readSlot hw incident s 0 i).1 = some (send hc v i) ∧
    (readSlot hw incident s 1 i).1 = some (send hc (sourceSite s hc v) i)

private theorem exchange_orientation (first up : Bool) (x y : Slot w) :
    (exchange (first == up) x y).1 = if first then lower up x y else upper up y x := by
  rw [exchange_value]
  cases first <;> cases up <;> simp [lower, upper, min_comm, max_comm]

private theorem scanRow_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (send : Sends h d s (Slot w)) (v : Fin (2^d)) (current : Wires h (Slot w))
    (i : Fin (2^h)) (hs : Loads hw incident s send v) :
    (scanRow hw incident s v current i).slot = localLayer s send v current i ∧
      ((scanRow hw incident s v current i).ok = true ↔ ∀ hc, send hc v i = current i) := by
  by_cases hc : h ≤ s.stride
  · obtain ⟨h₀, h₁⟩ := hs hc i
    simp only [scanRow, localLayer, hc, dite_true, h₀, h₁, Option.getD_some, Option.isSome_some,
      wireIndex_eval, wirePartner_eval, directionBit_eval, exchange_orientation, compareSlots_result,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    simp only [true_and]
    exact ⟨fun h _ ↦ le_antisymm h.1 h.2, fun he ↦ ⟨(he trivial).le, (he trivial).ge⟩⟩
  · simp [scanRow, localLayer, hc, exchange_orientation]

/-- Output array, status flag and work accumulated during a materialized
scan of one site block or of several consecutive layers. -/
structure Scan (h w : ℕ) where
  /-- The site’s array of padded records after the scanned sorting layers. -/
  block : Wires h (Slot w)
  /-- Conjunction of the per-offset validation flags over the layers processed by the scan. -/
  ok : Bool
  /-- Accumulated word work of the site’s scan, including the row charges and public loop
  overhead. -/
  steps : ℕ

/-- Tabulate all offsets into the next buffer, retaining the conjunction of
their flags. Each row is computed once. The two buffers can swap roles. -/
def scanLayer (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (v : Fin (2^d)) (current : Wires h (Slot w)) : Scan h w :=
  let rows := Vector.ofFn (scanRow hw incident s v current)
  ⟨fun i ↦ rows[i.val].slot, (List.ofFn (fun i : Fin (2^h) ↦ rows[i.val].ok)).all id,
    (∑ i : Fin (2^h), rows[i.val].steps) + 4⟩

/-- Public phase and stride loops. Rejection is latched, so the upper bound
also covers arbitrary messages after the first failing check. -/
def scanStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    List (Stage (h+d)) → Wires h (Slot w) → Scan h w
  | [], current => ⟨current, true, 1⟩
  | s :: ss, current =>
    let step := scanLayer hw incident s v current
    let rest := scanStages hw incident v ss step.block
    ⟨rest.block, step.ok && rest.ok, step.steps + rest.steps + 5⟩

/-- Successful raw parsing of all chronological send/receive fields into
the corresponding records of a replay assignment. -/
def LoadsStages (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d)) :
    (ss : List (Stage (h+d))) → Fields h d (Slot w) ss → Prop
  | [], _ => True
  | s :: ss, fields => Loads hw incident s fields.1 v ∧ LoadsStages hw incident v ss fields.2

/-- Whenever the physical fields parse, this costed scan runs exactly the
local validator: it gives the same resulting records and the same decision. -/
theorem scanStages_spec (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (fields : Fields h d (Slot w) ss) (current : Wires h (Slot w))
    (hs : LoadsStages hw incident v ss fields) :
    (scanStages hw incident v ss current).block = replay v ss fields current ∧
      ((scanStages hw incident v ss current).ok = true ↔ checks v ss fields current) := by
  induction ss generalizing current with
  | nil => simp [scanStages, replay, checks]
  | cons s ss ih =>
    have hr := fun i ↦ scanRow_spec hw incident s fields.1 v current i hs.1
    have hblock : (scanLayer hw incident s v current).block = localLayer s fields.1 v current :=
      funext fun i ↦ by simpa [scanLayer] using (hr i).1
    have hok : (scanLayer hw incident s v current).ok = true ↔ ∀ hc, fields.1 hc v = current := by
      simp only [scanLayer, Vector.getElem_ofFn, List.all_eq_true, List.mem_ofFn, id_eq]
      constructor
      · intro hh hc
        funext i
        exact ((hr i).2.mp (hh _ ⟨i, rfl⟩)) hc
      · rintro hh _ ⟨i, rfl⟩
        exact (hr i).2.mpr fun hc ↦ congrFun (hh hc) i
    have ht := ih fields.2 (localLayer s fields.1 v current) hs.2
    simp only [scanStages, replay, checks, hblock, Bool.and_eq_true, hok, ht.1, ht.2, true_and]

private theorem canonical_of_readSlot (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d))
    (dir : Fin 2) (i : Fin (2 ^ h)) (hp : (readSlot hw incident s dir i).1.isSome = true) :
    ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  let bits := fun bit : Fin (5*w) ↦
    incident ((fieldStart h w s.phase s.stride dir.val i.val).eval + bit.val)
  change ((decodeSlot hw bits).1.map orderedRecord).isSome = true at hp
  rw [decodeSlot_eq] at hp
  cases hp' : (recordFormat hw).decode bits with
  | none => simp [hp'] at hp
  | some r => exact ⟨r, ((recordFormat hw).decode_iff bits r).mp hp'⟩

/-- Passing the costed scan forces every raw send and receive field used by
this site to be a canonical encoding. A malformed tag or noncanonical
padding at any layer prevents acceptance. -/
theorem scanStages_canonical (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w))
    (hp : (scanStages hw incident v ss current).ok = true) :
    ∀ s ∈ ss, h ≤ s.stride → ∀ dir : Fin 2, ∀ i : Fin (2^h), ∃ r : Option (WordRecord w),
      (fun bit : Fin (5*w) ↦ incident ((fieldStart h w s.phase s.stride dir.val i.val).eval +
        bit.val)) = (recordFormat hw).encode r := by
  induction ss generalizing current with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨hfirst, htail⟩ := Bool.and_eq_true_iff.mp hp
    intro t ht hc dir i
    rcases List.mem_cons.mp ht with rfl | hmem
    · have hr : (scanRow hw incident t v current i).ok = true := by
        simp only [scanLayer, Vector.getElem_ofFn] at hfirst
        exact List.all_eq_true.mp hfirst _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [scanRow, hc, dite_true, Bool.and_eq_true] at hr
      apply canonical_of_readSlot
      have hdir : dir = 0 ∨ dir = 1 := by
        have hv : dir.val = 0 ∨ dir.val = 1 := by have := dir.isLt; omega
        rcases hv with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hdir with rfl | rfl
      · exact hr.1.1.1
      · exact hr.1.1.2
    · exact ih _ htail t hmem hc dir i

/-- Work bound for one offset, including two arbitrary five-word fields on
a cross-site layer. -/
theorem scanRow_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (s : Stage (h+d)) (v : Fin (2^d))
    (current : Wires h (Slot w)) (i : Fin (2^h)) :
    (scanRow hw incident s v current i).steps ≤ 1000 * (w+1) := by
  by_cases hc : h ≤ s.stride
  · have ho := readSlot_cost hw incident s 0 i
    have hi := readSlot_cost hw incident s 1 i
    simp only [scanRow, hc, dite_true, wireAddress_work, exchange, compareSlots_steps]
    omega
  · simp only [scanRow, hc, dite_false, wireAddress_work, exchange, compareSlots_steps]
    omega

theorem scanStages_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (ss : List (Stage (h+d))) (current : Wires h (Slot w)) :
    (scanStages hw incident v ss current).steps ≤ 1 + ss.length * (2^h * (1000*(w+1)) + 9) := by
  induction ss generalizing current with
  | nil => simp [scanStages]
  | cons s ss ih =>
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ scanRow_cost hw incident s v current i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hsum
    have ht := ih (scanLayer hw incident s v current).block
    simp only [scanStages, scanLayer, Vector.getElem_ofFn, List.length_cons, Nat.add_mul,
      Nat.one_mul, Fin.eta] at ht ⊢
    omega

/-- Exact public loop bound. The slot bound applies even when a field
encodes a bad tag or nonzero padding. -/
theorem sortScan_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1000*(w+1)) + 9) := by
  simpa using scanStages_cost hw incident v (phases (h+d) (h+d) le_rfl) current

/-- Emit the `k` stride entries of a phase directly onto a supplied suffix.
Each iteration tests and decrements the counter, writes the two stage words,
and links the new entry. -/
def emitStrides (b a : ℕ) (ha : a ≤ b) :
    (k : ℕ) → k ≤ a → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | k+1, hk, tail =>
    let rest := emitStrides b a ha k (Nat.le_of_succ_le hk) tail
    (⟨a,k,hk,ha⟩ :: rest.1, rest.2 + 5)

private theorem emitStrides_spec (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (tail : List (Stage b)) :
    emitStrides b a ha k hk tail = (strides b a ha k hk ++ tail, 1 + 5*k) := by
  induction k with
  | zero => simp [emitStrides, strides]
  | succ k ih => simp [emitStrides, strides, ih, Nat.mul_add, Nat.add_assoc]

/-- Generate the public chronological layer schedule in a single pass,
using a suffix accumulator. The construction copies each stage only once. -/
def emitPhases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b) → List (Stage b) × ℕ
  | 0, _, tail => (tail, 1)
  | a+1, ha, tail =>
    let suffix := emitStrides b (a+1) ha (a+1) le_rfl tail
    let result := emitPhases b a (Nat.le_of_succ_le ha) suffix.1
    (result.1, suffix.2 + result.2 + 4)

/-- Exact word charge for emitting the public phase and stride schedule. -/
theorem emitPhases_spec (b a : ℕ) (ha : a ≤ b) (tail : List (Stage b)) :
    emitPhases b a ha tail = (phases b a ha ++ tail, 1 + 5*a + 5*(a+1).choose 2) := by
  induction a generalizing tail with
  | zero => simp [emitPhases, phases]
  | succ a ih =>
    simp only [emitPhases, emitStrides_spec, ih, phases, List.append_assoc,
      Nat.choose_succ_succ (a+1) 1, Nat.choose_one_right, Nat.reduceSucc, Prod.mk.injEq, true_and]
    omega

/-- Complete costed sorting subroutine, including the linear-time generation
of all comparator layers. -/
def scanSort (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) : Scan h w :=
  if h+d = 0 then ⟨current, true, 1⟩
  else
    let stages := emitPhases (h+d) (h+d) le_rfl []
    let run := scanStages hw incident v stages.1 current
    ⟨run.block, run.ok, stages.2 + run.steps + 1⟩

@[simp] theorem scanSort_block (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).block =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).block := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

@[simp] theorem scanSort_ok (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).ok =
      (scanStages hw incident v (phases (h+d) (h+d) le_rfl) current).ok := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    rfl
  · simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]

private theorem layers_ge_phase (b : ℕ) : b ≤ (b+1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.choose_succ_succ (b+1) 1, Nat.choose_one_right]
    exact Nat.le_add_right ..

/-- All parsing, address computations, comparator applications and public
schedule generation in the sorting subroutine have a uniform word bound. -/
theorem scanSort_cost (hw : 2 ≤ w) (incident : ℕ → Bool) (v : Fin (2^d))
    (current : Wires h (Slot w)) :
    (scanSort hw incident v current).steps ≤
      1 + (h+d+1).choose 2 * (2^h * (1024*(w+1)) + 9) := by
  by_cases hb : h+d = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ d = 0 := by omega
    simp [scanSort]
  · let L := (h+d+1).choose 2
    have hL : h+d ≤ L := layers_ge_phase (h+d)
    have hwork := sortScan_cost hw incident v current
    have hscale : 1 ≤ 2^h * (w+1) := Nat.mul_pos (Nat.two_pow_pos h) (Nat.succ_pos _)
    have hslack : 2^h * (1000*(w+1)) + 9 + 12 ≤ 2^h * (1024*(w+1)) + 9 := by
      rw [Nat.mul_left_comm (2^h) 1000, Nat.mul_left_comm (2^h) 1024]
      omega
    have hmain := Nat.mul_le_mul_left L hslack
    rw [Nat.mul_add L _ 12] at hmain
    simp only [scanSort, hb, ite_false, emitPhases_spec, List.append_nil]
    change _ ≤ 1 + L * (2^h * (1024*(w+1)) + 9)
    change _ ≤ 1 + L * (2^h * (1000*(w+1)) + 9) at hwork
    change 1 + 5*(h+d) + 5*L + _ + 1 ≤ _
    omega

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSuccessorDecodeCost
section
/-!
# Word work to decode a successor message

The successor field of Lemma 10.1 comprises three control words and a five-word
record. The validator scans each word into a register once. It returns the parsed
successor together with a flag for equality with the canonical eight registers.
This separates parsing from rejection, including when the input is a clamped field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSerialization

open BurstRAM RAMSort

variable {w cap : ℕ}

def scanFieldWord (b : Fin (8 * w) → Bool) (i : Fin 8) : Word w × ℕ :=
  scanWord fun j ↦ b (finProdFinEquiv (i, j))

private theorem scanFieldWord_value (b : Fin (8 * w) → Bool) (i : Fin 8) :
    (scanFieldWord b i).1 = (arrayBits 8 w).symm b i := by
  rw [scanFieldWord, scanWord_eq]
  apply (wordBits w).injective
  funext j
  rw [Equiv.apply_symm_apply, ← arrayBits_at, Equiv.apply_symm_apply]

/-- Each scan returns its word and operation count. The eight register writes are
charged once when saving the results. -/
def scanEight (b : Fin (8 * w) → Bool) : (Fin 8 → Word w) × ℕ :=
  let f₀ := scanFieldWord b 0
  let f₁ := scanFieldWord b 1
  let f₂ := scanFieldWord b 2
  let f₃ := scanFieldWord b 3
  let f₄ := scanFieldWord b 4
  let f₅ := scanFieldWord b 5
  let f₆ := scanFieldWord b 6
  let f₇ := scanFieldWord b 7
  (![f₀.1, f₁.1, f₂.1, f₃.1, f₄.1, f₅.1, f₆.1, f₇.1],
    f₀.2 + f₁.2 + f₂.2 + f₃.2 + f₄.2 + f₅.2 + f₆.2 + f₇.2 + 8)

private theorem scanEight_value (b : Fin (8 * w) → Bool) :
    (scanEight b).1 = (arrayBits 8 w).symm b := by
  funext i
  fin_cases i <;> apply scanFieldWord_value

def checkEight (a c : Fin 8 → Word w) : Bool :=
  (List.finRange 8).all fun i ↦ decide (a i = c i)

private theorem checkEight_valid (a c : Fin 8 → Word w) :
    checkEight a c = true ↔ a = c := by
  simp [checkEight, funext_iff]

/-- Parse the saved control and record fields and compare with the canonical words.
Allow 24 operations for dispatch (status, cost cap and up to three record tags)
and copying the payload. Allow 24 for forming the canonical control and record
words. Comparing eight registers costs at most six operations per register
(loop test, advance, two loads, equality and branch) plus the final test.
Returning the successor and flag costs two more writes. -/
def scanSuccessor (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (Successor w cap × Bool) × ℕ :=
  let saved := scanEight b
  let f := successorFormat hw hc
  let parsed := f.parse saved.1
  ((parsed, checkEight saved.1 (f.words parsed)), saved.2 + 24 + 24 + (6 * 8 + 1) + 2)

theorem scanSuccessor_value (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.1 = (successorFormat hw hc).parse ((arrayBits 8 w).symm b) := by
  simp only [scanSuccessor, scanEight_value]

theorem scanSuccessor_valid (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).1.2 = true ↔
      b = (successorFormat hw hc).encode ((successorFormat hw hc).parse ((arrayBits 8 w).symm b)) := by
  simp only [scanSuccessor, scanEight_value, checkEight_valid, Format.encode]
  exact (arrayBits 8 w).symm_apply_eq

theorem scanSuccessor_cost (hw : 2 ≤ w) (hc : cap < 2 ^ w) (b : Fin (8 * w) → Bool) :
    (scanSuccessor hw hc b).2 ≤ 224 * (w + 1) := by
  simp only [scanSuccessor, scanEight, scanFieldWord, scanWord_steps]
  omega

end RAMSerialization

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputFields
section
/-!
# Reading fixed-width fields with a finite stack control

The reader consumes one unary count mark and one input bit at a time. It
collects the bits in reverse order and restores them to their destination in
a second pass. Both passes use the same finite control at every input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open Routine

/-- Fixed-width fields following the prefix on a site tape, namely the address, four-bit
header, and incident vector. -/
inductive Field where
  | address | header | incident
  deriving DecidableEq

/-- Select the unary width counter for the address, header, or incident vector. -/
def Field.counter : Field → InputPort
  | .address => .addressCount
  | .header => .count
  | .incident => .incidentCount

/-- Select the stack on which the reader deposits the requested field. -/
def Field.output : Field → InputPort
  | .address => .address
  | .header => .header
  | .incident => .incident

def copyBit :=
  popCase InputPort.input (Routine.halt false) (Routine.push .tmp false) (Routine.push .tmp true)

/-- Consume one input bit per true width mark, pushing the bits onto a temporary stack in
reverse order. -/
def collect (f : Field) :=
  popLoop f.counter (fun _ => true) (Routine.halt false) copyBit

/-- Move the collected field bits from the temporary stack to their output stack in original
order. -/
def restore (f : Field) :=
  popLoop .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)

/-- Read one fixed-width field by collecting its bits and then restoring their order. -/
def readField (f : Field) := (collect f).followedBy (restore f)

/-- The unrelated registers are carried through all field instructions. -/
private def frame (s : Stacks InputPort) (f : Field) (input count tmp output : List Bool) :
    Stacks InputPort := fun j =>
  if j = .input then input else if j = f.counter then count else
    if j = .tmp then tmp else if j = f.output then output else s j

private theorem frame_eq (s : Stacks InputPort) (f : Field) :
    frame s f (s .input) (s f.counter) (s .tmp) (s f.output) = s := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_in (s : Stacks InputPort) (f : Field) (x c t o x' : List Bool) :
    Function.update (frame s f x c t o) .input x' = frame s f x' c t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_count (s : Stacks InputPort) (f : Field) (x c t o c' : List Bool) :
    Function.update (frame s f x c t o) f.counter c' = frame s f x c' t o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_tmp (s : Stacks InputPort) (f : Field) (x c t o t' : List Bool) :
    Function.update (frame s f x c t o) .tmp t' = frame s f x c t' o := by
  funext j
  cases j <;> cases f <;> rfl

private theorem write_out (s : Stacks InputPort) (f : Field) (x c t o o' : List Bool) :
    Function.update (frame s f x c t o) f.output o' = frame s f x c t o' := by
  funext j
  cases j <;> cases f <;> rfl

private theorem at_count (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.counter = c := by cases f <;> rfl

private theorem at_tmp (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o .tmp = t := by cases f <;> rfl

private theorem at_out (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    frame s f x c t o f.output = o := by cases f <;> rfl

private theorem copyBit_runs (s : Stacks InputPort) (f : Field) (b : Bool) (x c t o : List Bool) :
    copyBit.Runs 2 (frame s f (b::x) c t o) (frame s f x c (b::t) o) := by
  have put := runs_push InputPort.tmp b (frame s f x c t o)
  rw [at_tmp, write_tmp] at put
  have hi : frame s f (b::x) c t o .input = b :: x := rfl
  cases b with
  | false => exact runs_popCase_false InputPort.input _ _ _ hi (by rw [write_in]; exact put)
  | true => exact runs_popCase_true InputPort.input _ _ _ hi (by rw [write_in]; exact put)

private theorem collect_runs (s : Stacks InputPort) (f : Field) (xs suffix t o : List Bool) :
    (collect f).Runs (3*xs.length+1) (frame s f (xs++suffix) (List.replicate xs.length true) t o)
      (frame s f suffix [] (xs.reverse ++ t) o) := by
  induction xs generalizing t with
  | nil =>
    exact Runs.popLoop_empty f.counter (fun _ => true) (Routine.halt false) copyBit (at_count s f suffix [] t o)
  | cons b bs ih =>
    let c := List.replicate bs.length true
    let x := bs ++ suffix
    have h := Runs.popLoop_true_continue (mid := frame s f x c (b::t) o) (n := 2) f.counter (fun _ => true) (Routine.halt false) copyBit
      (at_count s f (b::x) (true::c) t o) rfl
      (by rw [write_count]; exact copyBit_runs s f b x c t o) (ih (b::t))
    simpa [collect, c, x, List.replicate_succ, List.reverse_cons, List.append_assoc,
      Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem restore_runs (s : Stacks InputPort) (f : Field) (x c t o : List Bool) :
    (restore f).Runs (2*t.length+1) (frame s f x c t o) (frame s f x c [] (t.reverse++o)) := by
  induction t generalizing o with
  | nil => exact Runs.popLoop_empty .tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true) (at_tmp s f x c [] o)
  | cons b bs ih =>
    have put : (Routine.push f.output b).Runs 1 (frame s f x c bs o) (frame s f x c bs (b::o)) := by
      rw [← write_out s f x c bs o (b::o)]
      have hs : StackStep (Routine.push f.output b).standalone (some ()) (frame s f x c bs o)
          none (Function.update (frame s f x c bs o) f.output (b :: frame s f x c bs o f.output)) :=
        .push rfl
      rw [at_out] at hs
      exact .cons hs (.nil ..)
    have h := Runs.popLoop_continue (mid := frame s f x c bs (b::o)) (n := 1) InputPort.tmp (fun _ => true) (Routine.push f.output false) (Routine.push f.output true)
      (at_tmp s f x c (b::bs) o) rfl (by rw [write_tmp]; cases b <;> exact put) (ih (b::o))
    simpa [restore, List.reverse_cons, List.append_assoc, Nat.mul_succ, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h

/-- Deterministic stack update after a field has been read. -/
def fieldResult (s : Stacks InputPort) (f : Field) (data suffix : List Bool) : Stacks InputPort :=
  Function.update (Function.update (Function.update s .input suffix) f.counter []) f.output (data ++ s f.output)

/-- One counter mark and one input bit are consumed in three stack steps,
then two steps restore each bit to its original order. -/
theorem readField_runs (s : Stacks InputPort) (f : Field) (data suffix : List Bool)
    (hin : s .input = data ++ suffix) (hc : s f.counter = List.replicate data.length true)
    (ht : s .tmp = []) :
    (readField f).Runs (5*data.length+2) s (fieldResult s f data suffix) := by
  have h₁ := collect_runs s f data suffix [] (s f.output)
  simp only [List.append_nil] at h₁
  have h₂ := restore_runs s f suffix [] data.reverse (s f.output)
  simp only [List.length_reverse, List.reverse_reverse] at h₂
  have hs := frame_eq s f
  rw [hin, hc, ht] at hs
  have he : frame s f suffix [] [] (data ++ s f.output) = fieldResult s f data suffix := by
    funext i
    cases f <;> cases i <;> first | rfl | exact ht.symm
  rw [hs] at h₁
  rw [he] at h₂
  exact (show 3*data.length+1+(2*data.length+1) = 5*data.length+2 by omega) ▸ h₁.followedBy h₂

/-- A zero padding bit consumes a pop and a return. A one in this region
executes a rejecting halt. -/
def padding := popLoop InputPort.input (fun _ => true) Routine.ret (Routine.halt false)

theorem padding_runs (s : Stacks InputPort) (n : ℕ) (hi : s .input = List.replicate n false) :
    padding.Runs (2*n+1) s (Function.update s .input []) := by
  induction n generalizing s with
  | zero =>
    change s .input = [] at hi
    have he : Function.update s .input [] = s := by rw [← hi]; exact Function.update_eq_self _ _
    rw [he]
    exact Runs.popLoop_empty InputPort.input _ _ _ hi
  | succ n ih =>
    rw [List.replicate_succ] at hi
    let t := Function.update s InputPort.input (List.replicate n false)
    have hh := Runs.popLoop_false_continue InputPort.input (fun _ => true) Routine.ret (Routine.halt false)
      hi rfl (runs_ret t) (ih t (Function.update_self ..))
    have he : Function.update t .input [] = Function.update s .input [] := by
      simp [t, Function.update_idem]
    rw [he] at hh
    exact (show 1+1+(2*n+1) = 2*(n+1)+1 by omega) ▸ hh

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMLayout
section
/-!
# The rectangle of primed input positions

Sections 9.2 and 11 fix two consecutive groups with the same literal program
prefix. Every row of the rectangle consists of that prefix, the site address,
four header and cut bits, the incident ports, and zero padding. Only a middle
cut bit at the first group or an existing send port is a branch location.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSerialization

/-- Lengths of the pair's supplied header arrays. -/
structure Lengths where
  /-- Number of bits in the index of each of the two consecutive groups. -/
  index : ℕ
  /-- Number of advice bits supplied in the pair's common header. -/
  advice : ℕ
  /-- Number of supplied cut bits on the incoming side of the first group. -/
  leftCut : ℕ
  /-- Number of shared cut bits chosen between the first and second groups. -/
  middleCut : ℕ
  /-- Number of supplied cut bits on the outgoing side of the second group. -/
  rightCut : ℕ
  /-- Number of header words reserved for each of the left and right cut arrays. -/
  cutCapacity : ℕ
  leftFit : leftCut ≤ cutCapacity
  rightFit : rightCut ≤ cutCapacity

/-- Public fixed offsets of one-bit-per-word header fields. -/
inductive Header (L : Lengths)
  | group (g : Fin 2) (i : Fin L.index)
  | advice (i : Fin L.advice)
  | leftCut (i : Fin L.leftCut)
  | rightCut (i : Fin L.rightCut)
  deriving DecidableEq

/-- Size of the reserved header in words. Three cut lengths precede two group indices, the
advice and two outer cut arrays. -/
def Header.count (L : Lengths) := 3 + 2*L.index + L.advice + 2*L.cutCapacity

/-- Physical word address of a supplied header bit, using one word per bit and the reserved
stride between the outer cuts. -/
def Header.address {L : Lengths} (j : Header L) : Fin (Header.count L) :=
  match j with
  | .group g i => ⟨3 + g.val * L.index + i.val, by
      rcases (show g.val = 0 ∨ g.val = 1 by have := g.isLt; omega) with hg | hg <;>
        simp [hg, Header.count] <;> omega⟩
  | .advice i => ⟨3 + 2*L.index + i.val, by unfold Header.count; omega⟩
  | .leftCut i => ⟨3 + 2*L.index + L.advice + i.val, by have := L.leftFit; unfold Header.count; omega⟩
  | .rightCut i => ⟨3 + 2*L.index + L.advice + L.cutCapacity + i.val, by have := L.rightFit; unfold Header.count; omega⟩

/-- Index a complete internal assignment, allowing every value on all
directed transcript bits as well as on the middle cut. -/
abbrev Internal (L : Lengths) (r H w : ℕ) :=
  (Fin L.middleCut) ⊕ (Fin 2 × RAMLayout.SharedBit r H w)

/-- A site in the pair of primed groups, identified by its group and its `r`-bit site index. -/
abbrev Site (r : ℕ) := Fin 2 × Fin (2^r)

/-- The five parts of a row, in the paper's order. -/
abbrev Field (P r H w pad : ℕ) :=
  Fin P ⊕ Fin r ⊕ Fin 4 ⊕ RAMLayout.Slot r H w ⊕ Fin pad

/-- One bit position in the input rectangle, specified by a group, a site and a field within
that site's row. -/
abbrev Cell (P r H w pad : ℕ) := Site r × Field P r H w pad

/-- The position within a row has exactly the arithmetic offset obtained by
concatenating its fields. -/
def fieldIndex (P r H w pad : ℕ) :
    Field P r H w pad ≃ Fin (P+(r+(4+(width r H w+pad)))) :=
  let ports := ((offset r H w).sumCongr (Equiv.refl (Fin pad))).trans finSumFinEquiv
  let header := ((Equiv.refl (Fin 4)).sumCongr ports).trans finSumFinEquiv
  let address := ((Equiv.refl (Fin r)).sumCongr header).trans finSumFinEquiv
  ((Equiv.refl (Fin P)).sumCongr address).trans finSumFinEquiv

/-- Row-major flattening for the two groups, all their sites and all their
bit positions. -/
def cellIndex (P r H w pad : ℕ) : Cell P r H w pad ≃
    Fin ((2 * 2^r) * (P+(r+(4+(width r H w+pad))))) :=
  (finProdFinEquiv.prodCongr (fieldIndex P r H w pad)).trans finProdFinEquiv

variable {P r H w pad : ℕ} {L : Lengths}

/-- Prefix and address are private literals. The only external probes in a
row position are a prescribed header read or a read at a chosen endpoint. -/
inductive Ref (L : Lengths) (r H w : ℕ)
  | literal (value : Bool)
  | header (j : Header L)
  | shared (b : Internal L r H w)

/-- Resolve the four bits following the address. Beyond a supplied field's
length the bit is a literal zero. -/
def headerRef (L : Lengths) (g : Fin 2) (v : Fin (2^r)) (i : Fin 4) : Ref L r H w :=
  match i.val with
  | 0 => if h : v.val < L.index then .header (.group g ⟨v.val,h⟩) else .literal false
  | 1 => if h : v.val < L.advice then .header (.advice ⟨v.val,h⟩) else .literal false
  | 2 => if g = 0 then
      if h : v.val < L.leftCut then .header (.leftCut ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
  | _ => if g = 0 then
      if h : v.val < L.middleCut then .shared (.inl ⟨v.val,h⟩) else .literal false
    else if h : v.val < L.rightCut then .header (.rightCut ⟨v.val,h⟩) else .literal false

/-- Resolve a row bit to a literal, a supplied header bit or an internal shared bit. Padding
and missing ports resolve to zero. -/
def cellRef (L : Lengths) (prefixBits : Fin P → Bool) (c : Cell P r H w pad) : Ref L r H w :=
  match c.2 with
  | .inl p => .literal (prefixBits p)
  | .inr (.inl a) => .literal (RAMSerialization.wordBits r c.1.2 a)
  | .inr (.inr (.inl i)) => headerRef L c.1.1 c.1.2 i
  | .inr (.inr (.inr (.inl port))) =>
    match hs : source (c.1.2, port) with
    | none => .literal false
    | some u => .shared (.inr (c.1.1, ⟨u, source_shared hs⟩))
  | .inr (.inr (.inr (.inr _))) => .literal false

/-- Read the Boolean value of a row reference using the supplied header and the assignment to
internal bits. -/
def Ref.value (hdr : Header L → Bool) (bits : Internal L r H w → Bool) : Ref L r H w → Bool
  | .literal b => b
  | .header j => hdr j
  | .shared j => bits j

/-- Only the outgoing middle-cut slot of group zero and existing send slots
are visited as binary branches during the first pass. -/
def cellOwner (L : Lengths) (c : Cell P r H w pad) : Bool :=
  match c.2 with
  | .inr (.inr (.inl j)) => decide (j = 3 ∧ c.1.1 = 0 ∧ c.1.2.val < L.middleCut)
  | .inr (.inr (.inr (.inl port))) => decide (IsSend (c.1.2, port))
  | _ => false

def owner (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) : Cell P r H w pad :=
  match b with
  | .inl v => ((0, ⟨v.val, v.isLt.trans_le hmid⟩), .inr (.inr (.inl 3)))
  | .inr (g, port) => ((g, port.val.1), .inr (.inr (.inr (.inl port.val.2))))

theorem owner_designated (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :
    cellOwner L (owner (P := P) (pad := pad) hmid b) = true := by
  rcases b with v | ⟨g, port⟩
  · simp [owner, cellOwner, v.isLt]
  · simpa [owner, cellOwner] using port.property

def ownerBit (c : {c : Cell P r H w pad // cellOwner L c = true}) : Internal L r H w := by
  rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
  · simp [cellOwner] at hc
    exact .inl ⟨v.val,hc.2.2⟩
  · exact .inr (g, ⟨(v,port), by simpa [cellOwner] using hc⟩)
  · simp [cellOwner] at hc

/-- A bijection, including multiplicities, from the bits in (9.4) to the
exact cells where the first-pass RAM makes a branch. -/
def ownerEquiv (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) :
    Internal L r H w ≃ {c : Cell P r H w pad // cellOwner L c = true} where
  toFun b := ⟨owner hmid b, owner_designated hmid b⟩
  invFun := ownerBit
  left_inv b := by
    rcases b with v | ⟨g, port⟩
    · rfl
    · rfl
  right_inv c := by
    rcases c with ⟨⟨⟨g,v⟩, p | (a | (i | (port | padbit)))⟩, hc⟩
    · simp [cellOwner] at hc
    · simp [cellOwner] at hc
    · obtain ⟨rfl,rfl,hv⟩ : i = 3 ∧ g = 0 ∧ v.val < L.middleCut := by simpa [cellOwner] using hc
      rfl
    · rfl
    · simp [cellOwner] at hc

/-- Physical cell that stores one chosen bit, for second-pass random access. -/
def chosenAddress (P pad : ℕ) (hmid : L.middleCut ≤ 2^r) (b : Internal L r H w) :=
  cellIndex P r H w pad ((ownerEquiv P pad hmid b).val)

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseIncidenceCNF
section
/-! # Boolean clauses for the local incidence of an ordered parse

Each candidate production has one selection bit. Clauses require a root and both children
of each selected split, exclude ill-typed or conflicting events, and give every nonroot
production a parent. The clauses refer only to selection bits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar

open HardnessCNF

variable {k : ℕ} {V H : Type*}

noncomputable def positives (p : Fin k → Prop) : List (Literal k) := by
  classical exact ((List.finRange k).filter (fun i => decide (p i))).map (fun i => (i, true))

noncomputable def whenClause (p : Prop) (c : List (Literal k)) : CNF k := by
  classical exact if p then [c] else []

def targets (e : ParseEvent V H) : List (ℕ × ℕ × H) :=
  match e.production with
  | .inl _ => []
  | .inr (b, i, j) => [(e.start, b, i), (e.start + b + 1, e.layer - b - 1, j)]

private theorem mem_targets (e : ParseEvent V H) (l d : ℕ) (h : H) :
    (l, d, h) ∈ targets e ↔ e.Requests l d h := by
  rcases e with ⟨a, t, s, v | ⟨b,i,j⟩⟩ <;> simp [targets, ParseEvent.Requests]

/-- Clauses for a designated root and a finite enumeration of candidate productions. -/
noncomputable def incidenceCNF (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) : CNF k :=
  [positives (fun i => (event i).Matches l d h)] ++
    (List.finRange k).flatMap fun i =>
      whenClause (¬ (event i).WellFormed) [(i, false)] ++
      ((List.finRange k).flatMap fun j =>
        whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
          event i ≠ event j) [(i, false), (j, false)]) ++
      ((targets (event i)).map fun t =>
        (i, false) :: positives fun j => (event j).Matches t.1 t.2.1 t.2.2) ++
      whenClause (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
        (event j).Requests (event i).start (event i).layer (event i).state)

/-- The table whose events have selected flags. -/
noncomputable def selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool) :
    Finset (ParseEvent V H) := by
  classical exact (Finset.univ.filter fun i => x i = true).image event

@[simp] theorem mem_selectedEvents (event : Fin k → ParseEvent V H) (x : Fin k → Bool)
    (e : ParseEvent V H) : e ∈ selectedEvents event x ↔ ∃ i, x i = true ∧ event i = e := by
  classical simp [selectedEvents]

private def satClause (x : Fin k → Bool) (c : List (Literal k)) : Prop :=
  ∃ a ∈ c, x a.1 = a.2

private theorem sat_positives (p : Fin k → Prop) (x : Fin k → Bool) :
    satClause x (positives p) ↔ ∃ i, p i ∧ x i = true := by
  classical simp [satClause, positives]

private theorem sat_cons_neg (i : Fin k) (c : List (Literal k)) (x : Fin k → Bool) :
    satClause x ((i, false) :: c) ↔ (x i = true → satClause x c) := by
  cases h : x i <;> simp [satClause, h]

private theorem sat_append (p q : CNF k) (x : Fin k → Bool) :
    Satisfies (p ++ q) x ↔ Satisfies p x ∧ Satisfies q x := by
  simp [Satisfies]; aesop

private theorem sat_flatMap {α : Type*} (s : List α) (f : α → CNF k) (x : Fin k → Bool) :
    Satisfies (s.flatMap f) x ↔ ∀ a ∈ s, Satisfies (f a) x := by
  simp [Satisfies]; aesop

private theorem sat_map {α : Type*} (s : List α) (f : α → List (Literal k))
    (x : Fin k → Bool) : Satisfies (s.map f) x ↔ ∀ a ∈ s, satClause x (f a) := by
  simp [Satisfies, satClause]

private theorem sat_single (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies [c] x ↔ satClause x c := by simp [Satisfies, satClause]

private theorem sat_when (p : Prop) (c : List (Literal k)) (x : Fin k → Bool) :
    Satisfies (whenClause p c) x ↔ (p → satClause x c) := by
  classical by_cases h : p <;> simp [whenClause, h, Satisfies, satClause]

/-- The satisfying assignments select exactly the locally valid tables with the given root. -/
theorem satisfies_incidenceCNF_iff (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H)
    (x : Fin k → Bool) :
    Satisfies (incidenceCNF event l d h) x ↔ IsParseTable (selectedEvents event x) l d h := by
  classical
  simp only [incidenceCNF, sat_append, sat_flatMap, sat_map, sat_single, sat_when,
    sat_cons_neg, sat_positives, List.mem_finRange, true_implies]
  have empty : ¬ satClause x [] := by simp [satClause]
  constructor
  · rintro ⟨⟨r, hr, xr⟩, hy⟩
    constructor
    · exact ⟨event r, (mem_selectedEvents ..).mpr ⟨r, xr, rfl⟩, hr⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.1 hn xi)
    · intro e he f hf hs ht
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact Classical.byContradiction fun hn => empty ((hy i).1.1.2 j ⟨hs, ht, hn⟩ xi xj)
    · intro e he a t v req
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      obtain ⟨j, hj, xj⟩ := (hy i).1.2 (a,t,v) ((mem_targets ..).mpr req) xi
      exact ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
    · intro e he
      obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
      by_cases hr : (event i).Matches l d h
      · exact Or.inl hr
      · obtain ⟨j, hj, xj⟩ := (hy i).2 hr xi
        exact Or.inr ⟨event j, (mem_selectedEvents ..).mpr ⟨j, xj, rfl⟩, hj⟩
  · intro table
    obtain ⟨e, he, hr⟩ := table.root
    obtain ⟨i, xi, rfl⟩ := (mem_selectedEvents ..).mp he
    refine ⟨⟨i, hr, xi⟩, fun i => ?_⟩
    have mem (j : Fin k) (xj : x j = true) := (mem_selectedEvents event x (event j)).mpr ⟨j, xj, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro hn xi
      exact (hn (table.typed _ (mem _ xi))).elim
    · rintro j ⟨hs, ht, hn⟩ xi xj
      exact (hn (table.unique _ (mem _ xi) _ (mem _ xj) hs ht)).elim
    · rintro ⟨a,t,v⟩ hreq xi
      obtain ⟨f, hf, hm⟩ := table.children _ (mem _ xi) a t v ((mem_targets ..).mp hreq)
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hm, xj⟩
    · intro hn xi
      obtain ⟨f, hf, hr⟩ := (table.parent _ (mem _ xi)).resolve_left hn
      obtain ⟨j, xj, rfl⟩ := (mem_selectedEvents ..).mp hf
      exact ⟨j, hr, xj⟩



@[simp] private theorem literalCount_zero : literalCount ([] : CNF k) = 0 := rfl

@[simp] private theorem literalCount_singleton (c : List (Literal k)) : literalCount [c] = c.length := by
  simp [literalCount]

private theorem literalCount_append (p q : CNF k) :
    literalCount (p ++ q) = literalCount p + literalCount q := by
  simp [literalCount]

private theorem literalCount_flatMap_le {α : Type*} (xs : List α) (f : α → CNF k) (M : ℕ)
    (h : ∀ a ∈ xs, literalCount (f a) ≤ M) :
    literalCount (xs.flatMap f) ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [literalCount_append, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha hx

private theorem positives_length_le (p : Fin k → Prop) : (positives p).length ≤ k := by
  classical
  simp only [positives, List.length_map]
  simpa using List.length_filter_le (fun i => decide (p i)) (List.finRange k)

private theorem when_count_le (p : Prop) (c : List (Literal k)) :
    literalCount (whenClause p c) ≤ c.length := by
  classical by_cases h : p <;> simp [whenClause, h]

private theorem child_count_le (e : ParseEvent V H) (i : Fin k)
    (p : ℕ × ℕ × H → Fin k → Prop) :
    literalCount ((targets e).map fun t => (i, false) :: positives (p t)) ≤ 2 * (k + 1) := by
  cases he : e.production with
  | inl _ => simp [targets, he]
  | inr v =>
    obtain ⟨b, j, j'⟩ := v
    simp only [targets, he, List.map_cons, List.map_nil, literalCount, List.length_cons,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have h₁ := positives_length_le (p (e.start, b, j))
    have h₂ := positives_length_le (p (e.start + b + 1, e.layer - b - 1, j'))
    omega

/-- Quadratic bound on the number of literal occurrences read by the query program. -/
theorem literalCount_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    literalCount (incidenceCNF event l d h) ≤ k + k * (5 * k + 4) := by
  classical
  rw [incidenceCNF, literalCount_append, literalCount_singleton]
  apply Nat.add_le_add (positives_length_le _)
  refine (literalCount_flatMap_le _ _ (5 * k + 4) ?_).trans (by simp)
  intro i _
  simp only [literalCount_append]
  have h₁ := when_count_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := literalCount_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 2
      (fun j _ => when_count_le _ _)
  have h₃ := child_count_le (event i) i (fun t j => (event j).Matches t.1 t.2.1 t.2.2)
  have h₄ := when_count_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  have h₅ := positives_length_le (fun j => (event j).Requests (event i).start
    (event i).layer (event i).state)
  simp only [List.length_cons, List.length_nil, List.length_finRange] at h₁ h₂ h₄
  omega

private theorem length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hx := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h a List.mem_cons_self) hx

private theorem when_length_le (p : Prop) (c : List (Literal k)) : (whenClause p c).length ≤ 1 := by
  classical by_cases h : p <;> simp [whenClause, h]

/-- Guarding each clause costs at most this many extra literals. -/
theorem length_incidenceCNF_le (event : Fin k → ParseEvent V H) (l d : ℕ) (h : H) :
    (incidenceCNF event l d h).length ≤ 1 + k * (k + 4) := by
  classical
  rw [incidenceCNF, List.length_append]
  apply Nat.add_le_add_left
  refine (length_flatMap_le _ _ (k + 4) ?_).trans (by simp)
  intro i _
  simp only [List.length_append, List.length_map]
  have h₁ := when_length_le (¬ (event i).WellFormed) [(i, false)]
  have h₂ := length_flatMap_le (List.finRange k) (fun j =>
    whenClause ((event i).start = (event j).start ∧ (event i).layer = (event j).layer ∧
      event i ≠ event j) [(i, false), (j, false)]) 1
      (fun j _ => when_length_le _ _)
  have h₃ : (targets (event i)).length ≤ 2 := by
    cases he : (event i).production with
    | inl _ => simp [targets, he]
    | inr v => obtain ⟨b,u,v⟩ := v; simp [targets, he]
  have h₄ := when_length_le (¬ (event i).Matches l d h) ((i, false) :: positives fun j =>
    (event j).Requests (event i).start (event i).layer (event i).state)
  simp only [List.length_finRange, Nat.mul_one] at h₂
  omega

end ParseGrammar

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ParseTreeBits
section
/-! # Parsimonious Boolean encoding of an ordered parse

The flags selected by a satisfying assignment are precisely the occurrences of
one tree. Conversely, the characteristic function of a tree's occurrences
satisfies every incidence clause. Thus summation over accepted Boolean witnesses
counts each ordered tree exactly once.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ParseGrammar.EventCode

variable (V H : Type*) [Fintype V] [Fintype H] (D : ℕ) (d : Fin D) (h : H)

/-- The finite Boolean word recording exactly the occurrences of the parse. -/
noncomputable def treeBits (t : OrderedParse V H d.val) :
    Fin (Fintype.card (EventCode V H D)) → Bool :=
  (selectedEquiv V H D).symm ⟨t.events 0 h, fun e he => by
    have hb := t.event_bounds 0 h he
    have hd := d.isLt
    exact e.bounded_of_wellFormed ((t.events_isParseTable 0 h).typed e he) (by omega) (by omega)⟩

@[simp] theorem selected_treeBits (t : OrderedParse V H d.val) :
    selected V H D (treeBits V H D d h t) = t.events 0 h :=
  congrArg Subtype.val ((selectedEquiv V H D).apply_symm_apply _)

theorem treeBits_satisfies (t : OrderedParse V H d.val) :
    HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) (treeBits V H D d h t) := by
  apply (satisfies_incidenceCNF_iff ..).mpr
  change IsParseTable (selected V H D (treeBits V H D d h t)) 0 d.val h
  rw [selected_treeBits]
  exact t.events_isParseTable 0 h

theorem unique_tree
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    ∃! t : OrderedParse V H d.val, t.events 0 h = selected V H D x.1 :=
  ((satisfies_incidenceCNF_iff ..).mp x.2).existsUnique_parse

/-- For a fixed root degree and state, the accepting words are in bijection
with the ordered parse trees. -/
noncomputable def satisfyingEquiv :
    {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x} ≃
      OrderedParse V H d.val where
  toFun x := (unique_tree V H D d h x).exists.choose
  invFun t := ⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩
  left_inv x := by
    apply Subtype.ext
    apply (selectedEquiv V H D).injective
    apply Subtype.ext
    rw [selectedEquiv_apply, selectedEquiv_apply, selected_treeBits]
    exact (unique_tree V H D d h x).exists.choose_spec
  right_inv t := by
    let x := (⟨treeBits V H D d h t, treeBits_satisfies V H D d h t⟩ :
      {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x})
    exact (unique_tree V H D d h x).unique (unique_tree V H D d h x).exists.choose_spec
      (selected_treeBits V H D d h t).symm

theorem events_satisfyingEquiv
    (x : {x // HardnessCNF.Satisfies (incidenceCNF (enumerate V H D) 0 d.val h) x}) :
    (satisfyingEquiv V H D d h x).events 0 h = selected V H D x.val :=
  (unique_tree V H D d h x).exists.choose_spec

end ParseGrammar.EventCode

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SectorSpeeds
section
/-!
# Directional speeds on an affine sector

In Section 4.1 of *VP and VNP differ over every field*, the sector map takes
affine segments to constant-speed geodesics. The distance per unit step in
a direction is independent of the step length. Fraction transport toward a
point beyond a second interior base point shows that the speed is independent
of the base point as well.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Set
open scoped Topology

variable {D : Set (ℝ × ℝ)} {X : Type*} [PseudoMetricSpace X] {H : (ℝ × ℝ) → X}

/-- A sufficiently short positive step from an interior point stays in the domain. -/
theorem exists_positive_step_mem {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hN : (fun t : ℝ ↦ p + t • v) ⁻¹' D ∈ 𝓝 0 := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨r, hr, hrD⟩ := exists_Ico_subset_of_mem_nhds hN (exists_gt 0)
  exact ⟨r / 2, by linarith, hrD ⟨by linarith, by linarith⟩⟩

variable (hD : Convex ℝ D) (ht : FractionTransport X)
  (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
    AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))

private def RadialSpeedAt (D : Set (ℝ × ℝ)) (H : (ℝ × ℝ) → X) (p v : ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → p + t • v ∈ D → dist (H p) (H (p + t • v)) = t * a

include hH in
private theorem radial_distance_mul {p v : ℝ × ℝ} (hp : p ∈ D) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (hy : p + t • v ∈ D) :
    t * dist (H p) (H (p + s • v)) = s * dist (H p) (H (p + t • v)) := by
  have htpos : 0 < t := hs.trans_le hst
  have hr := (hH hp hy (div_nonneg hs.le htpos.le) ((div_le_one htpos).mpr hst)).1
  have heq : (1 - s / t) • p + (s / t) • (p + t • v) = p + s • v := by
    match_scalars <;> field_simp
    ring
  rw [heq] at hr
  rw [hr]
  field_simp

include hH in
private theorem exists_local_speed {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∃ a, RadialSpeedAt D H p v a := by
  obtain ⟨r, hr, hrD⟩ := exists_positive_step_mem hp v
  refine ⟨dist (H p) (H (p + r • v)) / r, fun t ht' htv ↦ ?_⟩
  rw [← mul_div_assoc, eq_div_iff hr.ne']
  rcases le_total t r with h | h
  · simpa only [mul_comm (dist _ _) r] using radial_distance_mul hH (interior_subset hp) ht' h hrD
  · simpa only [mul_comm (dist _ _) r] using
      (radial_distance_mul hH (interior_subset hp) hr h htv).symm

include hD ht hH in
private theorem radial_speed_le {p q v : ℝ × ℝ} (hp : p ∈ interior D) (hq : q ∈ interior D)
    {a b : ℝ} (ha : RadialSpeedAt D H p v a) (hb : RadialSpeedAt D H q v b) : b ≤ a := by
  obtain ⟨r, hr, hrv⟩ := exists_positive_step_mem hp v
  obtain ⟨e, he, hze⟩ := exists_positive_step_mem hq (q - p)
  let z := q + e • (q - p)
  let k : ℝ := (1 + e)⁻¹
  have hden : 0 < 1 + e := by linarith
  have hk : 0 < k := inv_pos.mpr hden
  have hk' : k < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqeq : (1 - k) • p + k • z = q := by
    dsimp [z, k]
    match_scalars <;> field_simp
    ring
  have hveq : (1 - k) • (p + r • v) + k • z = q + ((1 - k) * r) • v := by
    rw [← hqeq]
    module
  have hmem : q + ((1 - k) * r) • v ∈ D := hveq ▸
    hD hrv hze (sub_nonneg.mpr hk'.le) hk.le (by ring)
  have h := ht hk.le hk'.le (hH (interior_subset hp) hze hk.le hk'.le)
    (hH hrv hze hk.le hk'.le)
  rw [hqeq, hveq, dist_self, mul_zero, add_zero, ha r hr hrv,
    hb ((1 - k) * r) (mul_pos (sub_pos.mpr hk') hr) hmem, ← mul_assoc] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (sub_pos.mpr hk') hr)).mp h

include hD ht hH in
/-- A single directional speed applies to all positive steps from all interior
base points, including steps that end on the boundary of the domain. -/
theorem exists_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ speed : (ℝ × ℝ) → ℝ, ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ),
      0 < t → x + t • v ∈ D → dist (H x) (H (x + t • v)) = t * speed v := by
  choose speed hs using fun v ↦ exists_local_speed hH hp v
  refine ⟨speed, fun x hx v t ht' htv ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_local_speed hH hx v
  have heq : b = speed v := le_antisymm (radial_speed_le hD ht hH hp hx (hs v) hb)
    (radial_speed_le hD ht hH hx hp hb (hs v))
  rw [← heq]
  exact hb t ht' htv

end WireGeometry

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.SpectralSectorSeminorm
section
/-!
# The pullback seminorm of a spectral sector

In Section 4.1 the speeds of parallel affine segments agree at every
interior base point. The triangle inequality on a small translated triangle
gives subadditivity of the common speed. Reversing and rescaling small
segments gives absolute homogeneity. Moving endpoints towards an interior
point and taking a one-sided limit extends the distance formula to the
entire convex sector, including its boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireGeometry

open Filter Topology

variable {X : Type*} [PseudoMetricSpace X] {D : Set (ℝ × ℝ)} {H : (ℝ × ℝ) → X}

private theorem eventually_interior_step {p : ℝ × ℝ} (hp : p ∈ interior D) (v : ℝ × ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ interior D := by
  have hc : Continuous (fun t : ℝ ↦ p + t • v) := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  exact hlim (isOpen_interior.mem_nhds hp)

private theorem seminorm_of_sector_speed {p : ℝ × ℝ} (hp : p ∈ interior D)
    (speed : (ℝ × ℝ) → ℝ)
    (hs : ∀ x ∈ interior D, ∀ (v : ℝ × ℝ) (t : ℝ), 0 < t → x + t • v ∈ D →
      dist (H x) (H (x + t • v)) = t * speed v) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), (P : (ℝ × ℝ) → ℝ) = speed := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hadd (v w : ℝ × ℝ) : speed (v + w) ≤ speed v + speed w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((eventually_interior_step hp v).and
      (eventually_interior_step hp (v + w)))).exists
    have hpath : p + t • v + t • w = p + t • (v + w) := by module
    have hw := hs (p + t • v) hv w t ht (hpath ▸ interior_subset hvw)
    rw [hpath] at hw
    have htri := dist_triangle (H p) (H (p + t • v)) (H (p + t • (v + w)))
    rw [hs p hp v t ht (interior_subset hv), hw,
      hs p hp (v + w) t ht (interior_subset hvw), ← mul_add] at htri
    exact (mul_le_mul_iff_right₀ ht).mp htri
  have hzero : speed 0 = 0 := by
    have hz := hs p hp 0 1 zero_lt_one (by simpa using interior_subset hp)
    simpa using hz.symm
  have hsmul (r : ℝ) (v : ℝ × ℝ) : speed (r • v) = ‖r‖ * speed v := by
    obtain ⟨t, ht, hv⟩ := (hpos.and (eventually_interior_step hp (r • v))).exists
    have hbase := hs p hp (r • v) t ht (interior_subset hv)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have hend : p + t • (r • v) + (-(t * r)) • v = p := by module
      have he := hs (p + t • (r • v)) hv v (-(t * r)) (neg_pos.mpr (mul_neg_of_pos_of_neg ht hr))
        (by rw [hend]; exact interior_subset hp)
      rw [hend, dist_comm, hbase] at he
      rw [Real.norm_eq_abs, abs_of_neg hr]
      apply mul_left_cancel₀ ht.ne'
      linarith only [he]
    · simp [hzero]
    · have he := hs p hp v (t * r) (mul_pos ht hr) (by simpa [mul_smul] using interior_subset hv)
      rw [mul_smul, hbase, mul_assoc] at he
      rw [Real.norm_eq_abs, abs_of_pos hr]
      exact mul_left_cancel₀ ht.ne' he
  exact ⟨Seminorm.of speed hadd hsmul, rfl⟩

private theorem sector_distance_boundary (hD : Convex ℝ D)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) (P : Seminorm ℝ (ℝ × ℝ))
    (hi : ∀ x ∈ interior D, ∀ y ∈ D, dist (H x) (H y) = P (y - x))
    {x y : ℝ × ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    dist (H x) (H y) = P (y - x) := by
  let f (t : ℝ) := dist (dist (H x) (H y)) ((1 - t) * P (y - x))
  let g (t : ℝ) := t * (dist (H x) (H p) + dist (H y) (H p))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with t ht ht'
    have htpos : 0 < t := ht
    have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
    let u := (1 - t) • x + t • p
    let v := (1 - t) • y + t • p
    have hu : u ∈ interior D := hD.combo_self_interior_mem_interior hx hp hs htpos (by ring)
    have hv : v ∈ interior D := hD.combo_self_interior_mem_interior hy hp hs htpos (by ring)
    have hd := hi u hu v (interior_subset hv)
    have hsub : v - u = (1 - t) • (y - x) := by dsimp [v, u]; module
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs] at hd
    have hxu : dist (H x) (H u) = t * dist (H x) (H p) :=
      (hH hx (interior_subset hp) htpos.le ht'.le).1
    have hyv : dist (H y) (H v) = t * dist (H y) (H p) :=
      (hH hy (interior_subset hp) htpos.le ht'.le).1
    simpa only [f, g, hd, hxu, hyv, mul_add] using dist_dist_dist_le (H x) (H y) (H u) (H v)
  have hcf : Continuous f := by dsimp [f]; fun_prop
  have hcg : Continuous g := by dsimp [g]; fun_prop
  have h0 := le_of_tendsto_of_tendsto hcf.continuousWithinAt.tendsto hcg.continuousWithinAt.tendsto he
  exact dist_le_zero.mp (by simpa [f, g] using h0)

/-- The pullback distances of an affine geodesic parametrization on a convex
sector with nonempty interior are given by a single seminorm on the plane.
The conclusion includes pairs of boundary points. -/
theorem exists_sector_seminorm (hD : Convex ℝ D) (htr : FractionTransport X)
    (hH : ∀ {x y}, x ∈ D → y ∈ D → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      AtFraction (H x) (H y) t (H ((1 - t) • x + t • y)))
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    ∃ P : Seminorm ℝ (ℝ × ℝ), ∀ x ∈ D, ∀ y ∈ D, dist (H x) (H y) = P (y - x) := by
  obtain ⟨speed, hs⟩ := exists_sector_speed hD htr hH hp
  obtain ⟨P, hP⟩ := seminorm_of_sector_speed hp speed hs
  have hi (x : ℝ × ℝ) (hx : x ∈ interior D) (y : ℝ × ℝ) (hy : y ∈ D) :
      dist (H x) (H y) = P (y - x) := by
    have hv := hs x hx (y - x) 1 zero_lt_one (by simpa using hy)
    simpa [← hP] using hv
  exact ⟨P, fun _ hx _ hy ↦ sector_distance_boundary hD hH hp P hi hx hy⟩

end WireGeometry

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeInputParametersPower
section


/-!
# Binary powers for the live bucket exponent

The fixed numerator of the rational exponent is a finite loop bound.
Each iteration copies the base, calls the word multiplier, and restores
the product to its input port for the next call. The word width is supplied
by the stacks and is independent of the number of control states.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputPower

open TapeWord BurstRAM

/-- Ports for the power routine’s base, temporary reversal, and multiplication registers. -/
inductive Port
  | base | tmp | mul (r : Mul.Reg)
  deriving DecidableEq, Fintype

/-- Phases of one power round, from copying the base through multiplication to moving the
product into the next accumulator. -/
inductive Round
  | test | copy | save (b : Bool) | restore | baseBit (b : Bool) | factorBit (b : Bool)
  | mul (s : Mul.State) | reverseProduct | saveProduct (b : Bool)
  | restoreProduct | putProduct (b : Bool)
  deriving DecidableEq, Fintype

/-- Power control carrying a bounded number of remaining rounds and the current multiplication
phase. -/
inductive State (p : ℕ)
  | round (i : Fin (p+1)) (s : Round)
  | done
  deriving DecidableEq, Fintype

/-- Repeat multiplication by a restored copy of the base and transfer each product to the
accumulator for the next round. -/
def code (p : ℕ) : StackCode Port (State p)
  | .done => .halt true
  | .round i s => match s with
    | .test => if i.val = 0 then .goto .done else .goto (.round i .copy)
    | .copy => .pop .base fun b => .round i (b.elim .restore .save)
    | .save b => .push .tmp b (.round i .copy)
    | .restore => .pop .tmp fun b => .round i (b.elim (.mul .init) .baseBit)
    | .baseBit b => .push .base b (.round i (.factorBit b))
    | .factorBit b => .push (.mul .multiplicand) b (.round i .restore)
    | .mul .done => .goto (.round i .reverseProduct)
    | .mul s => (Mul.code s).rename Port.mul (fun q => .round i (.mul q))
    | .reverseProduct => .pop (.mul .accumulator) fun b => .round i (b.elim .restoreProduct .saveProduct)
    | .saveProduct b => .push .tmp b (.round i .reverseProduct)
    | .restoreProduct => .pop .tmp fun b => b.elim
        (.round ⟨i.val - 1, by omega⟩ .test) (fun v => .round i (.putProduct v))
    | .putProduct b => .push (.mul .multiplier) b (.round i .restoreProduct)

/-- Initialize the base and temporary stack together with the accumulator, factor, and product
of the embedded multiplier. -/
def store (base tmp acc factor product : List Bool) : Stacks Port
  | .base => base
  | .tmp => tmp
  | .mul r => Mul.store acc factor product [] [] r

private theorem set_store (base tmp a f v l : List Bool) (k : Port) :
    Function.update (store base tmp a f v) k l = match k with
      | .base => store l tmp a f v
      | .tmp => store base l a f v
      | .mul .multiplier => store base tmp l f v
      | .mul .multiplicand => store base tmp a l v
      | .mul .accumulator => store base tmp a f l
      | .mul _ => Function.update (store base tmp a f v) k l := by
  cases k with
  | base | tmp => funext j; cases j <;> simp [store]
  | mul r =>
    cases r <;> first | rfl | (funext j; cases j with
      | base | tmp => simp [store]
      | mul u => cases u <;> simp [store, Mul.store])

local macro "power_step" : tactic => `(tactic|
  (first | refine StackRuns.cons (.pop rfl) ?_ | refine StackRuns.cons (.push rfl) ?_)
  <;> simp only [store, Mul.store, List.head?_cons, List.tail_cons, List.head?_nil, List.tail_nil,
    Option.elim_some, Option.elim_none, set_store])

variable {p : ℕ} (i : Fin (p+1))

private theorem copy_run (x t a : List Bool) :
    StackRuns (code p) (2 * x.length + 1) (.round i .copy) (store x t a [] [])
      (.round i .restore) (store [] (x.reverse ++ t) a [] []) := by
  induction x generalizing t with
  | nil => power_step; exact .nil ..
  | cons b x ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    power_step
    power_step
    exact ih (b :: t)

private theorem restore_run (x t a f : List Bool) :
    StackRuns (code p) (3 * t.length + 1) (.round i .restore) (store x t a f [])
      (.round i (.mul .init)) (store (t.reverse ++ x) [] a (t.reverse ++ f) []) := by
  induction t generalizing x f with
  | nil => power_step; exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    power_step
    power_step
    power_step
    exact ih (b :: x) (b :: f)

private theorem reverse_run (x t a : List Bool) :
    StackRuns (code p) (2 * a.length + 1) (.round i .reverseProduct) (store x t [] [] a)
      (.round i .restoreProduct) (store x (a.reverse ++ t) [] [] []) := by
  induction a generalizing t with
  | nil => power_step; exact .nil ..
  | cons b a ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    power_step
    power_step
    exact ih (b :: t)

private theorem put_run (x t a : List Bool) :
    StackRuns (code p) (2 * t.length + 1) (.round i .restoreProduct) (store x t a [] [])
      (.round ⟨i.val - 1, by omega⟩ .test) (store x [] (t.reverse ++ a) [] []) := by
  induction t generalizing a with
  | nil => power_step; exact .nil ..
  | cons b t ih =>
    simp only [List.length_cons, Nat.mul_succ, List.reverse_cons, List.append_assoc, List.singleton_append]
    power_step
    power_step
    exact ih (b :: a)

private theorem mul_run {w : ℕ} (x a : Word w) :
    StackRuns (code p) (8*w^2+9*w+4) (.round i (.mul .init))
      (store (wordBits x) [] (wordBits a) (wordBits x) []) (.round i (.mul .done))
      (store (wordBits x) [] [] [] (wordBits (x*a))) := by
  have hinj : Function.Injective Port.mul := fun _ _ h => Port.mul.inj h
  let base := store (wordBits x) [] [] [] []
  have h := (Mul.multiply_word_run x a).lift Port.mul hinj (fun s => State.round i (.mul s)) base
    (target := code p) (by intro q h; cases q <;> first | rfl | simp [Mul.code] at h)
  have hstore (u v t : List Bool) :
      installStacks Port.mul base (Mul.store u v t [] []) = store (wordBits x) [] u v t := by
    funext k
    cases k with
    | mul r => rw [installStacks_at hinj]; rfl
    | base | tmp => rw [installStacks_outside _ _ (by intro r; simp)]; rfl
  have he : PrivateRAM.BinaryOp.mul.eval x a = x * a := by apply Fin.ext; rfl
  simpa only [hstore, he] using h

/-- One round costs a quadratic number of bit operations and leaves the base available. -/
theorem round_run {w : ℕ} (x a : Word w) (hi : i.val ≠ 0) :
    StackRuns (code p) (8*w^2+18*w+10) (.round i .test) (store (wordBits x) [] (wordBits a) [] [])
      (.round ⟨i.val-1, by omega⟩ .test) (store (wordBits x) [] (wordBits (x*a)) [] []) := by
  have h₁ := copy_run i (wordBits x) [] (wordBits a)
  have h₂ := restore_run i [] (wordBits x).reverse (wordBits a) []
  have h₃ := mul_run i x a
  have h₄ := reverse_run i (wordBits x) [] (wordBits (x*a))
  have h₅ := put_run i (wordBits x) (wordBits (x*a)).reverse []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, length_wordBits] at h₁ h₂ h₄ h₅
  have ht := (h₁.trans h₂).trans (h₃.trans
    (StackRuns.cons (StackStep.goto (show code p (.round i (.mul .done)) = _ from rfl)) (h₄.trans h₅)))
  convert StackRuns.cons (StackStep.goto (show code p (.round i .test) =
    .goto (.round i .copy) by simp [code, hi])) ht using 1
  ring

/-- The full fixed power loop works at every bit width, including zero width. -/
theorem power_run {w : ℕ} (x a : Word w) :
    StackRuns (code p) (i.val * (8*w^2+18*w+10) + 1) (.round i .test)
      (store (wordBits x) [] (wordBits a) [] []) .done
      (store (wordBits x) [] (wordBits (Fin.ofNat (2^w) (x.val^i.val*a.val))) [] []) := by
  obtain ⟨k, hk⟩ := i
  induction k generalizing a with
  | zero =>
    have he : Fin.ofNat (2^w) (x.val^0*a.val) = a := by apply Fin.ext; simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt]
    simpa only [he, Nat.zero_mul, Nat.zero_add] using StackRuns.cons (StackStep.goto (show code p (.round ⟨0,hk⟩ .test) =
      .goto .done by simp [code])) (StackRuns.nil (code := code p) .done (store (wordBits x) [] (wordBits a) [] []))
  | succ k ih =>
    have h := (round_run (⟨k+1,hk⟩ : Fin (p+1)) x a (by simp)).trans (ih (x*a) (by omega))
    convert h using 1
    · change (k+1)*_+1 = _ + (k*_+1)
      ring
    · congr 2
      apply Fin.ext
      change (x.val ^ (k+1) * a.val) % _ = (x.val ^ k * ((x.val * a.val) % (2^w))) % _
      rw [Nat.mul_mod_mod, pow_succ, Nat.mul_assoc]

end RAMTape.InputPower

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMValidatorLocality
section


/-!
# Locality of the distributed RAM validator

A processor can check its candidate path using its own header, the two
adjacent successor fields when present, and the sort fields incident to it.
The comparison layers may carry arbitrary records. Agreement of the received
blocks suffices to reproduce the local replay and agreement of the sent
blocks suffices to reproduce the local send checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*} [LinearOrder α] {h d : ℕ}

private theorem localLayer_congr (s : Stage (h+d)) (v : Fin (2^d))
    {f g : Sends h d s α}
    (hpeer : ∀ hc, f hc (sourceSite s hc v) = g hc (sourceSite s hc v))
    (input : Wires h α) : localLayer s f v input = localLayer s g v input := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, ↓reduceDIte, hpeer]
  · simp only [localLayer, hc, ↓reduceDIte]

private theorem stage_locality (v : Fin (2^d)) (f g : ∀ s : Stage (h+d), Sends h d s α)
    (hsend : ∀ s hc, f s hc v = g s hc v)
    (hpeer : ∀ s hc, f s hc (sourceSite s hc v) = g s hc (sourceSite s hc v))
    (ss : List (Stage (h+d))) (hn : ss.Nodup) (input : Wires h α) :
    let fs := fieldsOfStages ss hn (fun s _ ↦ f s)
    let gs := fieldsOfStages ss hn (fun s _ ↦ g s)
    (checks v ss fs input ↔ checks v ss gs input) ∧ replay v ss fs input = replay v ss gs input := by
  induction ss generalizing input with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons s ss ih =>
    let hn' := (List.nodup_cons.mp hn).2
    let fs := fieldsOfStages ss hn' (fun t _ ↦ f t)
    let gs := fieldsOfStages ss hn' (fun t _ ↦ g t)
    have heq := localLayer_congr s v (hpeer s) input
    have htail := ih hn' (localLayer s (g s) v input)
    change ((∀ hc, f s hc v = input) ∧ checks v ss fs (localLayer s (f s) v input) ↔
      (∀ hc, g s hc v = input) ∧ checks v ss gs (localLayer s (g s) v input)) ∧
      replay v ss fs (localLayer s (f s) v input) = replay v ss gs (localLayer s (g s) v input)
    rw [heq]
    exact ⟨and_congr (forall_congr' fun hc ↦ by rw [hsend s hc]) htail.1, htail.2⟩

/-- Fixing the two incident blocks of each physical layer fixes both the
processor's comparison checks and its final block. -/
theorem physical_sort_locality (v : Fin (2^d)) {f g : RAMLayout.Layer d → Fin (2^d) → Wires h α}
    (hs : ∀ l, f l v = g l v ∧ f l (l.partner v) = g l (l.partner v)) (input : Wires h α) :
    let ss := phases (h+d) (h+d) le_rfl
    let fs := physicalFieldsEquiv h d α f
    let gs := physicalFieldsEquiv h d α g
    (checks v ss fs input ↔ checks v ss gs input) ∧ replay v ss fs input = replay v ss gs input := by
  let l := fun (s : Stage (h+d)) (hc : h ≤ s.stride) ↦ (crossStageEquiv h d).symm ⟨s, hc⟩
  exact stage_locality v (fun s hc ↦ f (l s hc)) (fun s hc ↦ g (l s hc))
    (fun s hc ↦ (hs (l s hc)).1)
    (fun s hc ↦ by rw [sourceSite_eq_physical]; exact (hs (l s hc)).2)
    _ (phases_nodup le_rfl) input

end RAMSort

namespace BurstRAM

open RAMMemory RAMSort

variable {w d e : ℕ} {C : Type*}

/-- Two message assignments give the same fields at a site. Each existing
successor edge is named by its sender. The first and last missing edges
therefore require no equality. -/
structure Messages.AgreeAt (m n : Messages d e w) (v : Fin (2^d)) : Prop where
  successor : ∀ j : Fin (2^d-1), j.val = v.val ∨ j.val + 1 = v.val →
    m.chain j = n.chain j ∧ m.memory.lastRecords j = n.memory.lastRecords j
  sorting : ∀ l, m.memory.sortSends l v = n.memory.sortSends l v ∧
    m.memory.sortSends l (l.partner v) = n.memory.sortSends l (l.partner v)

private theorem Messages.AgreeAt.cuts {m n : Messages d e w} {v : Fin (2^d)}
    (hm : m.AgreeAt n v) (initial : Word w) :
    inputCut ⟨0, some initial⟩ m.chain v = inputCut ⟨0, some initial⟩ n.chain v ∧
      outputCut m.chain v = outputCut n.chain v := by
  constructor
  · unfold inputCut
    split
    · rfl
    · exact (hm.successor _ (.inr (by change v.val - 1 + 1 = v.val; omega))).1
  · unfold outputCut
    split
    · exact congrArg some (hm.successor _ (.inl rfl)).1
    · rfl

private theorem Messages.AgreeAt.boundaries {m n : Messages d e w} {v : Fin (2^d)}
    (hm : m.AgreeAt n v) :
    RAMBoundary.receive m.memory.lastRecords v = RAMBoundary.receive n.memory.lastRecords v ∧
      RAMBoundary.outgoing m.memory.lastRecords v = RAMBoundary.outgoing n.memory.lastRecords v := by
  constructor
  · rcases v with ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i => exact (hm.successor ⟨i, by omega⟩ (.inr rfl)).2
  · unfold RAMBoundary.outgoing
    split
    · exact (hm.successor _ (.inl rfl)).2
    · rfl

private theorem memoryAt_congr {m n : Messages d e w} {v : Fin (2^d)} (hm : m.AgreeAt n v)
    (input : Wires (2+e) (OrderedSlot (Word w))) : MemoryAt m.memory v input ↔ MemoryAt n.memory v input := by
  have h := physical_sort_locality v hm.sorting input
  have hout : outputAt m.memory v input = outputAt n.memory v input :=
    funext fun i ↦ congrArg (fun f : Wires (2+e) (OrderedSlot (Word w)) ↦ (f i).record) h.2
  unfold MemoryAt
  apply and_congr h.1
  rw [hout]
  simp only [RAMBoundary.checkAt, hm.boundaries.1, hm.boundaries.2]

/-- The local path predicate for any candidate reports, including rejecting
candidates, depends only on the site's header word and incident fields. -/
theorem validator_congr (P : Program w C) (fuel : ℕ) (initial : Word w)
    {header header' : ℕ → Word w} {m n : Messages d e w} {v : Fin (2^d)}
    (hheader : header v = header' v) (hm : m.AgreeAt n v) (rs : List (Report w)) :
    Validator P fuel initial header m v rs ↔ Validator P fuel initial header' n v rs := by
  have hrecords (start : ℕ) : localRecords header e v.val start rs = localRecords header' e v.val start rs := by
    funext j
    simp only [localRecords, siteRecordBlock, initRecord, hheader]
  obtain ⟨hin, hout⟩ := hm.cuts initial
  simp only [Validator]
  rw [hin, hout, hrecords]
  exact and_congr_right' (memoryAt_congr hm _)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMValidatorRecords
section


/-!
# Materializing the site's initial sorting block

The site reserves space for four slots per unit of bucket capacity and writes
its header and probe records there in chronological order. Every event is
visited once. The write pointer supplies the probe count of a completed call.
Unwritten slots read as padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

variable {w : ℕ}

abbrev Buffer (w : ℕ) := Array (Record (Word w))

/-- Append five words on a probe, leaving private instructions and choices out
of the sorting block. The work includes the event test and loop control. -/
def appendEvents (start : ℕ) : ℕ → List (Event w) → Buffer w → Buffer w × ℕ
  | _, [], buf => (buf, 1)
  | j, .read a x :: es, buf =>
    let next := appendEvents start (j + 1) es (buf.push ⟨.read, a.val, x, start, j⟩)
    (next.1, 12 + next.2)
  | j, .write a x :: es, buf =>
    let next := appendEvents start (j + 1) es (buf.push ⟨.write, a.val, x, start, j⟩)
    (next.1, 12 + next.2)
  | j, _ :: es, buf =>
    let next := appendEvents start j es buf
    (next.1, 4 + next.2)

private theorem appendEvents_data (start j : ℕ) (es : List (Event w)) (buf : Buffer w) :
    (appendEvents start j es buf).1.toList = buf.toList ++ eventRecords start j es := by
  induction es generalizing j buf with
  | nil => simp [appendEvents, eventRecords]
  | cons e es ih => cases e <;> simp [appendEvents, eventRecords, ih, List.append_assoc]

private theorem appendEvents_work (start j : ℕ) (es : List (Event w)) (buf : Buffer w) :
    (appendEvents start j es buf).2 ≤ 12 * es.length + 1 := by
  induction es generalizing j buf with
  | nil => simp [appendEvents]
  | cons e es ih =>
    cases e <;> simp only [appendEvents, List.length_cons, Nat.mul_add] <;>
      apply le_trans (Nat.add_le_add_left (ih _ _) _) <;> omega

def appendCalls : ℕ → List (Report w) → Buffer w → Buffer w × ℕ
  | _, [], buf => (buf, 1)
  | start, r :: rs, buf =>
    let step := appendEvents start 0 r.events buf
    let next := appendCalls (start + (1 + (step.1.size - buf.size))) rs step.1
    (next.1, 8 + step.2 + next.2)

private theorem appendCalls_data (start : ℕ) (rs : List (Report w)) (buf : Buffer w) :
    (appendCalls start rs buf).1.toList = buf.toList ++ probeRecords start rs := by
  induction rs generalizing start buf with
  | nil => simp [appendCalls, probeRecords]
  | cons r rs ih =>
    have h := congrArg List.length (appendEvents_data start 0 r.events buf)
    simp only [Array.length_toList, List.length_append, length_eventRecords] at h
    simp [appendCalls, ih, appendEvents_data, h, Report.probes, probeRecords, List.append_assoc]

private theorem appendCalls_work (start fuel : ℕ) (rs : List (Report w)) (buf : Buffer w)
    (hs : ∀ r ∈ rs, r.events.length < fuel) :
    (appendCalls start rs buf).2 ≤ rs.length * (12 * fuel + 9) + 1 := by
  induction rs generalizing start buf with
  | nil => simp [appendCalls]
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at hs
    have he := appendEvents_work start 0 r.events buf
    simp only [appendCalls, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hr := ih (start + (1 + ((appendEvents start 0 r.events buf).1.size - buf.size)))
      (appendEvents start 0 r.events buf).1 hs.2
    omega

/-- The array view uses a single constant-time indexed lookup. Missing slots
have the same zero-padding meaning as the full length-`4H` representation. -/
def recordBuffer (e v : ℕ) (header : Word w) (start : ℕ) (rs : List (Report w)) :
    Wires (2 + e) (OrderedSlot (Word w)) × ℕ :=
  let init := (Array.emptyWithCapacity (4 * 2 ^ e)).push (initRecord (fun _ => header) v)
  let result := appendCalls start rs init
  (fun j => ⟨result.1[j.val]?⟩, 16 + result.2)

private theorem get_padded {α : Type*} (l : List α) (k j : ℕ) :
    (l.map some ++ List.replicate k none)[j]?.getD none = l[j]? := by
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map,
      List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hj),
      List.getElem?_eq_none (Nat.le_of_not_gt hj)]
    by_cases hk : j - l.length < k <;> simp [hk]

theorem recordBuffer_data (e v : ℕ) (header : ℕ → Word w) (start : ℕ) (rs : List (Report w)) :
    (recordBuffer e v (header v) start rs).1 = localRecords header e v start rs := by
  funext j
  apply congrArg OrderedSlot.mk
  unfold siteRecordBlock
  rw [← Array.getElem?_toList, appendCalls_data, get_padded]
  rfl

/-- On all report lists returned by the site, the single-pass collection takes
at most a constant number of word operations per simulated instruction. -/
theorem recordBuffer_work {C : Type*} {P : Program w C} {fuel S e v : ℕ}
    {input : Cut w} {rs : List (Report w)} (header : Word w)
    (hs : SiteRun P fuel S (2 ^ e) v input rs) :
    (recordBuffer e v header input.cost rs).2 ≤ 17 + (2 * 2 ^ e) * (12 * fuel + 9) := by
  obtain ⟨hl, he⟩ := boundedReports_of_localSegment hs.calls (hs.cost_lt (Nat.two_pow_pos e)).le
  have h := appendCalls_work input.cost fuel rs
    ((Array.emptyWithCapacity (4 * 2 ^ e)).push (initRecord (fun _ => header) v)) he
  have hr := Nat.mul_le_mul_right (12 * fuel + 9) hl
  dsimp only [recordBuffer]
  omega

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMBitLocality
section


/-!
# The incident-bit input of a single RAM validator

A site's predicate depends only on its own header and its incident vector of
the width in equation (10.1). Equality of two such vectors gives equality of
the adjacent successor messages and both messages of every incident sorting
exchange. This applies to malformed assignments as well as accepted ones.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMLayout RAMSerialization

variable {d e w : ℕ} {C : Type*}

/-- One site's physical bit vector in the contiguous layout of equation (10.1). -/
def incidentBits (bits : RawAssignment d e w) (v : Fin (2 ^ d)) : Fin (width d (2 ^ e) w) → Bool :=
  RAMLayout.incidentBits (sendArraysEquiv d (2 ^ e) w bits) v

@[simp] theorem incidentBits_at (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (p : Slot d (2 ^ e) w) :
    incidentBits bits v (offset d (2 ^ e) w p) =
      (incidentEquiv d (2 ^ e) w (sendArraysEquiv d (2 ^ e) w bits)).val (v, p) := by
  simp [incidentBits]

theorem incidentBits_sort_send (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (l : Layer d)
    (j : Fin (blockBits (2 ^ e) w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inr (l, 0, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).2 l v j := by
  rw [incidentBits_at]
  exact incident_send _ (.inr (l, v, j))

theorem incidentBits_sort_receive (bits : RawAssignment d e w) (v : Fin (2 ^ d)) (l : Layer d)
    (j : Fin (blockBits (2 ^ e) w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inr (l, 1, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).2 l (l.partner v) j := by
  rw [incidentBits_at, incident_receive_sort]

theorem incidentBits_successor_send (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (hv : v.val + 1 < 2 ^ d) (j : Fin (8 * w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inl (0, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).1 ⟨v.val, by omega⟩ j := by
  rw [incidentBits_at]
  exact incident_send _ (.inl (⟨v.val, by omega⟩, j))

theorem incidentBits_successor_receive (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (hv : 0 < v.val) (j : Fin (8 * w)) :
    incidentBits bits v (offset d (2 ^ e) w (.inl (1, j))) =
      (sendArraysEquiv d (2 ^ e) w bits).1 ⟨v.val - 1, by have := v.isLt; omega⟩ j := by
  rw [incidentBits_at, incident_receive_successor _ v hv j]

theorem incidentBits_clamped (bits : RawAssignment d e w) (v : Fin (2 ^ d))
    (p : Slot d (2 ^ e) w) (h : peer v p = none) :
    incidentBits bits v (offset d (2 ^ e) w p) = false := by
  rw [incidentBits_at]
  exact incident_clamp _ _ h

/-- Equality of all of the physical sender arrays consulted at a single site. -/
private structure AgreeAt (a b : SendArrays d (2 ^ e) w) (v : Fin (2 ^ d)) : Prop where
  successor : ∀ j : Fin (2 ^ d - 1), j.val = v.val ∨ j.val + 1 = v.val → a.1 j = b.1 j
  sorting : ∀ l, a.2 l v = b.2 l v ∧ a.2 l (l.partner v) = b.2 l (l.partner v)

private theorem agree_of_incident {a b : RawAssignment d e w} {v : Fin (2 ^ d)}
    (h : incidentBits a v = incidentBits b v) :
    AgreeAt (sendArraysEquiv d (2 ^ e) w a) (sendArraysEquiv d (2 ^ e) w b) v := by
  constructor
  · intro j hj
    funext i
    obtain he | he := hj
    · have hs : v.val + 1 < 2 ^ d := by have := j.isLt; omega
      have heq := congrFun h (offset d (2 ^ e) w (.inl (0, i)))
      simpa only [incidentBits_successor_send _ v hs, ← he] using heq
    · have hv : 0 < v.val := by omega
      have heq := congrFun h (offset d (2 ^ e) w (.inl (1, i)))
      have hij : v.val - 1 = j.val := by omega
      simpa only [incidentBits_successor_receive _ v hv, hij] using heq
  · intro l
    constructor
    · funext i
      simpa only [incidentBits_sort_send] using congrFun h (offset d (2 ^ e) w (.inr (l, 0, i)))
    · funext i
      simpa only [incidentBits_sort_receive] using congrFun h (offset d (2 ^ e) w (.inr (l, 1, i)))

private theorem AgreeAt.parsed {a b : SendArrays d (2 ^ e) w} {v : Fin (2 ^ d)} (hab : AgreeAt a b v)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    (unpackMessages (parseMessages hw hc a)).AgreeAt (unpackMessages (parseMessages hw hc b)) v := by
  constructor
  · intro j hj
    simp [unpackMessages, parseMessages, hab.successor j hj]
  · intro l
    simp [unpackMessages, parseMessages, (hab.sorting l).1, (hab.sorting l).2]

private theorem AgreeAt.formats {a b : SendArrays d (2 ^ e) w} {v : Fin (2 ^ d)} (hab : AgreeAt a b v)
    (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w) :
    (OutgoingOK hw hc a v ↔ OutgoingOK hw hc b v) ∧ (IncomingOK hw hc a v ↔ IncomingOK hw hc b v) := by
  constructor
  · unfold OutgoingOK
    apply and_congr
    · split
      · simp [messageBits, parseMessages, hab.successor ⟨v.val, by omega⟩ (.inl rfl)]
      · rfl
    · apply forall_congr'
      intro l
      simp [messageBits, parseMessages, (hab.sorting l).1]
  · unfold IncomingOK
    apply and_congr
    · split
      · have he : v.val - 1 + 1 = v.val := by omega
        simp [messageBits, parseMessages, hab.successor ⟨v.val - 1, by have := v.isLt; omega⟩ (.inr he)]
      · rfl
    · apply forall_congr'
      intro l
      simp [messageBits, parseMessages, (hab.sorting l).2]

/-- A site's validator is a function of its own header and incident bit vector.
Both the canonicality test and the call/sort checks satisfy this locality. -/
theorem bitValidator_congr (P : Program w C) (fuel : ℕ) (initial : Word w)
    {header header' : ℕ → Word w} (hw : 2 ≤ w) (hc : 2 ^ d * 2 ^ e < 2 ^ w)
    {a b : RawAssignment d e w} {v : Fin (2 ^ d)} (hh : header v = header' v)
    (hi : incidentBits a v = incidentBits b v) (rs : List (Report w)) :
    BitValidator P fuel initial header hw hc a v rs ↔ BitValidator P fuel initial header' hw hc b v rs := by
  have ha := agree_of_incident hi
  have hf := ha.formats hw hc
  exact and_congr (and_congr hf.1 hf.2) (validator_congr _ _ _ hh (ha.parsed hw hc) rs)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0128x3
section


-- SOURCE OAI.Computability.VPVNP.RAMSiteInput
section
/-!
# Input string of a live or primed site

Section 9.2 uses a literal self-delimiting program prefix, the site's address,
four header bits, its incident communication bits, and zeros. The full string
is an input to the coefficient machine. The prescribed header word and address
are recovered from exactly the fields that appear on its input tape.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM.ProcessorInput

open RAMLayout RAMSerialization

variable {d H w n : ℕ}

/-- Four header bits for a site, in the order group index, advice, incoming cut, and outgoing
cut. -/
abbrev Header := Fin 4 → Bool

/-- The four header bits are group index, advice, incoming cut, outgoing cut. -/
def header (index advice incoming outgoing : Bool) : Header := ![index, advice, incoming, outgoing]

/-- The low four bits of the site's initialized word hold its header. -/
def headerWord (_hw : 4 ≤ w) (hdr : Header) : Word w :=
  (RAMSerialization.wordBits w).symm fun i => if h : i.val < 4 then hdr ⟨i.val, h⟩ else false

theorem headerWord_bit (hw : 4 ≤ w) (hdr : Header) (j : Fin 4) :
    RAMSerialization.wordBits w (headerWord hw hdr) (j.castLE hw) = hdr j := by
  simp [headerWord]

theorem headerWord_padding (hw : 4 ≤ w) (hdr : Header) (j : Fin w) (hj : 4 ≤ j.val) :
    RAMSerialization.wordBits w (headerWord hw hdr) j = false := by simp [headerWord, Nat.not_lt.mpr hj]

/-- Address, literal index/advice and cut bits, and incident communication fields. -/
def payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) : List Bool :=
  List.ofFn (RAMSerialization.wordBits d v) ++ List.ofFn hdr ++ List.ofFn inc

@[simp] theorem length_payload (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) :
    (payload v hdr inc).length = d + 4 + width d H w := by simp only [payload, List.length_append, List.length_ofFn]

/-- The self-delimiting program prefix, site address, four header bits, and all incident
communication bits fit within the input length. -/
abbrev Fits (program : UniversalMachine.Program) (n d H w : ℕ) :=
  (UniversalMachine.programPrefix program).length + (d + 4 + width d H w) ≤ n

/-- Construct the site’s literal input by concatenating the program prefix, address, header,
and incident bits, then filling the available suffix with zeros. -/
def tape (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) : List Bool :=
  let used := (UniversalMachine.programPrefix program).length + (d + 4 + width d H w)
  UniversalMachine.programPrefix program ++ (payload v hdr inc ++ List.replicate (n-used) false)

theorem length_tape (p : UniversalMachine.Program) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    (tape p n v hdr inc).length = n := by
  simp only [tape, List.length_append, length_payload, List.length_replicate]
  unfold Fits at hf
  omega

/-- Index the fitted site input tape by its n positions to obtain a Boolean coefficient input. -/
def encode (program : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits program n d H w) : Fin n → Bool :=
  fun j => (tape program n v hdr inc)[j.val]'(by rw [length_tape _ _ _ _ hf]; exact j.isLt)

@[simp] theorem ofFn_encode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    List.ofFn (encode p n v hdr inc hf) = tape p n v hdr inc := by
  apply List.ext_getElem
  · rw [List.length_ofFn, length_tape _ _ _ _ hf]
  · intro i _ _
    simp [encode]

/-- The first field really is the self-delimiting prefix accepted by the
universal coefficient machine, independently of all other sites' choices. -/
theorem decode (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    UniversalMachine.decode (List.ofFn (encode p n v hdr inc hf)) = some p := by
  rw [ofFn_encode, tape, UniversalMachine.decode_programPrefix]

theorem coefficient (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) (hf : Fits p n d H w) :
    acceptingCount (encode p n v hdr inc hf) =
      UniversalMachine.paths p (n^clockExponent) (UniversalMachine.initial p (tape p n v hdr inc)) := by
  dsimp only [acceptingCount]
  rw [decode, ofFn_encode]

/-- The exact suffix after the literal prefix, including zero padding. -/
theorem drop_prefix (p : UniversalMachine.Program) (n : ℕ) (v : Fin (2^d)) (hdr : Header)
    (inc : Fin (width d H w) → Bool) :
    (tape p n v hdr inc).drop (UniversalMachine.programPrefix p).length =
      payload v hdr inc ++ List.replicate (n - ((UniversalMachine.programPrefix p).length +
        (d + 4 + width d H w))) false := by simp [tape]

/-- Every designated address, header, and communication bit can be read
directly at its own offset. -/
theorem payload_address (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin d) : (payload v hdr inc)[i.val]? = some (RAMSerialization.wordBits d v i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_header (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin 4) : (payload v hdr inc)[d+i.val]? = some (hdr i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt)]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

theorem payload_incident (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool)
    (i : Fin (width d H w)) : (payload v hdr inc)[d+4+i.val]? = some (inc i) := by
  simp only [payload, List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    show d+4+i.val-d = 4+i.val by omega]
  rw [List.getElem?_append_right (by simp only [List.length_ofFn]; omega), List.length_ofFn,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn]

end BurstRAM.ProcessorInput

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSiteBounds
section
/-!
# Processor strings and counters at large lengths

The logarithmic address and quartic word width can be fixed before selecting
a successful circuit length. The shared messages fit in the processor input
under the live bucket's strictly sublinear growth. The same word width holds
every counter bounded by a fixed polynomial in the input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter RAMLayout

theorem polynomial_lt_wordModulus {n r a : ℕ} (hn : 0 < n) (hr : n.log2 ≤ r) (ha : a ≤ r+1) :
    n^a < 2^((r+10)^4) := by
  have h := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)
  have he : (n.log2+1)*a < (r+10)^4 := by
    have hle := Nat.mul_le_mul (Nat.succ_le_succ hr) ha
    have hsq : (r+1)^2 < (r+10)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    have hsq' : (r+1)*(r+1) < (r+10)^2 := by simpa only [pow_two] using hsq
    exact lt_of_le_of_lt hle (hsq'.trans_le
      (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))
  exact (Nat.pow_le_pow_left h.le a).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) he)

/-- Any fixed power eventually fits a word, uniformly in all address
widths at least `log₂ n`. -/
theorem eventually_polynomial_lt_wordModulus (a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r, n.log2 ≤ r → n^a < 2^((r+10)^4) := by
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  intro r hr
  apply polynomial_lt_wordModulus hn0 hr
  have := (Nat.le_log2 hn0.ne').mpr hn
  omega

/-- Any fixed log-polynomial factor fits inside an arbitrarily small
positive power. This handles the overhead from words, stages and field tags. -/
theorem eventually_polylog_le_rpow (A k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((A * (n.log2+1)^k : ℕ) : ℝ) ≤ (n : ℝ)^δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm' : 0 < (m : ℝ) := lt_trans (inv_pos.mpr hδ) hm
  have hmd : 1 < δ * m := by
    have := mul_lt_mul_of_pos_left hm hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at this
  filter_upwards [eventually_polylog_le (A^m) (k*m), eventually_ge_atTop 1] with n hp hn
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((A * (n.log2 + 1)^k : ℕ) : ℝ)^m)
    (show ((A * (n.log2+1)^k : ℕ) : ℝ)^m ≤ n from by
      exact_mod_cast (show (A * (n.log2+1)^k)^m ≤ n from by simpa [mul_pow, ← pow_mul] using hp))
    (inv_nonneg.mpr hm'.le)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    ((A * (n.log2+1)^k : ℕ) : ℝ) = (((A * (n.log2+1)^k : ℕ) : ℝ)^m)^((m:ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm'.ne', Real.rpow_one]
    _ ≤ _ := h
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' ((inv_le_iff_one_le_mul₀ hm').mpr
      (by simpa [mul_comm] using hmd.le))

/-- A whole site uses only a fixed log-polynomial overhead per bucket
entry. Here `L` is the program-prefix length. -/
private theorem site_length_bound (L B d H t : ℕ) (ht : 1 ≤ t) (hH : 1 ≤ H) (hd : d ≤ B*t) :
    L + (d+4+width d H ((d+10)^4)) ≤
      (L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2) * H * t^6 := by
  have hl : 1 ≤ H * t^6 := Nat.mul_pos hH (Nat.pow_pos ht)
  have ht6 : t ≤ H*t^6 :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hH)
  have hs : d+10 ≤ (B+10)*t := by rw [Nat.add_mul]; omega
  have h1 : d+1 ≤ (B+1)*t := by rw [Nat.add_mul]; omega
  have hw : (d+10)^4 ≤ (B+10)^4 * t^4 := by simpa [mul_pow] using Nat.pow_le_pow_left hs 4
  have h4 : t^4 ≤ H*t^6 := (Nat.pow_le_pow_right ht (by decide : 4 ≤ 6)).trans
    (Nat.le_mul_of_pos_left _ hH)
  have hch : (d+1).choose 2 ≤ (B+1)^2 * t^2 := by
    rw [Nat.choose_two_right, ← mul_pow, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul h1 (by omega))
  have hd' := hd.trans (Nat.mul_le_mul_left B ht6)
  have hw' := hw.trans (Nat.mul_le_mul_left _ h4)
  rw [width_eq]
  calc
    _ ≤ L*(H*t^6) + (B*(H*t^6)+4*(H*t^6) +
      (16*((B+10)^4*(H*t^6)) + 40*H*((B+10)^4*t^4)*((B+1)^2*t^2))) := by
        gcongr
        · exact Nat.le_mul_of_pos_right _ hl
        · exact Nat.le_mul_of_pos_right _ hl
    _ = _ := by ring

/-- Section 10's live processor layout fits all its fields in `n` input
bits, for any fixed `δ > 0`, prefix, and logarithmic address multiplier. -/
theorem eventually_processorInputFits (p : UniversalMachine.Program) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ d e : ℕ, d ≤ B * (n.log2+1) →
      (2:ℝ)^e ≤ 2*(n:ℝ)^(1-δ) → ProcessorInput.Fits p n d (2^e) ((d+10)^4) := by
  let L := (UniversalMachine.programPrefix p).length
  let K := L+B+4 + 16*(B+10)^4 + 40*(B+10)^4*(B+1)^2
  filter_upwards [eventually_polylog_le_rpow (2*K) 6 hδ, eventually_ge_atTop 1] with n hpoly hn
  intro d e hd hH
  have hlen := site_length_bound L B d (2^e) (n.log2+1) (by omega) (Nat.two_pow_pos e) hd
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have htotal : ((K * 2^e * (n.log2+1)^6 : ℕ) : ℝ) ≤ n := by
    push_cast
    calc
      _ ≤ (K : ℝ)*(2*n^(1-δ))*(n.log2+1)^6 := by gcongr
      _ = (((2*K)*(n.log2+1)^6 : ℕ) : ℝ) * (n:ℝ)^(1-δ) := by push_cast; ring
      _ ≤ n^δ * (n:ℝ)^(1-δ) := mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = n := by rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
  exact hlen.trans (by exact_mod_cast htotal)

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInput
section
/-!
# Uniform finite-stack parsing of the physical site tape

After the public field lengths are available as unary scratch counters, the
control copies the self-delimiting prefix, the site address, its four header
bits and the whole incident vector, then consumes the zero padding. The control
and its register set are fixed across all lengths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputReader

open BurstRAM ProcessorInput RAMLayout RAMSerialization UniversalMachine

def headerMarks :=
  let mark := Routine.push InputPort.count true
  ((mark.followedBy mark).followedBy mark).followedBy mark

private theorem headerMarks_runs (s : Stacks InputPort) :
    headerMarks.Runs 4 s (Function.update s .count (List.replicate 4 true ++ s .count)) := by
  let push := fun t : Stacks InputPort => Function.update t .count (true :: t .count)
  have one (t : Stacks InputPort) : (Routine.push .count true).Runs 1 t (push t) :=
    Routine.runs_push ..
  have h := (((one s).followedBy (one (push s))).followedBy (one (push (push s)))).followedBy
    (one (push (push (push s))))
  have he : push (push (push (push s))) = Function.update s .count (List.replicate 4 true ++ s .count) := by
    simp [push, Function.update_idem, List.replicate_succ]
  exact he ▸ h

/-- Sequential reader. The address and incident lengths are popped from their
own counters and the fixed four header marks are written by the control. -/
def parse := (((((prefixRoutine.followedBy (readField .address)).followedBy headerMarks).followedBy
  (readField .header)).followedBy (readField .incident)).followedBy padding)

/-- Bank after parsing, with the prefix, address, header, and incident bits on separate stacks
and the measured size preserved. -/
def result (s : Stacks InputPort) (pref addr hdr inc : List Bool) : Stacks InputPort
  | .input | .tmp | .count | .addressCount | .incidentCount => []
  | .prefix => pref
  | .address => addr
  | .header => hdr
  | .incident => inc
  | .size => s .size

/-- Correct on all data-field values and all lengths of zero padding. Unused
scratch data are cleared, while the full literal prefix is saved in order. -/
theorem parse_runs (s : Stacks InputPort) (table addr hdr inc : List Bool) (z : ℕ)
    (hlen : hdr.length = 4)
    (hin : s .input = (unary table.length ++ table) ++ (addr ++ hdr ++ inc ++ List.replicate z false))
    (ht : s .tmp = []) (hc : s .count = []) (hp : s .prefix = [])
    (ha : s .address = []) (hh : s .header = []) (hi : s .incident = [])
    (hac : s .addressCount = List.replicate addr.length true)
    (hic : s .incidentCount = List.replicate inc.length true) :
    parse.Runs (10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17) s
      (result s (unary table.length ++ table) addr hdr inc) := by
  let pref := unary table.length ++ table
  let pad := List.replicate z false
  let u := Function.update (Function.update s .input (addr ++ hdr ++ inc ++ pad)) .prefix pref
  let a := fieldResult u .address addr (hdr ++ inc ++ pad)
  let m := Function.update a .count (List.replicate 4 true ++ a .count)
  let b := fieldResult m .header hdr (inc ++ pad)
  let c := fieldResult b .incident inc pad
  have h₁ := prefixRoutine_runs s table (addr ++ hdr ++ inc ++ pad) hin ht hc hp
  change prefixRoutine.Runs _ s u at h₁
  have h₂ : (readField .address).Runs _ u a := readField_runs u .address addr (hdr ++ inc ++ pad)
    (by simp [u, List.append_assoc]) (by simpa [u, Field.counter] using hac) (by simpa [u] using ht)
  have h₃ := headerMarks_runs a
  change headerMarks.Runs 4 a m at h₃
  have h₄ : (readField .header).Runs _ m b := readField_runs m .header hdr (inc ++ pad)
    (by simp [m, a, fieldResult, Field.counter, Field.output, List.append_assoc])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, hc, hlen])
    (by simp [m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₅ : (readField .incident).Runs _ b c := readField_runs b .incident inc pad
    (by simp [b, fieldResult, Field.counter, Field.output])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, hic])
    (by simp [b, m, a, u, fieldResult, Field.counter, Field.output, ht])
  have h₆ := padding_runs c z (by simp [c, fieldResult, Field.counter, Field.output, pad])
  have he : Function.update c .input [] = result s pref addr hdr inc := by
    funext j
    cases j <;> simp [c, b, m, a, u, fieldResult, Field.counter, Field.output, result, ha, hh, hi, ht]
  rw [he] at h₆
  have run := ((((h₁.followedBy h₂).followedBy h₃).followedBy h₄).followedBy h₅).followedBy h₆
  exact (show 10*table.length+6 + (5*addr.length+2) + 4 + (5*hdr.length+2) + (5*inc.length+2) +
    (2*z+1) = 10*table.length + 5*addr.length + 5*hdr.length + 5*inc.length + 2*z + 17 by omega) ▸ run

/-- The local parser begins with its entire tape at the input head. The size
and field counts can have been produced by previous routines on these stacks. -/
def prepared (raw : List Bool) (d width : ℕ) (size : List Bool) : Stacks InputPort
  | .input => raw
  | .addressCount => List.replicate d true
  | .incidentCount => List.replicate width true
  | .size => size
  | _ => []

/-- A linear stack-instruction bound for parsing the literal physical tape.
The successful run exposes the exact incident vector used by the word machine. -/
theorem parse_processorTape {d H w : ℕ} (program : UniversalMachine.Program) (n : ℕ)
    (v : Fin (2^d)) (hdr : Header) (inc : Fin (width d H w) → Bool) (size : List Bool)
    (hfit : Fits program n d H w) :
    let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
    ∃ t ≤ 5*n+17, parse.Runs t s (result s (programPrefix program)
      (List.ofFn (RAMSerialization.wordBits d v)) (List.ofFn hdr) (List.ofFn inc)) := by
  let s := prepared (ProcessorInput.tape program n v hdr inc) d (width d H w) size
  let t := tableBits program
  let a := List.ofFn (RAMSerialization.wordBits d v)
  let h := List.ofFn hdr
  let c := List.ofFn inc
  let z := n - ((programPrefix program).length + (d+4+width d H w))
  have run := parse_runs s t a h c z (List.length_ofFn)
    (by simp only [s, prepared, ProcessorInput.tape, ProcessorInput.payload, programPrefix, t, a, h, c, z,
      List.append_assoc]) rfl rfl rfl rfl rfl rfl (by simp [s, prepared, a]) (by simp [s, prepared, c])
  refine ⟨_, ?_, run⟩
  have hpre : (programPrefix program).length = 2*t.length+1 := by
    simp [programPrefix, unary, t]; omega
  have hf : (programPrefix program).length + (d+4+width d H w) ≤ n := hfit
  dsimp only [a, h, c, z]
  simp only [List.length_ofFn]
  omega

end RAMTape.InputReader

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTapeSiteSizes
section


/-!
# Preparing the word width and sorting block length after parsing

The validator retains the public address count `d` and bucket size `H`. The
following fixed pass gives the successor reader its word width and the sorter
its block length. The input and the two output counts occupy distinct stacks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputWidth

open Tally

def blockProgram : Tally.Program Port :=
  let add := Tally.Program.copy Port.bucket Port.blocks Port.tmp (by decide) (by decide) (by decide)
  add.seq <| add.seq <| add.seq <| add.seq <| (Tally.Program.clear .base).seq (Tally.Program.clear .square)

/-- Write the word width and the number of five-word sorting slots. -/
def siteSizeProgram : Tally.Program Port := wordProgram.seq blockProgram

/-- Prepared site-size tallies with word width `(d + 10)^4` and sorting block length `4*H`. -/
def siteSizes (d H : ℕ) : State Port
  | .word => (d+10)^4
  | .blocks => 4*H
  | p => initial d H p

theorem siteSizes_runs (d H : ℕ) : siteSizeProgram.code.Runs (siteSizeProgram.work (initial d H))
    (encode (initial d H)) (encode (siteSizes d H)) := by
  have he : siteSizeProgram.eval (initial d H) = siteSizes d H := by
    funext p
    cases p <;> simp (config := { decide := true }) [siteSizeProgram, blockProgram, wordProgram,
      initial, siteSizes] <;> ring
  apply he ▸ siteSizeProgram.spec (initial d H)
  simp (config := { decide := true }) [siteSizeProgram, blockProgram, wordProgram, initial]

theorem siteSizes_work_le (d H : ℕ) :
    siteSizeProgram.work (initial d H) ≤ 1000*(d+H+11)^7 := by
  have h₁ : wordProgram.work (initial d H) ≤ 917*(d+H+11)^7 := by
    exact (show _ ≤ program.work (initial d H) by rw [work_program]; omega).trans (work_le_seventh d H)
  have he : siteSizeProgram.work (initial d H) =
      wordProgram.work (initial d H) + (20*H + 10 + 2*(d+10) + 2*(d+10)^2) := by
    simp only [siteSizeProgram, Program.seq_work, Nat.add_left_cancel_iff]
    simp (config := { decide := true }) [blockProgram, wordProgram, initial]
    ring
  rw [he]
  let B := d+H+11
  have hpos : 0 < B := by dsimp [B]; omega
  have hsmall : d+10 ≤ B := by dsimp [B]; omega
  have hH : H ≤ B := by dsimp [B]; omega
  have hB : B ≤ B^7 := by simpa using Nat.pow_le_pow_right hpos (by decide : 1 ≤ 7)
  have hs : (d+10)^2 ≤ B^7 :=
    (Nat.pow_le_pow_left hsmall _).trans (Nat.pow_le_pow_right hpos (by decide))
  change wordProgram.work (initial d H) ≤ 917*B^7 at h₁
  change _ ≤ 1000*B^7
  omega

end RAMTape.InputWidth

end VPVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Computability.VPVNP.RAMTapeCoefficient
section


/-!
# Fixed bit-stack processors as literal coefficients of the integer family

The original raw input is already the contents of stack zero. The blank tail
of that tape supplies the separators of every unused stack. Consequently the
table reads its own prefix in exactly the same way as any subsequent bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine Turing BurstRAM

variable {k : ℕ} {Q : Type*} [Fintype Q]

/-- The concrete universal-machine program that simulates the indexed stack code. -/
noncomputable abbrev program (code : StackCode (Fin (k+1)) Q) (start : Q) : UniversalMachine.Program :=
  compile (.ready start) (rows code)

/-- Put the input word on the first stack and initialize the others to empty. -/
def inputStacks (input : Word) : Stacks (Fin (k+1)) := Fin.cons input (fun _ => [])

private theorem empty_fields (n : ℕ) : fields (List.replicate n []) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem packed_input (input : Word) :
    packed (inputStacks (k := k) input) = input.map bit ++ List.replicate (k+1) 0 := by
  simp [packed, inputStacks, List.ofFn_succ, empty_fields, List.replicate_succ]

theorem physical_initial (code : StackCode (Fin (k+1)) Q) (start : Q) (input : Word) :
    initial (program code start) input = running (.ready start) (.ready start)
      (tapeList (packed (inputStacks (k := k) input))) (tapeList []) := by
  rw [initial_eq_running, packed_input]
  have he : ListBlank.mk (input.map bit ++ List.replicate (k+1) 0) = ListBlank.mk (input.map bit) :=
    Quotient.sound (Or.inr ⟨k+1, rfl⟩)
  exact congrArg (fun r => running (Phase.ready (k := k+1) start) (.ready start) (Tape.mk' (ListBlank.mk []) r) (tapeList [])) he.symm

theorem input_count (code : StackCode (Fin (k+1)) Q) (start : Q) (input : Word) (T ticks : ℕ)
    (stops : StopsWithin code T start (inputStacks input))
    (clock : T * (6 * (input.length + (k+1) + T) + 4) ≤ ticks) :
    paths (program code start) ticks (initial (program code start) input) =
      stackPaths code T start (inputStacks input) := by
  rw [physical_initial]
  apply physical_eq code start T start _ _ ticks stops _ clock
  simp [packed_input]

/-- The same prefix serves every length and every payload that fits the
clock. All branch counts include the literal table's prefix in the input. -/
theorem prefix_count (code : StackCode (Fin (k+1)) Q) (start : Q) (payload : Word) (T : ℕ)
    (stops : StopsWithin code T start (inputStacks (programPrefix (program code start) ++ payload)))
    (clock : let n := (programPrefix (program code start)).length + payload.length
      T * (6 * (n + (k+1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount ((programPrefix (program code start) ++ payload).get) =
      stackPaths code T start (inputStacks (programPrefix (program code start) ++ payload)) := by
  simp only [acceptingCount, List.ofFn_get, decode_programPrefix]
  apply input_count _ _ _ _ _ stops
  simpa only [List.length_append] using clock

/-- The processor receives exactly its local fields and the shared prefix
under the length-`n` site encoding used by the contraction. -/
theorem site_count (code : StackCode (Fin (k+1)) Q) (start : Q) (n T : ℕ) {d H w : ℕ}
    (v : Fin (2^d)) (hdr : ProcessorInput.Header) (inc : Fin (RAMLayout.width d H w) → Bool)
    (fits : ProcessorInput.Fits (program code start) n d H w)
    (stops : StopsWithin code T start (inputStacks (ProcessorInput.tape (program code start) n v hdr inc)))
    (clock : T * (6 * (n + (k+1) + T) + 4) ≤ n^clockExponent) :
    acceptingCount (ProcessorInput.encode (program code start) n v hdr inc fits) =
      stackPaths code T start (inputStacks (ProcessorInput.tape (program code start) n v hdr inc)) := by
  rw [ProcessorInput.coefficient]
  apply input_count _ _ _ _ _ stops
  simpa only [ProcessorInput.length_tape _ _ _ _ fits] using clock

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end
