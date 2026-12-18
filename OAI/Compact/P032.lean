module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P025
public import Mathlib.Tactic.GCongr
public import OAI.Fused.B0022
public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Data.List.TakeDrop
public import OAI.Compact.P031
public import OAI.Compact.P024
public import OAI.Grouped.G004
public import OAI.Grouped.G005
public import OAI.Grouped.G002
public import OAI.Compact.P029
public import OAI.Compact.P011
public import OAI.Grouped.G006
public import OAI.Grouped.G007
public import OAI.Compact.P002
public import OAI.Compact.P004
public import OAI.Compact.P017

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0193x0
section


-- SOURCE OAI.Computability.BorderVNP.CellProfileCounts
section
/-!
# Prefix flags certify a histogram and the ranks on every routed cable

For each selector term the auxiliary rectangle records its count before each copy.
The final row certifies the advertised histogram, and the row at the source copy
gives its index on the compact cable. The selector and all lane bits stay fixed
when these auxiliary flags are guessed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- Private Boolean flags indexed by term, prefix length and candidate occurrence count. -/
abbrev Flags := ℕ → ℕ → ℕ → Bool

/-- Size of the allocated flag block. -/
def auxSize (copies terms : ℕ) := terms * ((copies+1)*(copies+1))

/-- Row-major origin for one term's private prefix table. -/
def termBase (base copies term : ℕ) := base + term * ((copies+1)*(copies+1))

/-- The labelled bit table viewed inside the physical value stack. -/
def bankFlags (bank : ℕ → Bool) (base copies : ℕ) : Flags := fun t i k =>
  bank (address (termBase base copies t) copies i k)

/-- Match sequence for a single label in the fixed selector word. -/
def selects (bank : ℕ → Bool) (s : Port) (w t i : ℕ) := decide (label bank s w i = t)

/-- Prefix flags count exactly the strict predecessors used in the manuscript's route. -/
theorem count_matches (bank : ℕ → Bool) (s : Port) (w t i : ℕ) :
    count (selects bank s w t) i = earlier bank s w t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count, ih]
    by_cases h : t = label bank s w i <;> simp [earlier, List.range_succ, selects, h, eq_comm]

/-- Initialization, transitions and final value for an advertised term count. -/
def CountCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w t advertised : ℕ)
    (flags : Flags) : Prop :=
  Valid copies copies (selects bank s w t) (flags t) ∧
    advertised ≤ copies ∧ flags t copies advertised = true

/-- A selected copy uses the unique active prefix-count flag to compare its
original and compact cable lanes. -/
def RouteCheck (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w terms : ℕ) (flags : Flags) (r : Route) : Prop :=
  r.term < terms ∧ ∀ i < copies, ∀ k ≤ copies, ∀ lane < r.lanes,
    label bank s w i = r.term → flags r.term i k = true →
      bank (r.original.atBit i lane) = bank (r.compact.atBit k lane)

/-- Denotation of the compiled checker, including its auxiliary flags. -/
def Accept (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) : Prop :=
  (∀ i < copies, label bank s w i < hist.length) ∧
  (∀ t : Fin hist.length, CountCheck bank copies s w t.val hist[t] flags) ∧
  ∀ r ∈ routes, RouteCheck bank copies s w hist.length flags r

/-- Every flag of a passing checker is the Boolean equality to the exact occurrence
rank. The remaining constraints are precisely the original sparse profile semantics. -/
theorem accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (flags : Flags) :
    Accept bank copies s w hist routes flags ↔
      profileValid bank copies s w hist routes ∧
      ∀ t < hist.length, ∀ i ≤ copies, ∀ k ≤ copies,
        flags t i k = decide (earlier bank s w t i = k) := by
  constructor
  · rintro ⟨hr,hc,hl⟩
    have correct (t : ℕ) (ht : t < hist.length) (i : ℕ) (hi : i ≤ copies) (k : ℕ) (hk : k ≤ copies) :
        flags t i k = decide (earlier bank s w t i = k) := by
      simpa only [count_matches] using (valid_iff copies copies _ _).mp (hc ⟨t,ht⟩).1 i hi k hk
    refine ⟨⟨hr,?_,?_⟩,correct⟩
    · intro t
      have hh := (hc t).2.2
      rw [correct _ t.isLt _ le_rfl _ (hc t).2.1, decide_eq_true_eq] at hh
      exact hh
    · intro r hm
      have h := hl r hm
      refine ⟨h.1,?_⟩
      intro i hi hm lane hl
      have hk : earlier bank s w r.term i ≤ copies :=
        (count_matches bank s w r.term i) ▸ (count_le _ i).trans hi.le
      exact h.2 i hi _ hk lane hl hm (by rw [correct _ h.1 _ hi.le _ hk]; simp)
  · rintro ⟨⟨hr,hc,hl⟩,correct⟩
    refine ⟨hr,?_,?_⟩
    · intro t
      have hk : hist[t] ≤ copies := by
        rw [← hc t, ← count_matches]; exact count_le _ _
      refine ⟨(valid_iff ..).mpr ?_, hk, ?_⟩
      · intro i hi k hk
        rw [count_matches]; exact correct _ t.isLt _ hi _ hk
      · rw [correct _ t.isLt _ le_rfl _ hk, hc t]; simp
    · intro r hm
      have h := hl r hm
      refine ⟨h.1, ?_⟩
      intro i hi k hk lane hLane hs hflag
      rw [correct _ h.1 _ hi.le _ hk,decide_eq_true_eq] at hflag
      rw [← hflag]
      exact h.2 _ hi hs _ hLane

/-- Zero-extended lookup of the finite private flag cube. -/
def get {terms copies : ℕ} (f : Fin terms → Fin (copies+1) → Fin (copies+1) → Bool) : Flags :=
  fun t i k => if ht : t < terms then getFlags (f ⟨t,ht⟩) i k else false

/-- A fixed data bank has exactly one satisfying choice of the private flags precisely
when the original profile is valid. Every finite flag position is forced. -/
theorem existsUnique_accept_iff (bank : ℕ → Bool) (copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) :
    (∃! f : Fin hist.length → Fin (copies+1) → Fin (copies+1) → Bool,
      Accept bank copies s w hist routes (get f)) ↔ profileValid bank copies s w hist routes := by
  constructor
  · rintro ⟨f,h,_⟩
    exact ((accept_iff ..).mp h).1
  · intro h
    refine ⟨fun t i k => decide (earlier bank s w t i = k), (accept_iff ..).mpr ⟨h,?_⟩, ?_⟩
    · intro t ht i hi k hk; simp [get,getFlags,ht,hi,hk]
    · intro f hf; funext t i k
      have hi : i.val ≤ copies := by omega
      have hk : k.val ≤ copies := by omega
      simpa [get,getFlags,t.isLt,hi,hk] using ((accept_iff ..).mp hf).2 t t.isLt i hi k hk

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileGenerator
section
/-!
# The compiled private profile checker

The loops use original copy order, candidate count order, and lane order. Original
data wires start after the auxiliary prefix, and rank flags select the precise
destination copy. The program stores each copy-loop body once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

/-- Conjunctive compiled test for a proposition about an immutable value bank. -/
def Tests (s : Stmt) (e : List ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  Checks s e fun bank => decide (P bank)

private theorem tests_congr {s : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Prop}
    (h : Tests s e p) (he : ∀ b, p b ↔ q b) : Tests s e q :=
  checks_congr h (fun bank => by simp only [he bank])

private theorem tests_term (a : Term) (e : List ℕ) (P : (ℕ → Bool) → Prop)
    (h : ∀ b, a.eval e b = true ↔ P b) : Tests a.guard e P :=
  checks_congr (term_checks a e) (fun b => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h b))

private theorem tests_loop (n : ℕ) (s : Stmt) (e : List ℕ) (P : ℕ → (ℕ → Bool) → Prop)
    (h : ∀ i < n, Tests s (i::e) (P i)) :
    Tests (.loop (.lit n) s) e (fun b => ∀ i < n, P i b) :=
  checks_congr (loop_checks (.lit n) s e (fun i b => decide (P i b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,NatExpr.eval]))

private theorem tests_seq {a b : Stmt} {e : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (h : Tests a e P) (j : Tests b e Q) : Tests (.seq a b) e (fun v => P v ∧ Q v) :=
  checks_congr (seq_checks h j) fun v => by simp

private theorem tests_list {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (P : α → (ℕ → Bool) → Prop) (h : ∀ x ∈ xs, Tests (s x) e (P x)) :
    Tests (sequence (xs.map s)) e (fun b => ∀ x ∈ xs, P x b) :=
  checks_congr (sequence_checks xs s e (fun x b => decide (P x b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,decide_eq_true_eq]))

/-- Data-bank lookup after the separately guessed auxiliary prefix. -/
def data (off : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun j => b (off+j)

/-- Physical address expression for one original port after the auxiliary prefix. -/
def portExpr (off : ℕ) (p : Port) (i k : NatExpr) := NatExpr.add (.lit off) (p.expr i k)

/-- The selector match test reads its little-endian lanes and checks even the high
bits of the constant term code. -/
def selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) : Term :=
  wordIs ((List.range w).map fun k => portExpr off p i (.lit k)) t

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (js : List ℕ) :
    word bank (js.map (off+·)) = word (data off bank) js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : bank (off+j) <;> simp [word,data,ih,h]

/-- Interpreting the match predicate is equality to the true selector label. -/
theorem selectTerm_correct (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (selectTerm off p w t i).eval e b = true ↔ label (data off b) p w (i.eval e) = t := by
  rw [selectTerm,wordIs_correct,label,← word_shift]
  simp [Port.lanes,List.map_map,Function.comp_def,portExpr,NatExpr.eval]

/-- Every copy's selector must name one of the actual terms. -/
def rangeGen (off copies : ℕ) (s : Port) (w terms : ℕ) : Stmt :=
  .loop (.lit copies) ((Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).guard)

private theorem rangeGen_checks (off copies : ℕ) (s : Port) (w terms : ℕ) (e : List ℕ) :
    Tests (rangeGen off copies s w terms) e (fun b => ∀ i < copies, label (data off b) s w i < terms) := by
  apply tests_loop
  intro i _
  apply tests_term
  intro b
  simp only [Term.eval_any, List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩, hm⟩
    have he := (selectTerm_correct ..).mp hm
    change label (data off b) s w i = t at he
    omega
  · intro h
    refine ⟨_, ⟨label (data off b) s w i,h,rfl⟩, (selectTerm_correct ..).mpr rfl⟩

/-- Generate one auxiliary prefix table and check its final count. An advertised
count beyond the table cap fails immediately. -/
def termGen (base off copies : ℕ) (s : Port) (w t advertised : ℕ) : Stmt :=
  let origin := termBase base copies t
  .seq (generator origin copies copies (selectTerm off s w t))
    ((if advertised ≤ copies then flagTerm origin copies (.lit copies) (.lit advertised) else .lit false).guard)

private theorem termGen_checks (base off copies : ℕ) (s : Port) (w t advertised : ℕ) (e : List ℕ) :
    Tests (termGen base off copies s w t advertised) e
      (fun b => CountCheck (data off b) copies s w t advertised (bankFlags b base copies)) := by
  apply tests_seq
  · apply generator_checks
    intro bank i
    apply Bool.eq_iff_iff.mpr
    rw [selectTerm_correct, selects, decide_eq_true_eq]
    rfl
  · apply tests_term
    intro b
    by_cases h : advertised ≤ copies <;> simp [h,Term.eval,flagTerm,address,bankFlags,NatExpr.eval]

/-- The one-lane comparison conditional on the selector and its active rank. -/
def laneTest (base off copies : ℕ) (s : Port) (w : ℕ) (r : Route) : Term :=
  let i := NatExpr.index 2
  let k := NatExpr.index 1
  let lane := NatExpr.index 0
  let enabled := (selectTerm off s w r.term i).and (flagTerm (termBase base copies r.term) copies i k)
  enabled.implies ((Term.wire (portExpr off r.original i lane)).equal (.wire (portExpr off r.compact k lane)))

/-- One route record checks each occupied rank/copy pair using the forced flag
at the strictly earlier prefix. Lane comparisons are separate instructions. -/
def routeGen (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) : Stmt :=
  .seq ((Term.lit (decide (r.term < terms))).guard) (.loop (.lit copies)
    (.loop (.lit (copies+1)) (.loop (.lit r.lanes) (laneTest base off copies s w r).guard)))

private theorem implies_eval (a b : Term) (e : List ℕ) (v : ℕ → Bool) :
    (a.implies b).eval e v = true ↔ (a.eval e v = true → b.eval e v = true) := by
  cases ha : a.eval e v <;> simp [Term.implies,Term.eval,ha]

private theorem routeGen_checks (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) (e : List ℕ) :
    Tests (routeGen base off copies s w terms r) e
      (fun b => RouteCheck (data off b) copies s w terms (bankFlags b base copies) r) := by
  apply tests_seq
  · apply tests_term; intro b; simp [Term.eval]
  · apply tests_congr (tests_loop copies _ e (fun i b => ∀ k < copies+1, ∀ l < r.lanes,
      label (data off b) s w i = r.term → bankFlags b base copies r.term i k = true →
        data off b (r.original.atBit i l) = data off b (r.compact.atBit k l)) ?_)
    · intro b; simp only [Nat.lt_succ_iff]
    · intro i _
      apply tests_loop
      intro k _
      apply tests_loop
      intro l _
      apply tests_term
      intro b
      simp only [laneTest,implies_eval,Term.eval, Bool.and_eq_true, selectTerm_correct, Term.eval_equal,
        decide_eq_true_eq, eval_flagTerm, portExpr, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
        List.getD_cons_succ, bankFlags, data, and_imp]

/-- Full compact descriptor for the private profile tests. -/
def profileGen (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  .seq (rangeGen off copies s w hist.length) (.seq
    (sequence (hist.zipIdx.map fun p => termGen base off copies s w p.2 p.1))
    (sequence (routes.map (routeGen base off copies s w hist.length))))

/-- The compact generator checks all and only the profile constraints, including
the uniquely forced private count flags, and preserves the bank for its continuation. -/
theorem profileGen_checks (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) :
    Tests (profileGen base off copies s w hist routes) e
      (fun b => Accept (data off b) copies s w hist routes (bankFlags b base copies)) := by
  apply tests_seq (rangeGen_checks off copies s w hist.length e)
  apply tests_seq
  · apply tests_congr (tests_list hist.zipIdx (fun p => termGen base off copies s w p.2 p.1) e
      (fun p b => CountCheck (data off b) copies s w p.2 p.1 (bankFlags b base copies))
      (fun p _ => termGen_checks base off copies s w p.2 p.1 e))
    intro b
    constructor
    · intro h t
      exact h (hist[t],t.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    · rintro h ⟨v,i⟩ hm
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      change hist[i] = v at he
      change CountCheck (data off b) copies s w i v (bankFlags b base copies)
      rw [← he]
      exact h ⟨i,hi⟩
  · apply tests_list
    intro r _
    exact routeGen_checks base off copies s w hist.length r e

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileCost
section
/-!
# Private execution budget of the profile checker

The estimates count the encoded lengths of the stack scans, including temporary
addresses. The number of loop iterations is separate from the length of the public
loop body. Only bits of the actual selector, cable ranges and auxiliary bank are read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- Bounds on the actual physical wires read by this one profile. All count flags
are in the stated rectangular slabs. Route terms can be out of range on malformed
metadata, so their syntactic flag reads are bounded explicitly as well. -/
structure ReadBound (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (routes : List Route)
    (A : ℕ) : Prop where
  /-- Reads of all original selector bits. -/
  selector : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A
  /-- Reads in the auxiliary slabs initialized by the profile. -/
  flags : ∀ t < terms, ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A
  /-- Actual reads in each fixed route body, including rejected records. -/
  lanes : ∀ r ∈ routes, ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes,
    off+r.original.atBit i j ≤ A ∧ off+r.compact.atBit k j ≤ A ∧
      address (termBase base copies r.term) copies i k ≤ A

theorem wordIs_nodes (as : List NatExpr) (j : ℕ) : (wordIs as j).nodes = 10*as.length+1 := by
  induction as generalizing j with
  | nil => rfl
  | cons a as ih =>
    simp only [wordIs,Term.nodes,Term.nodes_equal,List.length_cons]
    rw [ih]; omega

theorem wordIs_bounded (as : List NatExpr) (j : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ a ∈ as, a.eval e ≤ A) : (wordIs as j).Bounded e A := by
  induction as generalizing j with
  | nil => trivial
  | cons a as ih =>
    refine ⟨?_, ih _ (fun x hx => h _ (.tail _ hx))⟩
    rw [Term.bounded_equal]
    exact ⟨h _ List.mem_cons_self,trivial⟩

@[simp] theorem selectTerm_nodes (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off s w t i).nodes = 10*w+1 := by simp [selectTerm,wordIs_nodes]

/-- The match term reads only the declared selector lanes. -/
theorem selectTerm_bounded (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) (e : List ℕ)
    (A : ℕ) (h : ∀ k < w, off+s.atBit (i.eval e) k ≤ A) : (selectTerm off s w t i).Bounded e A := by
  apply wordIs_bounded
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact h k (List.mem_range.mp hk)

/-- A bound for the number of nodes in every expression guarded by a profile record. -/
def maxNodes (w terms : ℕ) := (40*w+40)*(terms+1)

/-- The selector-range guard for each copy reads a disjunction of the allowed codes. -/
theorem rangeGen_work_le (off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A) :
    work (rangeGen off copies s w terms) e ≤ copies*guardCost A (maxNodes w terms) := by
  apply work_loop_le
  intro i hi
  apply Term.work_guard_le
  · apply Term.bounded_any
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    apply selectTerm_bounded
    exact h i hi
  · rw [Term.nodes_any, List.length_map, List.length_range]
    have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
      (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
    simp only [List.length_map,List.length_range] at hh
    unfold maxNodes
    nlinarith

/-- One term's rectangular prefix table and its final histogram comparison. -/
theorem termGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms t adv : ℕ) (e : List ℕ)
    (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A) :
    work (termGen base off copies s w t adv) e ≤ ((copies+1)*(copies+1)+1)*guardCost A (maxNodes w terms) := by
  rw [termGen,work_seq]
  have h := generator_work_le (termBase base copies t) copies copies A (maxNodes w terms)
    (selectTerm off s w t) e (fun i hi => selectTerm_bounded _ _ _ _ _ _ _ (hs i hi))
    (by rw [selectTerm_nodes]; unfold maxNodes; nlinarith) hf
  have hz : work ((if adv ≤ copies then flagTerm (termBase base copies t) copies (.lit copies) (.lit adv)
      else .lit false).guard) e ≤ guardCost A (maxNodes w terms) := by
    split <;> rename_i ha <;> apply Term.work_guard_le
    · exact hf copies le_rfl adv ha
    · simp [maxNodes]; nlinarith
    · trivial
    · simp [Term.nodes,maxNodes]; nlinarith
  rw [Nat.succ_mul]
  omega

/-- Rank-mediated lane comparisons use one guard per copy, count candidate and lane. -/
theorem routeGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (r : Route)
    (e : List ℕ) (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes, off+r.original.atBit i j ≤ A ∧
      off+r.compact.atBit k j ≤ A ∧ address (termBase base copies r.term) copies i k ≤ A) :
    work (routeGen base off copies s w terms r) e ≤
      (1+copies*(copies+1)*r.lanes)*guardCost A (maxNodes w terms) := by
  let C := guardCost A (maxNodes w terms)
  rw [routeGen, work_seq]
  have hg : work (Term.lit (decide (r.term < terms))).guard e ≤ C :=
    Term.work_guard_le _ _ trivial (by simp [Term.nodes,maxNodes]; nlinarith)
  have hloop := work_loop_le (.lit copies) _ e ((copies+1)*(r.lanes*C)) (fun i hi =>
    work_loop_le (.lit (copies+1)) _ (i::e) (r.lanes*C) (fun k hk =>
      work_loop_le (.lit r.lanes) _ (k::i::e) C (fun j hj =>
        show work (laneTest base off copies s w r).guard (j::k::i::e) ≤ C from by
          change k < copies+1 at hk
          obtain ⟨ha,hb,hc⟩ := hf i hi k (by omega) j hj
          apply Term.work_guard_le
          · simp only [laneTest,Term.implies,Term.Bounded,Term.bounded_equal,bounded_flagTerm,
              portExpr,NatExpr.eval,Port.eval_expr,List.getD_cons_zero,List.getD_cons_succ]
            exact ⟨⟨selectTerm_bounded off s w r.term (.index 2) (j::k::i::e) A (hs i hi),hc⟩,ha,hb⟩
          · simp only [laneTest,Term.implies,Term.nodes,Term.nodes_equal,selectTerm_nodes,nodes_flagTerm]
            unfold maxNodes; nlinarith)))
  change work _ e ≤ copies*((copies+1)*(r.lanes*C)) at hloop
  change _ + _ ≤ (1+copies*(copies+1)*r.lanes)*C
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Uniform private clock bound for one whole profile. The read span `A` includes
the named ports and the guessed count tables. -/
theorem profileGen_budget_le (base off copies : ℕ) (s : CellSparse.Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) (A L : ℕ) (hA : ReadBound base off copies s w hist.length routes A)
    (hL : ∀ r ∈ routes, r.lanes ≤ L) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤
      5*(copies + hist.length*((copies+1)*(copies+1)+1) + routes.length*(1+copies*(copies+1)*L))*
        guardCost A (maxNodes w hist.length)+2 := by
  let C := guardCost A (maxNodes w hist.length)
  have hx := rangeGen_work_le off copies s w hist.length e A hA.selector
  have ht := sum_map_le hist.zipIdx (fun p => work (termGen base off copies s w p.2 p.1) e)
    (((copies+1)*(copies+1)+1)*C) (fun p hp => by
      have hh := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hh
      exact termGen_work_le base off copies s w hist.length p.2 p.1 e A hA.selector (hA.flags p.2 hi))
  have hr := sum_map_le routes (fun r => work (routeGen base off copies s w hist.length r) e)
    ((1+copies*(copies+1)*L)*C) (fun r h => (routeGen_work_le base off copies s w hist.length r e A
      hA.selector (hA.lanes r h)).trans (Nat.mul_le_mul_right C (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hL r h)) 1)))
  have hb := budget_le ((profileGen base off copies s w hist routes).expand e)
  change _ ≤ 5*work (profileGen base off copies s w hist routes) e+2 at hb
  simp only [profileGen,work_seq,work_sequence,List.map_map,Function.comp_def] at hb
  simp only [List.length_zipIdx] at ht
  change _ ≤ copies*C at hx
  change _ ≤ 5*(copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*L))*C+2
  apply hb.trans
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc hist.length, Nat.mul_assoc routes.length]
  omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileWeaken
section
/-! # Moving the selector test under a fresh candidate-count loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every bit address, including those compared to a zero bit, shifts uniformly
when a word test is nested under one fresh lexical counter. -/
theorem weaken_wordIs (as : List NatExpr) (t : ℕ) :
    (wordIs as t).weaken = wordIs (as.map NatExpr.weaken) t := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,wordIs,Term.equal,Term.weaken,ih]

/-- The prefix-candidate loop uses the same physical bit addresses with the
enclosing copy variable shifted outward by one. -/
theorem Profile.weaken_selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).weaken = selectTerm off p w t i.weaken := by
  unfold selectTerm
  rw [weaken_wordIs,List.map_map]
  rfl

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileBudget
section
/-! # A fixed polynomial private clock for a bounded profile record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- All three integer fields in a port are bounded by the cell's expanded size. -/
def PortBound (M : ℕ) (p : CellSparse.Port) := p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

private theorem port_le {M off i k : ℕ} {p : CellSparse.Port} (hp : PortBound M p)
    (ho : off ≤ (M+1)^3) (hi : i ≤ M) (hk : k ≤ M) :
    off+p.atBit i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+(M+M*M+M*M) := by obtain ⟨_,_,_⟩ := hp; unfold Port.atBit; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

private theorem flags_le {M base copies t i k : ℕ} (hb : base ≤ (M+1)^3) (hc : copies ≤ M) (ht : t ≤ M)
    (hi : i ≤ M) (hk : k ≤ M) : address (termBase base copies t) copies i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+M*((M+1)*(M+1))+M*(M+1)+M := by unfold termBase address; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

/-- At scale `M` the complete profile check, including all decoded unary offsets, has
a fixed degree-nine private clock. No cost assumption about compiled tests is needed. -/
theorem budget_polynomial {base off copies w M : ℕ} {s : CellSparse.Port} {hist : List ℕ}
    {routes : List Route} (e : List ℕ) (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3)
    (hc : copies ≤ M) (hw : w ≤ M) (hh : hist.length ≤ M) (hr : routes.length ≤ M)
    (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤ 15000*(M+2)^9 := by
  let A := 4*(M+1)^3
  have ha : ReadBound base off copies s w hist.length routes A := by
    constructor
    · intro i hi k hk; exact port_le hs hoff (hi.le.trans hc) (hk.le.trans hw)
    · intro t ht i hi k hk
      exact flags_le hbase hc (ht.le.trans hh) (hi.trans hc) (hk.trans hc)
    · intro r hm i hi k hk j hj
      obtain ⟨ht,hl,hp,hp'⟩ := hroute r hm
      exact ⟨port_le hp hoff (hi.le.trans hc) (hj.le.trans hl), port_le hp' hoff (hk.trans hc) (hj.le.trans hl),
        flags_le hbase hc ht (hi.le.trans hc) (hk.trans hc)⟩
  apply (profileGen_budget_le _ _ _ _ _ _ _ e A M ha (fun r hm => (hroute _ hm).2.1)).trans
  let N := 40*(M+1)^2
  have hn : maxNodes w hist.length ≤ N := by
    change (40*w+40)*(hist.length+1) ≤ 40*(M+1)^2
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ = _ := by ring
  have htests : copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*M) ≤
      M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M) := by gcongr
  have hguard : guardCost A (maxNodes w hist.length) ≤ N*(A+N+20)+5 := by unfold guardCost; gcongr
  calc
    _ ≤ 5*(M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M))*(N*(A+N+20)+5)+2 := by gcongr
    _ ≤ _ := by
      dsimp [N,A]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseSweep
section
/-! # Scanning original private boxes while retaining their copy multiplicities -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A single public descriptor referencing a one-copy site description. -/
structure BoxBlock where
  /-- Base index of the first copy in the original bank. -/
  base : ℕ
  /-- Number of co-located copies. -/
  copies : ℕ
  /-- Distance between the banks of consecutive copies. -/
  stride : ℕ
  /-- Original private one-copy factor records. -/
  factors : List Factor

/-- Resolve each sparse site reference once, in record order. -/
def Directory.blocks (D : Directory) : List BoxBlock :=
  D.records.filterMap fun r => match r with
    | .box id base copies stride => some ⟨base, copies, stride, D.boxes.getD id []⟩
    | _ => none

/-- Ordered factor occurrences in one block. -/
def BoxBlock.visits (b : BoxBlock) : List Occurrence :=
  (List.range b.copies).flatMap fun i => b.factors.map (fun f => ⟨f, b.base + i * b.stride, i⟩)

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

/-- Compiled actions can update guard and sign while preserving the original value bank. -/
def Acts (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → Flags) : Prop :=
  ∀ ops f v, value (s.expand e ++ ops) f v = value ops (step (lookup v) f) v

private theorem flatActs {α : Type*} (xs : List α) (emit : α → List Op)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, ∀ ops f v, value (emit x ++ ops) f v = value ops (step (lookup v) f x) v)
    (ops : List Op) (f : Flags) (v : List Bool) :
    value (xs.flatMap emit ++ ops) f v = value ops (xs.foldl (step (lookup v)) f) v := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Folding a sequence of compact fragments composes their flag updates. -/
theorem sequence_acts {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → α → Flags)
    (h : ∀ x ∈ xs, Acts (s x) e (fun bank f => step bank f x)) :
    Acts (sequence (xs.map s)) e (fun bank f => xs.foldl (step bank) f) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flatActs xs _ step h ops f v

/-- One loop body suffices for every copy in an interval. -/
theorem loop_acts (n : ℕ) (s : Stmt) (e : List ℕ) (step : (ℕ → Bool) → Flags → ℕ → Flags)
    (h : ∀ i < n, Acts s (i :: e) (fun bank f => step bank f i)) :
    Acts (.loop (.lit n) s) e (fun bank f => (List.range n).foldl (step bank) f) :=
  fun ops f v => flatActs _ _ _ (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- A factor body takes the global occurrence number, copy base, and copy number. -/
abbrev FactorBody := Factor → NatExpr → NatExpr → NatExpr → Stmt

/-- Store each one-copy factor fragment once, inside the copy loop. -/
def BoxBlock.fragment (b : BoxBlock) (start : ℕ) (body : FactorBody) : Stmt :=
  let i := NatExpr.index 0
  let off := NatExpr.add (.lit b.base) (.mul i (.lit b.stride))
  let row := NatExpr.add (.lit start) (.mul i (.lit b.factors.length))
  .loop (.lit b.copies) (sequence (b.factors.zipIdx.map fun fj => body fj.1 (.add row (.lit fj.2)) off i))

/-- Compact traversal over public box descriptors, retaining consecutive global occurrence numbers. -/
def sweep (body : FactorBody) : List BoxBlock → ℕ → Stmt
  | [], _ => .nil
  | b :: bs, start => .seq (b.fragment start body) (sweep body bs (start + b.copies * b.factors.length))

private theorem shift_zip {α : Type*} (xs : List α) (n k : ℕ) :
    xs.zipIdx (n+k) = (xs.zipIdx k).map (fun z => (z.1, n + z.2)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, Nat.add_assoc]
    exact congrArg _ (ih (k + 1))

private theorem indexedVisits (base stride count start : ℕ) (fs : List Factor) :
    ((List.range count).flatMap (fun i => fs.map (fun f => (⟨f, base+i*stride, i⟩ : Occurrence)))).zipIdx start =
      (List.range count).flatMap (fun i => fs.zipIdx.map (fun fj =>
        ((⟨fj.1, base+i*stride, i⟩ : Occurrence), start+i*fs.length+fj.2))) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.zipIdx_append, ih]
    congr 1
    have hl := BoxBlock.length_visits (⟨base, n, stride, fs⟩ : BoxBlock)
    simp only [BoxBlock.visits] at hl
    rw [hl, List.zipIdx_map, ← Nat.add_zero (start + n * fs.length),
      shift_zip fs (start + n * fs.length) 0]
    simp [List.map_map, Function.comp_def]

private theorem block_acts (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (b.fragment start body) e (fun bank st => (b.visits.zipIdx start).foldl (step bank) st) := by
  let g (i : ℕ) (z : Factor × ℕ) : Occurrence × ℕ :=
    (⟨z.1, b.base + i * b.stride, i⟩, start + i * b.factors.length + z.2)
  have hk := loop_acts b.copies _ e (fun bank st i =>
    b.factors.zipIdx.foldl (fun s z => step bank s (g i z)) st) (fun i _ => sequence_acts
      b.factors.zipIdx _ (i :: e) (fun bank st z => step bank st (g i z)) (fun z _ =>
        h z.1 (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
          (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0) (i :: e)))
  intro ops st v
  unfold BoxBlock.fragment
  rw [hk ops st v]
  simp only [BoxBlock.visits, indexedVisits, List.foldl_flatMap, List.foldl_map, g]

/-- The unexpanded sparse scan produces the same signed guard-state update as
visiting the complete list of indexed factor occurrences. -/
theorem sweep_acts (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ)
    (step : (ℕ → Bool) → Flags → Occurrence × ℕ → Flags)
    (h : ∀ f j off i env, Acts (body f j off i) env (fun bank st =>
      step bank st (⟨f, off.eval env, i.eval env⟩, j.eval env))) :
    Acts (sweep body bs start) e (fun bank st =>
      ((bs.flatMap BoxBlock.visits).zipIdx start).foldl (step bank) st) := by
  induction bs generalizing start with
  | nil => intro _ _ _; rfl
  | cons b bs ih =>
    intro ops f v
    simp only [sweep, Stmt.expand, List.append_assoc, List.flatMap_cons, List.zipIdx_append,
      List.foldl_append, BoxBlock.length_visits]
    rw [block_acts b start body e step h, ih]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseFactorCode
section
/-! # Signed and Boolean observations of the private one-copy boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

/-- Relocate a cell bit port behind the guessed auxiliary prefix. -/
def Port.shift (p : Port) (off : ℕ) : Port := {p with base := off + p.base}

@[simp] theorem Port.atBit_shift (p : Port) (off i k : ℕ) :
    (p.shift off).atBit i k = off + p.atBit i k := by simp [Port.shift, Port.atBit, Nat.add_assoc]

/-- Only the outer usage-bit port is absolute inside a one-copy table; its own
table arguments are relative to the physical base of the box copy. -/
def Factor.shift (off : ℕ) : Factor → Factor
  | .unary i p => .unary i (p.shift off)
  | f => f

private theorem word_offset (ws : List ℕ) (bank : ℕ → Bool) (shift off : ℕ) :
    word bank (ws.map (shift + off + ·)) = word (data shift bank) (ws.map (off + ·)) := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, word, ih]
    simp [data, Nat.add_assoc]
    rfl

/-- Physical offsets behind the auxiliary scratch region realize the original
unshifted site-box assignment. -/
theorem Factor.observe_shift (f : Factor) (shift off copy : ℕ) (bank : ℕ → Bool) :
    (f.shift shift).observe bank (shift+off) copy = f.observe (data shift bank) off copy := by
  cases f <;> simp only [Factor.shift, observe, word_offset, Port.atBit_shift]; simp [data, Nat.add_assoc]
  rfl

/-- A local observation updates success and sign, without evaluating the field
coefficient associated with its optional gadget identifier. -/
def updateObservation (obs : Option (Bool × Option ℕ)) (f : Flags) : Flags :=
  ⟨f.ok && obs.isSome, f.minus ^^ (obs.map Prod.fst).getD false⟩

private theorem sign_total (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSign off f).eval e bank =
      ((f.observe bank (off.eval e) (copy.eval e)).map Prod.fst).getD false := by
  cases h : f.observe bank (off.eval e) (copy.eval e) with
  | some bg => exact factorSign_correct f off copy e bank bg.1 bg.2 h
  | none =>
    cases f with
    | sign ws rs =>
      apply Bool.eq_false_iff.mpr
      intro ht
      rw [factorSign, rowTest_correct, tableWires_eval] at ht
      simp only [Factor.observe, Option.map_eq_none_iff] at h
      simp [h] at ht
    | _ => rfl

/-- Check the factor and toggle the sign only for a selected negative entry. -/
def factorBody (aux : ℕ) : FactorBody := fun f _ off copy =>
  let g := f.shift aux
  let physical := NatExpr.add (.lit aux) off
  .seq (factorPass physical copy g).guard (factorSign physical g).sign

private theorem factor_acts (aux : ℕ) (f : Factor) (idx off copy : NatExpr) (e : List ℕ) :
    Acts (factorBody aux f idx off copy) e (fun bank st =>
      updateObservation (f.observe (data aux bank) (off.eval e) (copy.eval e)) st) := by
  intro ops st v
  simp only [factorBody, Stmt.expand, List.append_assoc, Term.value_guard, Term.value_sign]
  have hpass := Bool.eq_iff_iff.mpr (factorPass_correct (f.shift aux) (.add (.lit aux) off) copy e (lookup v))
  rw [hpass, sign_total (f.shift aux) (.add (.lit aux) off) copy e (lookup v)]
  simp only [NatExpr.eval, Factor.observe_shift, updateObservation]

/-- The generator scans all repeated one-copy boxes while preserving their actual
order and signs. No expanded list of per-copy factor records is an input. -/
theorem factor_sweep (D : Directory) (aux : ℕ) (e : List ℕ) :
    Acts (sweep (factorBody aux) D.blocks 0) e (fun bank st =>
      D.occurrences.foldl (fun f o => updateObservation (o.factor.observe (data aux bank) o.offset o.copy) f) st) := by
  intro ops f v
  have h := sweep_acts (factorBody aux) D.blocks 0 e
    (fun bank st z => updateObservation (z.1.factor.observe (data aux bank) z.1.offset z.1.copy) st)
    (factor_acts aux) ops f v
  rw [D.blocks_visits] at h
  rw [h]
  congr 1
  conv_rhs => rw [← List.zipIdx_map_fst 0 D.occurrences]
  simp only [List.foldl_map]

/-- Read a particular gadget-position indicator on a physical occurrence. Missing
entries have no selected position and are separately rejected by the validity scan. -/
def selected (id : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((o.factor.observe bank o.offset o.copy).bind Prod.snd) == some id

/-- The compiled indicator matches the original occurrence, on both passing and
malformed assignments. -/
theorem factorSelect_total (id aux : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (bank : ℕ → Bool) :
    (factorSelect (.add (.lit aux) off) id (f.shift aux)).eval e bank =
      selected id (data aux bank) ⟨f, off.eval e, copy.eval e⟩ := by
  apply Bool.eq_iff_iff.mpr
  cases f with
  | gadget wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, rowTest_correct, NatExpr.eval,
      tableWires_eval, word_offset]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | truth wires rows => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp
  | sign wires rows =>
    simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]
    cases rows[word (data aux bank) (wires.map (off.eval e + ·))]? <;> simp
  | unary i p => simp [selected, factorSelect, Factor.shift, Factor.observe, Term.eval]; split <;> simp

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseSignedResult
section
/-!
# Signed denotation of a compact cell directory

A scan of the factor occurrences preserves the incoming guard and sign. The selected gadget
positions are counted only by their identifiers. A separate range check rejects a position
outside the reported vector, even if every in-range count is correct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

abbrev readObservation (bank : ℕ → Bool) (o : Occurrence) :=
  o.factor.observe bank o.offset o.copy

private theorem map_read_some {α β : Type*} (read : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM read = some ys) : xs.map read = ys.map some := by
  induction xs generalizing ys with
  | nil => simpa using congrArg (Option.map (List.map some)) h
  | cons x xs ih =>
    cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs] at h
    subst ys
    simp [hx, ih _ hs]

private theorem all_present_iff {α β : Type*} (read : α → Option β) (xs : List α) :
    xs.all (fun x => (read x).isSome) = (xs.mapM read).isSome := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : read x <;> cases hs : xs.mapM read <;> simp [hx, hs, ih]

/-- Accumulate the presence and sign of all private factors, in directory order. -/
def Directory.factorFlags (D : Directory) (bank : ℕ → Bool) (f : Flags) : Flags :=
  D.occurrences.foldl (fun flags o => updateObservation (readObservation bank o) flags) f

private theorem fold_ok {α : Type*} (read : α → Option (Bool × Option ℕ)) (xs : List α) (f : Flags) :
    (xs.foldl (fun flags o => updateObservation (read o) flags) f).ok =
      (f.ok && xs.all (fun x => (read x).isSome)) := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    exact Bool.and_assoc ..

/-- After an absent factor the success flag stays false, regardless of the incoming flags. -/
theorem factorFlags_none (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (hobs : D.observations bank = none) : (D.factorFlags bank f).ok = false := by
  unfold Directory.factorFlags
  rw [fold_ok, all_present_iff]
  change (f.ok && (D.observations bank).isSome) = false
  simp [hobs]

private theorem fold_present (obs : List (Bool × Option ℕ)) (f : Flags) :
    (obs.map some).foldl (fun flags z => updateObservation z flags) f =
      ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  induction obs generalizing f with
  | nil => rfl
  | cons z zs ih => simpa [updateObservation] using ih (updateObservation (some z) f)

/-- Successful reads retain the input guard and accumulate exactly the recorded sign bits. -/
theorem factorFlags_some (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (obs : List (Bool × Option ℕ)) (hobs : D.observations bank = some obs) :
    D.factorFlags bank f = ⟨f.ok, (obs.map Prod.fst).foldl Bool.xor f.minus⟩ := by
  have hm := map_read_some (readObservation bank) D.occurrences obs hobs
  change D.occurrences.foldl _ f = _
  have h := fold_present obs f
  rw [← hm, List.foldl_map] at h
  exact h

/-- A missing gadget identifier contributes no count. A selected identifier must belong to the
reported vector, including when the finite-field entry at that position equals zero. -/
def selectedInRange (limit : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((readObservation bank o).bind Prod.snd).all fun a => decide (a < limit)

private theorem selected_in_list (obs : List (Bool × Option ℕ)) (id : ℕ) :
    (obs.map some).countP (fun z => (z.bind Prod.snd) == some id) =
      (obs.filterMap Prod.snd).count id := by
  induction obs with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o <;> simp [List.countP_cons, List.count_cons, ih]

/-- Count each selected gadget exactly once per occurrence, with repetitions retained. -/
theorem selected_count (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (id : ℕ) :
    D.occurrences.countP (selected id bank) = (obs.filterMap Prod.snd).count id := by
  have h := selected_in_list obs id
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.countP_map] at h
  exact h

private theorem range_in_list (obs : List (Bool × Option ℕ)) (limit : ℕ) :
    (obs.map some).all (fun z => (z.bind Prod.snd).all (fun a => decide (a < limit))) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  induction obs with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨b, o⟩
    cases o with
    | none => exact ih
    | some a =>
      change (decide (a < limit) && _) = true ↔ ∀ x ∈ a :: zs.filterMap Prod.snd, x < limit
      rw [Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

/-- Scanning all selected identifiers detects precisely the out-of-range observations. -/
theorem selectedInRange_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) (limit : ℕ) :
    D.occurrences.all (selectedInRange limit bank) = true ↔
      ∀ a ∈ obs.filterMap Prod.snd, a < limit := by
  have h := range_in_list obs limit
  rw [← map_read_some (readObservation bank) D.occurrences obs hobs, List.all_map] at h
  exact h

/-- The full range and per-position equality tests are exactly the directory's count predicate. -/
theorem countsValid_iff (D : Directory) (bank : ℕ → Bool) (obs : List (Bool × Option ℕ))
    (hobs : D.observations bank = some obs) :
    countsValid bank D.reportedCounts obs ↔
      D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
        ∀ id : Fin D.reportedCounts.length,
          D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id] := by
  simp only [countsValid, selectedInRange_iff D bank obs hobs, selected_count D bank obs hobs]

/-- Combine any implementations of the record, count and range tests with the actual factor
sweep. The signed output is the incoming multiplicity times the exact directory weight. -/
theorem Directory.weight_eq_signedGuards (D : Directory) (bank : ℕ → Bool) (f : Flags)
    (wires counts : Bool)
    (hw : wires = true ↔ ∀ r ∈ D.records, r.Valid D.boxes bank)
    (hc : counts = true ↔ D.occurrences.all (selectedInRange D.reportedCounts.length bank) = true ∧
      ∀ id : Fin D.reportedCounts.length,
        D.occurrences.countP (selected id.val bank) = word bank D.reportedCounts[id]) :
    let g := D.factorFlags bank ⟨f.ok && wires, f.minus⟩
    TeamTape.haltWeight (g.ok && counts) g.minus =
      TeamTape.haltWeight f.ok f.minus * D.weight bank := by
  dsimp only
  cases hobs : D.observations bank with
  | none => simp [factorFlags_none D bank _ hobs, Directory.weight, hobs, TeamTape.haltWeight]
  | some obs =>
    have hpass : wires = true ∧ counts = true ↔
        (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs :=
      and_congr hw (hc.trans (countsValid_iff D bank obs hobs).symm)
    rw [factorFlags_some D bank _ obs hobs]
    have hxor (b : Bool) : (obs.map Prod.fst).foldl Bool.xor b =
        (b ^^ (obs.map Prod.fst).foldl Bool.xor false) := by
      simpa only [Bool.xor_false] using
        (List.foldl_assoc (op := Bool.xor) (l := obs.map Prod.fst) (a₁ := b) (a₂ := false))
    simp only [Directory.weight, hobs, ← hpass, hxor f.minus, TeamTape.haltWeight]
    cases f.ok <;> cases f.minus <;> cases wires <;> cases counts <;>
      cases (obs.map Prod.fst).foldl Bool.xor false <;> decide

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellReportedWord
section
/-! # Verifying a binary subtotal against the final one-hot prefix row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

private theorem word_cons (b : ℕ → Bool) (i : ℕ) (is : List ℕ) :
    word b (i::is) = Nat.bit (b i) (word b is) := by
  cases h : b i <;> simp [word, Nat.bit, h, Nat.add_comm]

/-- A binary subtotal fits in its declared number of bits. -/
theorem word_bound (b : ℕ → Bool) (is : List ℕ) : word b is < 2 ^ is.length := by
  induction is with
  | nil => simp [word]
  | cons i is ih =>
    simp only [List.length_cons, Nat.pow_succ, word]
    split <;> omega

/-- The digit at each valid index is exactly the named bit in the original bank. -/
theorem word_digit (b : ℕ → Bool) (is : List ℕ) (i : ℕ) (h : i < is.length) :
    (word b is).testBit i = b is[i] := by
  induction is generalizing i with
  | nil => simp at h
  | cons a is ih =>
    rw [word_cons]
    cases i with
    | zero => simp
    | succ i => simpa [Nat.testBit_bit_succ] using ih i (by simpa using h)

/-- Check every supplied digit against the corresponding bit of the candidate integer. -/
def digitChecks (off : ℕ) (bits : List ℕ) (k : NatExpr) : Term :=
  Term.all (bits.zipIdx.map fun bi =>
    (Term.wire (.lit (off+bi.1))).equal (.paramBit k (.lit bi.2)))

/-- Provided the candidate fits the binary field, the checks are equivalent to
equality with the proposed subtotal. -/
theorem digitChecks_correct (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ)
    (b : ℕ → Bool) (hk : k.eval e < 2 ^ bits.length) :
    (digitChecks off bits k).eval e b = true ↔ word (data off b) bits = k.eval e := by
  simp only [digitChecks, Term.eval_all, List.all_eq_true, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Term.eval_equal, Term.eval, NatExpr.eval]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < bits.length
    · rw [word_digit _ _ _ hi]
      exact of_decide_eq_true (h (bits[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)))
    · have hp : 2 ^ bits.length ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow ((word_bound ..).trans_le hp), Nat.testBit_lt_two_pow (hk.trans_le hp)]
  · intro h
    rintro ⟨a,i⟩ hm
    have hx := List.mem_zipIdx_iff_getElem?.mp hm
    have hi : i < bits.length := by
      by_contra! hg
      simp [List.getElem?_eq_none_iff.mpr hg] at hx
    have ha : bits[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hx)
    apply decide_eq_true
    change b (off+a) = (k.eval e).testBit i
    rw [← h, word_digit _ _ _ hi, ha]
    rfl

/-- If candidate `k` is marked, the reported binary count must equal `k`.
Counts beyond the range of the reported field are rejected. -/
def finishCount (base off cap : ℕ) (bits : List ℕ) : Stmt :=
  let k := NatExpr.index 0
  let flag := Prefix.flagTerm base cap (.lit cap) k
  .loop (.lit (cap+1)) (.ifEq (.sub k (.lit (min cap (2^bits.length-1)))) (.lit 0)
    (flag.implies (digitChecks off bits k)).guard flag.not.guard)

/-- The final one-hot row can contain a true bit only at the reported count. -/
theorem finishCount_checks (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (finishCount base off cap bits) e (fun b =>
      ∀ k ≤ cap, b (Prefix.address base cap cap k) = true → word (data off b) bits = k) := by
  apply Prefix.checks_congr (loop_checks (.lit (cap+1)) _ e (fun k b =>
    decide (b (Prefix.address base cap cap k) = true → word (data off b) bits = k)) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, NatExpr.eval, Nat.lt_succ_iff, decide_eq_true_eq]
  · intro k hk ops st v
    have hk' : k ≤ cap := Nat.le_of_lt_succ hk
    by_cases h : k < 2 ^ bits.length
    · have hle : k - min cap (2 ^ bits.length - 1) = 0 := by omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hle, ite_true, Term.value_guard]
      have hd := digitChecks_correct off bits (.index 0) (k::e) (lookup v) h
      have he : (Term.implies (Prefix.flagTerm base cap (.lit cap) (.index 0))
            (digitChecks off bits (.index 0))).eval (k::e) (lookup v) =
          decide (lookup v (Prefix.address base cap cap k) = true → word (data off (lookup v)) bits = k) := by
        apply Bool.eq_iff_iff.mpr
        cases hb : lookup v (Prefix.address base cap cap k) <;>
          simp [Term.implies, Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval] at hb ⊢ <;>
          simp [hb, hd, NatExpr.eval]
      rw [he]
    · have hne : k - min cap (2 ^ bits.length - 1) ≠ 0 := by
        have : 0 < (2:ℕ)^bits.length := Nat.pow_pos (by decide)
        omega
      have hbad : word (data off (lookup v)) bits ≠ k := by
        have := word_bound (data off (lookup v)) bits
        omega
      simp only [Stmt.expand, NatExpr.eval, List.getD_cons_zero, hne, ite_false, Term.value_guard]
      simp [Term.eval, Prefix.flagTerm, Prefix.address, NatExpr.eval, hbad]

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetSteps
section
/-! # Traversing privately repeated boxes for gadget counts and range checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- Number of factor occurrences, computed by multiplying sparse multiplicities. -/
def Directory.visitCount (D : Directory) : ℕ :=
  (D.blocks.map fun b => b.copies * b.factors.length).sum

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

private theorem foldl_checks {α : Type*} (xs : List α) (p : α → Bool) (f : Flags) :
    xs.foldl (fun s x => (⟨s.ok && p x, s.minus⟩ : Flags)) f =
      ⟨f.ok && xs.all p, f.minus⟩ := by
  induction xs generalizing f with
  | nil => simp
  | cons a xs ih => simp [ih, Bool.and_assoc]

/-- A compact box sweep checks every indexed occurrence and preserves its sign and bank. -/
theorem sweep_tests (body : FactorBody) (D : Directory) (e : List ℕ)
    (p : (ℕ → Bool) → Occurrence → ℕ → Prop)
    (h : ∀ f j off i env, Profile.Tests (body f j off i) env (fun b =>
      p b ⟨f,off.eval env,i.eval env⟩ (j.eval env))) :
    Profile.Tests (sweep body D.blocks 0) e (fun b => ∀ z ∈ D.occurrences.zipIdx, p b z.1 z.2) := by
  intro ops st v
  have hs := sweep_acts body D.blocks 0 e
    (fun b s z => (⟨s.ok && decide (p b z.1 z.2), s.minus⟩ : Flags)) h ops st v
  rw [D.blocks_visits] at hs
  rw [hs]
  simp only []
  rw [foldl_checks D.occurrences.zipIdx (fun z => decide (p (lookup v) z.1 z.2)) st]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

/-- A missing gadget entry has no identifier. A present one must lie in the
directory of announced counts. The ordinary factor scan also checks presence. -/
def rangeTerm (limit : ℕ) (off : NatExpr) : Factor → Term
  | .gadget ws rows => (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).not
  | _ => .lit true

/-- A range guard only removes an assignment with an actually selected out-of-range identifier. -/
theorem rangeTerm_correct (limit : ℕ) (f : Factor) (off copy : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (rangeTerm limit off f).eval e b =
      ((f.observe b (off.eval e) (copy.eval e)).bind Prod.snd).all (fun a => decide (a < limit)) := by
  cases f with
  | gadget ws rows =>
    have he : (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).eval e b =
        (rows[word b (ws.map (off.eval e + ·))]?).any (fun id => decide (limit ≤ id)) := by
      apply Bool.eq_iff_iff.mpr
      rw [rowTest_correct, tableWires_eval]
      cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    simp only [rangeTerm, Term.eval, he, Factor.observe]
    cases rows[word b (ws.map (off.eval e + ·))]? <;> simp
    rename_i a
    by_cases h : limit ≤ a <;> simp [h, show a < limit ↔ ¬ limit ≤ a by omega]
  | truth ws rows => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl
  | sign ws rows => simp [rangeTerm, Term.eval, Factor.observe]; cases rows[word b (ws.map (off.eval e + ·))]? <;> rfl
  | unary i p => simp [rangeTerm, Term.eval, Factor.observe]; split <;> rfl

/-- Scan the sparse boxes to reject every observed identifier outside the report list. -/
def Directory.rangeGuard (D : Directory) : Stmt :=
  sweep (fun f _ off _ => (rangeTerm D.reportedCounts.length off f).guard) D.blocks 0

/-- Exact semantics of the range check, including missing entries. -/
theorem Directory.rangeGuard_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.rangeGuard e (fun b => ∀ o ∈ D.occurrences,
      ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o _ =>
    ((o.factor.observe b o.offset o.copy).bind Prod.snd).all (fun a => decide (a < D.reportedCounts.length)) = true) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h o ho
      have hm : o ∈ D.occurrences.zipIdx.map Prod.fst := by simpa using ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
      exact h z hz
    · intro h z hz
      have hm : z.1 ∈ D.occurrences.zipIdx.map Prod.fst := List.mem_map.mpr ⟨z,hz,rfl⟩
      exact h z.1 (by simpa using hm)
  · intro f j off copy env ops st v
    rw [Term.value_guard, rangeTerm_correct _ f off copy]
    simp

namespace Gadget

/-- One sparse body of the count traversal. The prefix index and physical bit
offset vary with the lexical copy counter. -/
def stepBody (cap aux id : ℕ) : FactorBody := fun f idx off _ =>
  Prefix.stepGen 0 cap idx (factorSelect (.add (.lit aux) off) id (f.shift aux))

/-- The sparse traversal generates each and every transition of the rectangular count table. -/
theorem steps_checks (D : Directory) (cap aux id : ℕ) (e : List ℕ) :
    Profile.Tests (sweep (stepBody cap aux id) D.blocks 0) e (fun bank =>
      ∀ i < D.occurrences.length, Prefix.Step cap i
        ((D.occurrences[i]?).any (selected id (data aux bank)))
        (fun j k => bank (Prefix.address 0 cap j k))) := by
  apply Prefix.checks_congr (sweep_tests _ D e (fun b o idx => Prefix.Step cap idx
    (selected id (data aux b) o) (fun j k => b (Prefix.address 0 cap j k))) ?_)
  · intro b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h i hi
      have hm : (D.occurrences[i], i) ∈ D.occurrences.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
      simpa [List.getElem?_eq_getElem hi] using h (D.occurrences[i],i) hm
    · intro h z hz
      have he := List.mem_zipIdx_iff_getElem?.mp hz
      have hi : z.2 < D.occurrences.length := by
        by_contra! hf
        simp [List.getElem?_eq_none_iff.mpr hf] at he
      simpa [he] using h z.2 hi
  · intro f j off copy env
    apply Prefix.checks_congr (Prefix.stepGen_checks 0 cap j (factorSelect (.add (.lit aux) off) id (f.shift aux)) env)
    intro b
    rw [factorSelect_total id aux f off copy]

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0193x1
section


-- SOURCE OAI.Computability.BorderVNP.CellBoxCost
section
/-! # Actual private work of the factor, range and count-row scans

The scalar table is addressed by the original list of private wires. Bounds below separately
charge the number of table rows, the width of their keys, and the actual physical read addresses.
Repeated sites are charged exactly once for each visited copy and factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro


/-- Bound both the arity of each key and the number of stored rows. -/
def Factor.TableBound (f : Factor) (M : ℕ) : Prop :=
  match f with
  | .truth ws rs | .sign ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .gadget ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .unary .. => True

/-- Bound the literal wire addresses consulted by a factor at a particular copy. -/
def Factor.ReadBound (f : Factor) (off copy A : ℕ) : Prop :=
  match f with
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, off + w ≤ A
  | .unary w p => off + w ≤ A ∧ p.atBit copy 0 ≤ A

/-- Relocating the public use bit never changes table dimensions. -/
@[simp] theorem Factor.tableBound_shift (f : Factor) (aux M : ℕ) :
    (f.shift aux).TableBound M ↔ f.TableBound M := by cases f <;> rfl

/-- A bank prefix shifts the address bound of every original wire by its length. -/
theorem Factor.readBound_shift (f : Factor) (aux off copy A : ℕ) (h : f.ReadBound off copy A) :
    (f.shift aux).ReadBound (aux + off) copy (aux + A) := by
  cases f <;> simp only [Factor.shift, Factor.ReadBound, Port.atBit_shift, Nat.add_assoc,
    Nat.add_le_add_iff_left] at h ⊢ <;> exact h

/-- Uniform syntax-node bound for any pass, sign, range or gadget-ID test. -/
def factorNodeBound (M : ℕ) := (10*M+10)*(M+1)

theorem rowTest_member {α : Type} (as : List NatExpr) (p : α → Bool) (rs : List α)
    (t : Term) (h : t ∈ rs.zipIdx.filterMap (fun z => if p z.1 then some (wordIs as z.2) else none)) :
    ∃ j, t = wordIs as j := by
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp h
  split at hz
  · exact ⟨z.2, (Option.some.inj hz).symm⟩
  · contradiction

/-- Each selected row contributes at most one word equality and one disjunction node. -/
theorem rowTest_nodes_le {α : Type} (as : List NatExpr) (p : α → Bool) (rs : List α) :
    (rowTest as p rs).nodes ≤ rs.length*(10*as.length+2)+1 := by
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs as z.2) else none
  have hlen : ts.length ≤ rs.length := by
    exact (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hs := sum_map_le ts Term.nodes (10*as.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member as p rs t ht
    rw [Profile.wordIs_nodes])
  change (Term.any ts).nodes ≤ _
  rw [Term.nodes_any]
  calc
    _ ≤ ts.length*(10*as.length+2)+1 := by rw [show 10*as.length+2 = 10*as.length+1+1 by omega, Nat.mul_succ]; omega
    _ ≤ _ := by gcongr

private theorem row_nodes {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {M : ℕ} (h : ws.length ≤ M ∧ rs.length ≤ M) :
    (rowTest (tableWires off ws) p rs).nodes + 1 ≤ factorNodeBound M := by
  have hr := rowTest_nodes_le (tableWires off ws) p rs
  rw [show (tableWires off ws).length = ws.length by simp [tableWires]] at hr
  have hb := Nat.mul_le_mul h.2 (show 10*ws.length+2 ≤ 10*M+2 by omega)
  unfold factorNodeBound
  nlinarith

private theorem row_bounded {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (e : List ℕ) {A : ℕ} (h : ∀ w ∈ ws, off.eval e + w ≤ A) :
    (rowTest (tableWires off ws) p rs).Bounded e A := by
  apply Term.bounded_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ t ht
  apply Profile.wordIs_bounded
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact h _ hw

/-- Size of the positive-or-present factor test, including the unary-use equality. -/
theorem factorPass_nodes_le (off copy : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorPass off copy f).nodes ≤ factorNodeBound M := by
  cases f with
  | truth w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | sign w r | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun _ => true) r h)
  | unary w p => simp [factorPass, Term.nodes, factorNodeBound]; nlinarith

/-- Size of the sign parity test. -/
theorem factorSign_nodes_le (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSign off f).nodes ≤ factorNodeBound M := by
  cases f with
  | sign w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of one gadget selector, used in every generated count candidate. -/
theorem factorSelect_nodes_le (off : NatExpr) (id : ℕ) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSelect off id f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun x => decide (x = id)) r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of the test for an out-of-range identifier. -/
theorem rangeTerm_nodes_le (limit : ℕ) (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (rangeTerm limit off f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact row_nodes off w (fun x => decide (limit ≤ x)) r h
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- All reads of the factor-presence test are covered by its physical address bound. -/
theorem factorPass_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorPass off copy f).Bounded e A := by
  cases f with
  | truth w r => exact row_bounded off w id r e h
  | sign w r | gadget w r => exact row_bounded off w (fun _ => true) r e h
  | unary w p => exact (Term.bounded_equal ..).mpr h

/-- All reads of a sign table occur at its original wires. -/
theorem factorSign_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSign off f).Bounded e A := by
  cases f with
  | sign w r => exact row_bounded off w id r e h
  | _ => trivial

/-- The gadget-ID test is bounded even for a missing or out-of-range table row. -/
theorem factorSelect_bounded (off copy : NatExpr) (id : ℕ) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSelect off id f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (x = id)) r e h
  | _ => trivial

/-- The range test inspects only its actual private table wires. -/
theorem rangeTerm_bounded (limit : ℕ) (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (rangeTerm limit off f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (limit ≤ x)) r e h
  | _ => trivial

/-- One sign update costs the same five-symbol opcode as a guard. -/
theorem Term.work_sign_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.sign e ≤ guardCost A N := by
  have hw := t.work_guard_le e hA hN
  simpa only [sign, guard, work_seq, work_fixed, guardCost, Op.bits, List.length_cons, List.length_nil] using hw

/-- One box contributes its copy multiplicity times its one-copy row count. The
per-row hypothesis can use both the occurring factor and its absolute row number. -/
theorem BoxBlock.fragment_work_le (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ b.visits →
      j.eval env < start + b.visits.length → work (body f j off i) env ≤ C) :
    work (b.fragment start body) e ≤ b.visits.length*C := by
  rw [BoxBlock.length_visits, Nat.mul_assoc]
  apply work_loop_le
  intro i hi
  change i < b.copies at hi
  rw [work_sequence]
  simp only [List.map_map]
  apply (sum_map_le b.factors.zipIdx _ C ?_).trans_eq (by simp)
  intro z hz
  have hi' := List.mem_zipIdx_iff_getElem?.mp hz
  have hzlt : z.2 < b.factors.length := by
    by_contra! hh
    simp [List.getElem?_eq_none_iff.mpr hh] at hi'
  have hzmem : z.1 ∈ b.factors := List.mem_of_getElem? hi'
  apply h
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨z.1,hzmem,rfl⟩⟩
  · simp only [NatExpr.eval, List.getD_cons_zero, BoxBlock.length_visits]
    have hu : (i+1)*b.factors.length ≤ b.copies*b.factors.length := by gcongr; omega
    rw [Nat.succ_mul] at hu
    omega

/-- Aggregate any uniform per-occurrence work bound over the compact repeated-box sweep. -/
theorem sweep_work_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ bs.flatMap BoxBlock.visits →
      j.eval env < start + (bs.flatMap BoxBlock.visits).length → work (body f j off i) env ≤ C) :
    work (sweep body bs start) e ≤ (bs.flatMap BoxBlock.visits).length*C := by
  induction bs generalizing start with
  | nil => simp [sweep, work, Stmt.expand, stream]
  | cons b bs ih =>
    rw [sweep, work_seq, List.flatMap_cons, List.length_append, Nat.add_mul]
    apply Nat.add_le_add
    · apply b.fragment_work_le
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_left _ hz)
      simp only [List.flatMap_cons, List.length_append]; omega
    · apply ih
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_right _ hz)
      simp only [List.flatMap_cons, List.length_append, BoxBlock.length_visits]
      omega

/-- Bound a directory sweep by the privately expanded number of visited factors. -/
theorem Directory.sweep_work_le (D : Directory) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ D.occurrences →
      j.eval env < D.visitCount → work (body f j off i) env ≤ C) :
    work (sweep body D.blocks 0) e ≤ D.visitCount*C := by
  rw [D.visitCount_eq, ← D.blocks_visits]
  apply BorderVNP.CellSparse.sweep_work_le
  simpa only [D.blocks_visits, Nat.zero_add, D.visitCount_eq] using h

/-- Physical span and table dimensions for every occurrence, prior to adding a scratch bank. -/
def Directory.BoxBounds (D : Directory) (M A : ℕ) : Prop :=
  ∀ o ∈ D.occurrences, o.factor.TableBound M ∧ o.factor.ReadBound o.offset o.copy A

/-- Expanded work of the sign/presence scan, charging both tests on each row. -/
theorem factorSweep_work_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work (sweep (factorBody aux) D.blocks 0) e ≤ D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  have hA := f.readBound_shift aux _ _ _ hr
  have hM := (f.tableBound_shift aux M).mpr ht
  let physical := NatExpr.add (.lit aux) off
  have h₁ := Term.work_guard_le _ env (factorPass_bounded physical i (f.shift aux) env hA)
    (factorPass_nodes_le physical i (f.shift aux) hM)
  have h₂ := Term.work_sign_le _ env (factorSign_bounded physical i (f.shift aux) env hA)
    (factorSign_nodes_le physical (f.shift aux) hM)
  rw [factorBody, work_seq]
  change _ ≤ 2*guardCost (aux+A) (factorNodeBound M)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by simp [two_mul, guardCost])

/-- Expanded work of all gadget range checks. -/
theorem Directory.rangeGuard_work_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work D.rangeGuard e ≤ D.visitCount*guardCost A (factorNodeBound M) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  exact Term.work_guard_le _ _ (rangeTerm_bounded _ off i f env hr) (rangeTerm_nodes_le _ off f ht)

/-- All candidate prefix flags and gadget selectors are charged for every original row. -/
theorem Gadget.steps_work_le (D : Directory) (cap aux id : ℕ) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A)
    (ha : ∀ i ≤ D.visitCount, ∀ k ≤ cap, Prefix.address 0 cap i k ≤ aux + A) :
    work (sweep (stepBody cap aux id) D.blocks 0) e ≤
      D.visitCount*((cap+1)*guardCost (aux+A) (4*factorNodeBound M+19)) := by
  apply D.sweep_work_le
  intro f j off i env hz hj
  obtain ⟨ht,hr⟩ := h _ hz
  let physical := NatExpr.add (.lit aux) off
  have hn := factorSelect_nodes_le physical id (f.shift aux) ((f.tableBound_shift aux M).mpr ht)
  apply Prefix.stepGen_work_le _ _ _ _ _ _ _
  · exact factorSelect_bounded physical i id (f.shift aux) env (f.readBound_shift aux _ _ _ hr)
  · dsimp only [physical] at hn
    omega
  · exact fun k hk => ⟨ha _ hj.le k hk, ha _ hj k hk⟩

/-- Physical interpreter clock of the signed scan, including terminal dispatch. -/
theorem factorSweep_budget_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    budget ((sweep (factorBody aux) D.blocks 0).expand e) ≤
      5*(D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)))+2 :=
  (budget_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (factorSweep_work_le D aux e h)) _)

/-- Physical interpreter clock of the range scan, including terminal dispatch. -/
theorem Directory.rangeGuard_budget_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    budget (D.rangeGuard.expand e) ≤ 5*(D.visitCount*guardCost A (factorNodeBound M))+2 :=
  (budget_le _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (D.rangeGuard_work_le e h)) _)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellAuxSlabs
section
/-!
# Disjoint exhaustive auxiliary flag storage

A cell puts the finite flag slabs consecutively at the top of its value stack.
The row-major equivalence occupies exactly the sum of the slab sizes. Every
guessed bit belongs to a checked slab, including when some slab sizes vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.AuxSlabs

variable {n : ℕ}

/-- Starting stack offset of a slab, after all preceding slabs in row order. -/
def offset (size : Fin n → ℕ) (r : Fin n) : ℕ :=
  ∑ i : Fin r.val, size (Fin.castLE r.isLt.le i)

/-- The slab view of a single full physical flag vector. -/
def view (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (r : Fin n) (i : Fin (size r)) : Bool :=
  x (finSigmaFinEquiv ⟨r,i⟩)

/-- Pack all prescribed slab values into the unique physical bit vector. -/
def pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (k : Fin (∑ r, size r)) : Bool :=
  let q := (finSigmaFinEquiv (n := size)).symm k
  values q.1 q.2

/-- Natural-address reads from the prepended physical stack agree with the slab view. -/
theorem lookup_slab (size : Fin n → ℕ) (x : Fin (∑ r, size r) → Bool) (tail : List Bool)
    (r : Fin n) (i : Fin (size r)) :
    lookup (List.ofFn x ++ tail) (offset size r + i.val) = view size x r i := by
  rw [show offset size r + i.val = (finSigmaFinEquiv (n := size) ⟨r,i⟩).val from
    (finSigmaFinEquiv_apply (n := size) ⟨r,i⟩).symm]
  exact lookup_prefix x tail _

/-- All rows of the packed vector return exactly their stipulated flags. -/
theorem view_pack (size : Fin n → ℕ) (values : ∀ r, Fin (size r) → Bool) (r : Fin n) :
    view size (pack size values) r = values r := by
  funext i
  exact congrArg (fun (q : Σ r, Fin (size r)) => values q.1 q.2)
    ((finSigmaFinEquiv (n := size)).symm_apply_apply ⟨r, i⟩)

/-- Checking every slab fixes the entire vector, with no unexamined padding slots. -/
theorem valid_iff (size : Fin n → ℕ) (canonical : ∀ r, Fin (size r) → Bool)
    (valid : Fin n → Prop) (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (x : Fin (∑ r, size r) → Bool) :
    (∀ r, check r (view size x r)) ↔ (∀ r, valid r) ∧ x = pack size canonical := by
  constructor
  · intro h
    refine ⟨fun r => ((hcheck r _).1 (h r)).1, ?_⟩
    funext k
    obtain ⟨⟨r,i⟩, rfl⟩ := (finSigmaFinEquiv (n := size)).surjective k
    change view size x r i = view size (pack size canonical) r i
    rw [view_pack, ((hcheck r _).1 (h r)).2]
  · rintro ⟨h, rfl⟩ r
    exact (hcheck r _).2 ⟨h r, view_pack size canonical r⟩

open scoped Classical in
/-- The signed (or more general additive) sum over all slab guesses retains
one continuation value exactly when every original row is valid. -/
theorem sum_checked {M : Type*} [AddCommMonoid M] (size : Fin n → ℕ)
    (canonical : ∀ r, Fin (size r) → Bool) (valid : Fin n → Prop)
    (check : ∀ r, (Fin (size r) → Bool) → Prop)
    (hcheck : ∀ r y, check r y ↔ valid r ∧ y = canonical r)
    (weight : (Fin (∑ r, size r) → Bool) → M) :
    (∑ x, if ∀ r, check r (view size x r) then weight x else 0) =
      if ∀ r, valid r then weight (pack size canonical) else 0 := by
  classical
  by_cases h : ∀ r, valid r <;> simp [valid_iff size canonical valid check hcheck, h]

end CellSparse.AuxSlabs

namespace CellMacro

open scoped Classical

/-- Execute the actual guesses, checker, and deterministic flag disposal before
an arbitrary signed continuation. A forced vector contributes exactly once. -/
theorem value_uniqueBlock (n : ℕ) (canonical : Fin n → Bool) (test : Prop) (check : List Op)
    (ops : List Op) (f : Flags) (bank : List Bool)
    (hcheck : ∀ (x : Fin n → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ bank) =
        value tail ⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ (List.ofFn x ++ bank)) :
    value (List.replicate n .guess ++ check ++ discardBlock n ++ ops) f bank =
      if test then value ops f bank else 0 := by
  classical
  simp only [List.append_assoc]
  rw [value_guessBlock]
  have step (x : Fin n → Bool) :
      value (check ++ (discardBlock n ++ ops)) f (List.ofFn x ++ bank) =
        if test ∧ x = canonical then value ops f bank else 0 := by
    rw [hcheck]
    have hd := value_discardBlock (List.ofFn x) bank ops
      (⟨f.ok && decide (test ∧ x = canonical), f.minus⟩ : Flags)
    rw [List.length_ofFn] at hd
    rw [hd]
    by_cases h : test ∧ x = canonical
    · cases f
      simp [h]
    · simp [h, value_failed]
  simp_rw [step]
  by_cases h : test <;> simp [h]

/-- Sum over the actual internal wire guesses, followed by the exhaustive auxiliary
flag block. A successful continuation sees the original wire bank and its supplied
external suffix. Every rejected wire assignment contributes zero. -/
theorem value_wireAndAux (wires aux : ℕ)
    (canonical : (Fin wires → Bool) → Fin aux → Bool) (test : (Fin wires → Bool) → Prop)
    (check ops : List Op) (f : Flags) (external : List Bool)
    (hcheck : ∀ (w : Fin wires → Bool) (x : Fin aux → Bool) (tail : List Op),
      value (check ++ tail) f (List.ofFn x ++ (List.ofFn w ++ external)) =
        value tail ⟨f.ok && decide (test w ∧ x = canonical w), f.minus⟩
          (List.ofFn x ++ (List.ofFn w ++ external))) :
    value (List.replicate wires .guess ++ (List.replicate aux .guess ++ check ++ discardBlock aux ++ ops))
        f external =
      ∑ w, if test w then value ops f (List.ofFn w ++ external) else 0 := by
  rw [value_guessBlock]
  exact Finset.sum_congr rfl fun w _ =>
    value_uniqueBlock aux (canonical w) (test w) check ops f (List.ofFn w ++ external) (hcheck w)

end CellMacro

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileAux
section
/-!
# Exact summation of a profile checker's private guesses

The flag cube of each term occupies every address in its finite physical
slab. Its bits are forced by the selector word. The profile program can
therefore guess the entire slab, run its actual NAND guards, discard the
flags and continue, with signed multiplicity one on valid data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open scoped Classical
open CellMacro (Op)

/-- Row-major address of each private prefix flag. This is a bijection
onto the entire allocated contiguous auxiliary block. -/
def flagIndex (copies terms : ℕ) :
    (Fin terms × Fin (copies+1) × Fin (copies+1)) ≃ Fin (auxSize copies terms) :=
  ((Equiv.refl (Fin terms)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The physical address used by the checker is its slab base plus the
numeric row-major index, with the candidate count varying fastest. -/
theorem flagAddress (base copies terms : ℕ) (t : Fin terms) (i k : Fin (copies+1)) :
    Prefix.address (termBase base copies t) copies i k =
      base + (flagIndex copies terms (t, i, k)).val := by
  change base + t.val * ((copies + 1) * (copies + 1)) + i.val * (copies + 1) + k.val =
    base + (k.val + (copies + 1) * i.val + ((copies + 1) * (copies + 1)) * t.val)
  ring

/-- The single physical vector of all true prefix-count flags. -/
def canonicalAux (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (q : Fin (auxSize copies terms)) : Bool :=
  let z := (flagIndex copies terms).symm q
  decide (earlier bank s w z.1.val z.2.1.val = z.2.2.val)

/-- Each addressed bit in the canonical auxiliary word equals the corresponding flag. -/
theorem canonicalAux_at (bank : ℕ → Bool) (copies terms : ℕ) (s : Port) (w : ℕ)
    (t : Fin terms) (i k : Fin (copies+1)) :
    canonicalAux bank copies terms s w (flagIndex copies terms (t,i,k)) =
      decide (earlier bank s w t i = k) := by
  unfold canonicalAux
  rw [Equiv.symm_apply_apply]

/-- Characterization for a slab at any offset, including a profile row
embedded between other profile or gadget-count rows. -/
theorem accept_iff_aux (dataBank physical : ℕ → Bool) (base copies : ℕ) (s : Port) (w : ℕ)
    (hist : List ℕ) (routes : List Route) (x : Fin (auxSize copies hist.length) → Bool)
    (hx : ∀ q, physical (base + q.val) = x q) :
    Accept dataBank copies s w hist routes (bankFlags physical base copies) ↔
      profileValid dataBank copies s w hist routes ∧ x = canonicalAux dataBank copies hist.length s w := by
  have hg (t : Fin hist.length) (i k : Fin (copies+1)) :
      bankFlags physical base copies t i k = x (flagIndex copies hist.length (t,i,k)) := by
    rw [bankFlags, flagAddress base copies hist.length t i k, hx]
  rw [accept_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨t,i,k⟩, rfl⟩ := (flagIndex copies hist.length).surjective q
    rw [canonicalAux_at, ← hg]
    exact h t t.isLt i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl t ht i hi k hk
    let t' : Fin hist.length := ⟨t, ht⟩
    let i' : Fin (copies+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (copies+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg t' i' k').trans (canonicalAux_at ..)

/-- The checker sees the untouched original assignment after the prepended
slab and reads the guessed vector at its row-major addresses. -/
theorem accept_stack_iff (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (v : List Bool) (x : Fin (auxSize copies hist.length) → Bool) :
    Accept (data (auxSize copies hist.length) (lookup (List.ofFn x ++ v))) copies s w hist routes
        (bankFlags (lookup (List.ofFn x ++ v)) 0 copies) ↔
      profileValid (lookup v) copies s w hist routes ∧ x = canonicalAux (lookup v) copies hist.length s w := by
  have hd : data (auxSize copies hist.length) (lookup (List.ofFn x ++ v)) = lookup v :=
    funext (lookup_after_prefix x v)
  rw [hd]
  apply accept_iff_aux
  intro q
  rw [Nat.zero_add, lookup_prefix]

/-- The genuine signed machine value of the guessed block and compiled
profile guard, followed by a deterministic disposal and an arbitrary
continuation on the original wire bank. -/
theorem value_profileAux (copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route)
    (env : List ℕ) (ops : List Op) (f : CellMacro.Flags) (v : List Bool) :
    let n := auxSize copies hist.length
    CellMacro.value (List.replicate n .guess ++ (profileGen 0 n copies s w hist routes).expand env ++
      CellMacro.discardBlock n ++ ops) f v =
      if profileValid (lookup v) copies s w hist routes then CellMacro.value ops f v else 0 := by
  let n := auxSize copies hist.length
  apply CellMacro.value_uniqueBlock n (canonicalAux (lookup v) copies hist.length s w)
  intro x tail
  have hc := profileGen_checks 0 n copies s w hist routes env tail f (List.ofFn x ++ v)
  simpa only [n, accept_stack_iff] using hc

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0207x0
section


-- SOURCE OAI.Computability.BorderVNP.CellProfileAuxRow
section
/-!
# Private flag blocks with local scope

A sparse row guesses its own auxiliary block, checks the flags, then restores
the data bank before the next row. All following instructions, including
arbitrary further guesses, keep their original addressing convention.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- A local scratch block around a private checker, encoded using two loops.
The loop bodies have constant description length. -/
def localFlags (len : ℕ) (checker : Stmt) : Stmt :=
  .seq (.loop (.lit len) (.fixed .guess))
    (.seq checker (.loop (.lit len)
      (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))))

/-- The loops expand to the actual nondeterministic pushes and deterministic pops. -/
theorem expand_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    (localFlags len checker).expand env =
      List.replicate len .guess ++ checker.expand env ++ CellMacro.discardBlock len := by
  simp [localFlags, Stmt.expand, NatExpr.eval, CellMacro.discardBlock,
    List.flatMap_def, List.map_const', List.append_assoc]

/-- Allocating and discharging `len` flags adds exactly thirteen binary
instruction symbols per slot to the private stream. -/
theorem work_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    work (localFlags len checker) env = work checker env + 13 * len := by
  simp [localFlags, work_loop, NatExpr.eval, CellMacro.Op.bits, List.map_const']
  omega

/-- If passing flags imply validity, and a valid data bank has exactly one
passing finite flag vector, the scoped checker is an ordinary multiplicity-one
guard. It leaves both the sign and the original wire bank intact. -/
theorem localFlags_checks (len : ℕ) (checker : Stmt) (env : List ℕ)
    (aux pass : (ℕ → Bool) → Prop) (hchecker : Profile.Tests checker env aux)
    (hsound : ∀ (v : List Bool) (x : Fin len → Bool), aux (lookup (List.ofFn x ++ v)) → pass (lookup v))
    (hunique : ∀ v : List Bool, pass (lookup v) → ∃! x : Fin len → Bool, aux (lookup (List.ofFn x ++ v))) :
    Profile.Tests (localFlags len checker) env pass := by
  intro ops f v
  obtain ⟨canonical, he⟩ : ∃ canonical : Fin len → Bool, ∀ x : Fin len → Bool,
      aux (lookup (List.ofFn x ++ v)) ↔ pass (lookup v) ∧ x = canonical := by
    by_cases h : pass (lookup v)
    · obtain ⟨c, hc, hu⟩ := hunique v h
      exact ⟨c, fun x => ⟨fun hx => ⟨h, hu x hx⟩, fun ⟨_, hx⟩ => hx.symm ▸ hc⟩⟩
    · exact ⟨fun _ => false, fun x => by simp [h, mt (hsound v x) h]⟩
  rw [expand_localFlags, CellMacro.value_uniqueBlock len canonical (pass (lookup v))]
  · by_cases h : pass (lookup v)
    · cases f
      simp [h]
    · simp [h, CellMacro.value_failed]
  · intro x tail
    simpa only [he] using hchecker tail f (List.ofFn x ++ v)

/-- Compact scoped checker for a complete profile record. Auxiliary arrays
are never carried across a record boundary. -/
def profileRow (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  let len := Profile.auxSize copies hist.length
  localFlags len (Profile.profileGen 0 len copies selector w hist routes)

/-- Exact semantics of the scoped profile generator under arbitrary continuations. -/
theorem profileRow_checks (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (env : List ℕ) :
    Profile.Tests (profileRow copies selector w hist routes) env
      (fun bank => profileValid bank copies selector w hist routes) := by
  apply localFlags_checks _ _ _ _ _ (Profile.profileGen_checks 0 (Profile.auxSize copies hist.length) copies selector w hist routes env)
  · intro v x h
    exact ((Profile.accept_stack_iff copies selector w hist routes v x).mp h).1
  · intro v h
    let c := Profile.canonicalAux (lookup v) copies hist.length selector w
    refine ⟨c, (Profile.accept_stack_iff ..).mpr ⟨h, rfl⟩, ?_⟩
    intro x hx
    exact ((Profile.accept_stack_iff ..).mp hx).2

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuards
section
/-! # Multiplicity-one validation of sparse public wiring records

Profiles allocate and discharge their flags locally. Every row is checked on
the original wire assignment, including zero pins, range equalities and the
presence of each privately referenced site box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- One compact private guard for each kind of sparse public record. -/
def recordGuard (boxes : List (List Factor)) : Record → Stmt
  | .zero copies lanes p => zeroRow copies lanes p
  | .equal copies lanes p q => equalRow copies lanes p q
  | .profile copies s w hist routes => profileRow copies s w hist routes
  | .box id _ _ _ => (Term.lit (decide (id < boxes.length))).guard

/-- A sparse record contributes exactly its validity guard and restores all
data and sign slots before the following instruction stream. -/
theorem recordGuard_checks (boxes : List (List Factor)) (r : Record) (env : List ℕ) :
    Profile.Tests (recordGuard boxes r) env (fun bank => r.Valid boxes bank) := by
  cases r with
  | zero copies lanes p =>
    apply Prefix.checks_congr (zeroRow_correct copies lanes p env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact zero_checks_iff ..)
  | equal copies lanes p q =>
    apply Prefix.checks_congr (equalRow_correct copies lanes p q env)
    intro bank
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact equal_checks_iff ..)
  | profile copies s w hist routes => exact profileRow_checks copies s w hist routes env
  | box id base copies stride =>
    apply Prefix.checks_congr (term_checks (Term.lit (decide (id < boxes.length))) env)
    intro bank
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h : id < boxes.length),
      fun h => decide_eq_true (of_decide_eq_true h : (Record.box id base copies stride).Valid boxes bank)⟩

/-- The full descriptor stream for public record validity. -/
def Directory.recordGuards (D : Directory) := sequence (D.records.map (recordGuard D.boxes))

/-- Running all descriptor guards checks exactly the record clause in the
signed cell weight, preserving every subsequent continuation. -/
theorem Directory.recordGuards_checks (D : Directory) (env : List ℕ) :
    Profile.Tests D.recordGuards env (fun bank => ∀ r ∈ D.records, r.Valid D.boxes bank) := by
  apply Prefix.checks_congr (sequence_checks D.records (recordGuard D.boxes) env
    (fun r bank => decide (r.Valid D.boxes bank)) (fun r _ => recordGuard_checks D.boxes r env))
  intro bank
  exact Bool.eq_iff_iff.mpr (by simp)

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellRecordGuardsBudget
section
/-! # Private instruction budget for a sparse directory's public guards

The bound covers selector ranges, actual prefix-counter rows, compact route
comparisons, zero pins, equalities, box-presence tests, and the allocation and
disposal of local auxiliary bits. The dimension parameter bounds the public
record fields and number of records before expansion into private bytecode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Numeric fields affecting work in one public record. A box presence test
only checks its directory index, independently of its eventual contents. -/
def Record.GuardBound (M : ℕ) : Record → Prop
  | .zero c l p => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p
  | .equal c l p q => c ≤ M ∧ l ≤ M ∧ Profile.PortBound M p ∧ Profile.PortBound M q
  | .box .. => True
  | .profile c s w h rs => c ≤ M ∧ w ≤ M ∧ h.length ≤ M ∧ rs.length ≤ M ∧ Profile.PortBound M s ∧
      ∀ r ∈ rs, r.term ≤ M ∧ r.lanes ≤ M ∧ Profile.PortBound M r.original ∧ Profile.PortBound M r.compact

private theorem port_read_le {M i k : ℕ} {p : CellSparse.Port} (hp : Profile.PortBound M p)
    (hi : i ≤ M) (hk : k ≤ M) : p.atBit i k ≤ M + M*M + M*M := by
  obtain ⟨_,_,_⟩ := hp
  unfold Port.atBit
  gcongr

/-- The length of the working binary stream is bounded by the physical
instruction clock, including every unary offset. -/
theorem work_le_budget (s : Stmt) (env : List ℕ) : work s env ≤ budget (s.expand env) := by
  have h (ops : List Op) : (stream ops).length ≤ (ops.map Op.ticks).sum := by
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      have ho : o.bits.length ≤ o.ticks := by
        cases o <;> simp [Op.bits, Op.ticks]
        omega
      change (o.bits ++ stream ops).length ≤ o.ticks + (ops.map Op.ticks).sum
      rw [List.length_append]
      exact Nat.add_le_add ho ih
  exact (h _).trans (Nat.le_add_right _ _)

private theorem range_cost {M c l : ℕ} (hc : c ≤ M) (hl : l ≤ M) (t : Term) (env : List ℕ)
    (ht : t.nodes ≤ 9) (hread : ∀ i < c, ∀ k < l, t.Bounded (k::i::env) (M+M*M+M*M)) :
    work (.loop (.lit c) (.loop (.lit l) t.guard)) env ≤ 16000*(M+2)^9 := by
  let cost := 9*(M+M*M+M*M+9+20)+5
  have h := work_loop_le (.lit c) _ env (l*cost) (fun i hi =>
    work_loop_le (.lit l) _ (i::env) cost (fun k hk => Term.work_guard_le _ _ (hread i hi k hk) ht))
  change work _ env ≤ c*(l*cost) at h
  apply h.trans
  calc
    _ ≤ M*(M*cost) := by gcongr
    _ ≤ _ := by
      dsimp [cost]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

/-- A single bounded record uses at most degree-nine expanded bytecode length. -/
theorem recordGuard_work_le {M : ℕ} (boxes : List (List Factor)) (r : Record) (env : List ℕ)
    (hr : r.GuardBound M) : work (recordGuard boxes r) env ≤ 16000*(M+2)^9 := by
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    exact port_read_le hp (hi.le.trans hc) (hk.le.trans hl)
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    apply (Term.bounded_equal ..).mpr
    exact ⟨port_read_le hp (hi.le.trans hc) (hk.le.trans hl),
      port_read_le hq (hi.le.trans hc) (hk.le.trans hl)⟩
  | box id base c stride =>
    have h : work (recordGuard boxes (.box id base c stride)) env = 7 := rfl
    rw [h]
    have := Nat.one_le_pow 9 (M+2) (by omega)
    omega
  | profile c s w hist routes =>
    obtain ⟨hc, hw, hh, hr, hs, hroutes⟩ := hr
    let len := Profile.auxSize c hist.length
    have hlen : len ≤ (M+1)^3 := by
      change hist.length * ((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    have hb := Profile.budget_polynomial (base := 0) (off := len) env (Nat.zero_le _) hlen
      hc hw hh hr hs hroutes
    have hc' := (work_le_budget _ _).trans hb
    have hpow : (M+1)^3 ≤ (M+2)^9 :=
      (Nat.pow_le_pow_left (by omega : M+1 ≤ M+2) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    change work (localFlags len _) env ≤ _
    rw [work_localFlags]
    change work (Profile.profileGen 0 len c s w hist routes) env + 13*len ≤ _
    omega

/-- The sum of the expanded binary lengths of all public record guards. -/
theorem Directory.recordGuards_work_le (D : Directory) (env : List ℕ) (M : ℕ)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    work D.recordGuards env ≤ D.records.length * (16000*(M+2)^9) := by
  rw [Directory.recordGuards, work_sequence, List.map_map]
  exact sum_map_le D.records _ _ (fun r hr => recordGuard_work_le D.boxes r env (h r hr))

/-- The physical stack decoder's clock for all public record checks is polynomial
of degree ten in the bound on record count and fields. -/
theorem Directory.recordGuards_budget (D : Directory) (env : List ℕ) (M : ℕ) (hn : D.records.length ≤ M)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    budget (D.recordGuards.expand env) ≤ 80000*(M+2)^10 + 2 := by
  calc
    _ ≤ 5 * work D.recordGuards env + 2 := budget_le _
    _ ≤ 5 * ((M+2) * (16000*(M+2)^9)) + 2 := by
      have he := D.recordGuards_work_le env M h
      gcongr
      apply he.trans
      gcongr; omega
    _ = _ := by ring

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetAux
section
/-!
# Exact private counts of selected gadget positions

The cell counts every selected gadget ID over all physical factor occurrences.
The tally uses one flag for every prefix and candidate count and checks the
reported binary count against the active final flag. All slots in the guessed
square are forced by the original factor assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- The indicator of selecting this ID at an actual occurrence. -/
def matchAt (D : Directory) (id : ℕ) (bank : ℕ → Bool) (i : ℕ) : Bool :=
  (D.occurrences[i]?).any (selected id bank)

/-- A prefix of the tally is exactly the number of selected occurrences in the list prefix. -/
theorem count_prefix (D : Directory) (id : ℕ) (bank : ℕ → Bool) {n : ℕ} (hn : n ≤ D.occurrences.length) :
    Prefix.count (matchAt D id bank) n =
      ((D.occurrences.take n).map (selected id bank)).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < D.occurrences.length := hn
    rw [Prefix.count, ih hn'.le, ← List.take_concat_get' D.occurrences n hn']
    simp only [List.map_append, List.map_singleton, List.count_append, matchAt, List.getElem?_eq_getElem hn',
      Option.any_some]
    cases selected id bank D.occurrences[n] <;> simp

/-- The final counter is the count in the original ordered occurrence scan. -/
theorem count_matches (D : Directory) (id : ℕ) (bank : ℕ → Bool) :
    Prefix.count (matchAt D id bank) D.occurrences.length =
      (D.occurrences.map (selected id bank)).count true := by
  simpa using count_prefix D id bank le_rfl

/-- Initialization, prefix transitions, and the reported multiplicity at the sole active final
flag. The data bank begins at `off` behind the allocated flags. -/
def Accept (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) : Prop :=
  Prefix.Valid cap cap (matchAt D id (Profile.data off b)) (fun i k => b (Prefix.address 0 cap i k)) ∧
    ∀ k ≤ cap, b (Prefix.address 0 cap cap k) = true → word (Profile.data off b) bits = k

/-- The tally checker fixes every flag and compares the supplied count to its true value. -/
theorem accept_iff (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) :
    Accept cap off bits id D b ↔
      word (Profile.data off b) bits = Prefix.count (matchAt D id (Profile.data off b)) cap ∧
      ∀ i ≤ cap, ∀ k ≤ cap, b (Prefix.address 0 cap i k) =
        decide (Prefix.count (matchAt D id (Profile.data off b)) i = k) := by
  let m := matchAt D id (Profile.data off b)
  rw [Accept, Prefix.valid_iff]
  constructor
  · rintro ⟨h, final⟩
    have hc := Prefix.count_le m cap
    exact ⟨final (Prefix.count m cap) hc (by rw [h cap le_rfl _ hc]; simp [m]), h⟩
  · rintro ⟨h, flags⟩
    refine ⟨flags, fun k hk hf => ?_⟩
    rw [flags cap le_rfl k hk, decide_eq_true_eq] at hf
    exact h.trans hf

/-- Physical row-major index of each flag in the square. -/
theorem flagAddress (cap : ℕ) (i k : Fin (cap+1)) :
    Prefix.address 0 cap i k = (finProdFinEquiv (i,k)).val := by
  change 0 + i.val * (cap+1) + k.val = k.val + (cap+1) * i.val
  ring

/-- The unique exhaustive physical bit vector of gadget-prefix flags. -/
def canonicalAux (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (q : Fin ((D.occurrences.length+1)*(D.occurrences.length+1))) : Bool :=
  let cap := D.occurrences.length
  let z := (finProdFinEquiv (m := cap+1) (n := cap+1)).symm q
  decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)

private theorem canonicalAux_at (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (i k : Fin (D.occurrences.length + 1)) :
    canonicalAux D id bank (finProdFinEquiv (i,k)) = decide (Prefix.count (matchAt D id bank) i = k) := by
  exact congrArg (fun z : Fin (D.occurrences.length+1) × Fin (D.occurrences.length+1) =>
    decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)) (finProdFinEquiv.symm_apply_apply (i,k))

/-- Reading the prepended square agrees with the original wire assignment after it.
The report passes precisely when it is the selected count, with exactly one full
auxiliary vector. -/
theorem accept_stack_iff (D : Directory) (id : ℕ) (bits : List ℕ) (v : List Bool)
    (x : Fin ((D.occurrences.length+1)*(D.occurrences.length+1)) → Bool) :
    let cap := D.occurrences.length
    Accept cap ((cap+1)*(cap+1)) bits id D (lookup (List.ofFn x ++ v)) ↔
      word (lookup v) bits = (D.occurrences.map (selected id (lookup v))).count true ∧
        x = canonicalAux D id (lookup v) := by
  let cap := D.occurrences.length
  let b := lookup (List.ofFn x ++ v)
  have hd : Profile.data ((cap+1)*(cap+1)) b = lookup v := funext (lookup_after_prefix x v)
  have hg (i k : Fin (cap+1)) : b (Prefix.address 0 cap i k) = x (finProdFinEquiv (i,k)) := by
    rw [flagAddress]
    exact lookup_prefix x v _
  change Accept cap ((cap+1)*(cap+1)) bits id D b ↔ _
  rw [accept_iff, hd, count_matches]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext q
    obtain ⟨⟨i,k⟩, rfl⟩ := (finProdFinEquiv (m := cap+1) (n := cap+1)).surjective q
    rw [canonicalAux_at, ← hg]
    exact h i (Nat.le_of_lt_succ i.isLt) k (Nat.le_of_lt_succ k.isLt)
  · rintro rfl i hi k hk
    let i' : Fin (cap+1) := ⟨i, Nat.lt_succ_of_le hi⟩
    let k' : Fin (cap+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hg i' k').trans (canonicalAux_at ..)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetRows
section
/-! # Exact multiplicity-one compilation of announced gadget subtotals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

namespace Gadget

/-- Check a whole one-hot prefix table followed by the announced binary count. -/
def checker (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  .seq (Prefix.initGen 0 cap) (.seq (sweep (stepBody cap aux id) D.blocks 0) (finishCount 0 aux cap bits))

/-- The actual repeated-box traversal and binary comparison implement the auxiliary relation. -/
theorem checker_tests (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    let cap := D.occurrences.length
    Profile.Tests (checker D id bits) e (Accept cap ((cap+1)*(cap+1)) bits id D) := by
  unfold checker
  rw [D.visitCount_eq]
  apply Prefix.checks_congr (Prefix.seq_checks (Prefix.initGen_checks 0 _ e)
    (Prefix.seq_checks (steps_checks D _ _ id e) (finishCount_checks 0 _ _ bits e)))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Accept, Prefix.Valid, matchAt, and_assoc]

/-- The guessed scratch rectangle is local to one subtotal check. -/
def row (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  localFlags ((D.visitCount+1)*(D.visitCount+1)) (checker D id bits)

/-- No multiplicative factor is introduced by the auxiliary flags, even in a
sum with arbitrary following guards, signs, and guesses. -/
theorem row_checks (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) :
    Profile.Tests (row D id bits) e (fun b => word b bits = (D.occurrences.map (selected id b)).count true) := by
  unfold row
  rw [D.visitCount_eq]
  apply localFlags_checks _ _ _ _ _ (checker_tests D id bits e)
  · intro v x h
    exact ((accept_stack_iff D id bits v x).mp h).1
  · intro v h
    refine ⟨canonicalAux D id (lookup v), (accept_stack_iff D id bits v _).mpr ⟨h,rfl⟩, ?_⟩
    intro x hx
    exact ((accept_stack_iff D id bits v x).mp hx).2

end Gadget

/-- Reuse the original wire assignment for every reported gadget position. -/
def Directory.subtotalGuards (D : Directory) : Stmt :=
  sequence (D.reportedCounts.zipIdx.map fun z => Gadget.row D z.2 z.1)

private theorem map_count_true {α : Type*} (xs : List α) (p : α → Bool) :
    (xs.map p).count true = xs.countP p := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases h : p a <;> simp [h, ih]

/-- Every announced count equals the number of actually selected positions. -/
theorem Directory.subtotalGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.subtotalGuards e (fun b => ∀ a : Fin D.reportedCounts.length,
      D.occurrences.countP (selected a.val b) = word b D.reportedCounts[a]) := by
  apply Prefix.checks_congr (sequence_checks D.reportedCounts.zipIdx
    (fun z => Gadget.row D z.2 z.1) e (fun z b => decide (word b z.1 = (D.occurrences.map (selected z.2 b)).count true))
    (fun z _ => Prefix.checks_congr (Gadget.row_checks D z.2 z.1 e) (fun _ => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq])))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, map_count_true]
  constructor
  · intro h a
    have hm : (D.reportedCounts[a],a.val) ∈ D.reportedCounts.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem a.isLt)
    exact (h _ hm).symm
  · intro h z hz
    have he := List.mem_zipIdx_iff_getElem?.mp hz
    have hi : z.2 < D.reportedCounts.length := by
      by_contra! hf
      simp [List.getElem?_eq_none_iff.mpr hf] at he
    have hfield := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
    simpa [← hfield] using (h ⟨z.2,hi⟩).symm

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetBudget
section
/-! # Native bytecode clocks for announced gadget subtotals

A separate local flag square checks each announced count against the full
occurrence scan. These bounds charge its allocation and disposal, every prefix
candidate, all digit checks, and the unary offsets of reads into the physical bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- A node cap covering both the occurrence transition test and final reported digits. -/
def nodeCap (M B : ℕ) := 4*factorNodeBound M+19 + (10*B+4)

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

/-- Cost per ID, including both loops that allocate and discard the scratch flags. -/
def rowWork (cap M A B : ℕ) :=
  let s := (cap+1)*(cap+1)
  (cap+2)*((cap+1)*guardCost (s+A) (nodeCap M B))+13*s

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

/-- Private bytecode interpreter clock for every announced gadget subtotal combined. -/
theorem Directory.subtotalGuards_budget_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    budget (D.subtotalGuards.expand e) ≤ 25000*(M+2)^8+2 := by
  apply (budget_le _).trans
  change 5*work D.subtotalGuards e+2 ≤ _
  rw [show 25000 = 5*5000 by decide, Nat.mul_assoc]
  gcongr
  exact D.subtotalGuards_work_polynomial e h hc hr ha hbits

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSparseCompiled
section
/-! # Compiling a sparse private cell validator

The generated program guesses the private wire bank once. It checks each copy
of each site box, validates the advertised subtotals in binary, and returns
the signed sum of the passing assignments. Temporary one-hot banks contribute
exactly one extension of each passing assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- Both conditions on the list of advertised gadget counts. -/
def Directory.countGuards (D : Directory) : Stmt := .seq D.rangeGuard D.subtotalGuards

/-- The combined count check rejects unrecognized identifiers and verifies every announced subtotal. -/
theorem Directory.countGuards_checks (D : Directory) (e : List ℕ) :
    Profile.Tests D.countGuards e (fun b =>
      D.occurrences.all (selectedInRange D.reportedCounts.length b) = true ∧
        ∀ id : Fin D.reportedCounts.length, D.occurrences.countP (selected id.val b) = word b D.reportedCounts[id]) := by
  apply Prefix.checks_congr (Prefix.seq_checks (D.rangeGuard_checks e) (D.subtotalGuards_checks e))
  intro b
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, selectedInRange]

/-- Check an assignment to the cell's private and external wires. -/
def Directory.checkAssignment (D : Directory) : Stmt :=
  .seq D.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)

/-- For an arbitrary physical wire assignment and incoming sign and guard, the
compiled sparse checker evaluates to the exact signed weight of the cell. -/
theorem Directory.value_checkAssignment (D : Directory) (e : List ℕ) (f : Flags) (v : List Bool) :
    value (D.checkAssignment.expand e) f v = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) := by
  let wires := @decide (∀ r ∈ D.records, r.Valid D.boxes (lookup v)) (Classical.propDecidable _)
  let counts := @decide (D.occurrences.all (selectedInRange D.reportedCounts.length (lookup v)) = true ∧
    ∀ id : Fin D.reportedCounts.length,
      D.occurrences.countP (selected id.val (lookup v)) = word (lookup v) D.reportedCounts[id]) (Classical.propDecidable _)
  let g := D.factorFlags (lookup v) ⟨f.ok && wires, f.minus⟩
  have hdata : Profile.data 0 (lookup v) = lookup v := funext fun i => by simp [Profile.data]
  calc
    value (D.checkAssignment.expand e) f v =
        value ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e)
          ⟨f.ok && wires, f.minus⟩ v := by
      simpa only [checkAssignment, Stmt.expand, wires] using D.recordGuards_checks e
        ((sweep (factorBody 0) D.blocks 0).expand e ++ D.countGuards.expand e) f v
    _ = value (D.countGuards.expand e) g v := by
      simpa only [hdata, g, factorFlags] using factor_sweep D 0 e (D.countGuards.expand e) ⟨f.ok && wires,f.minus⟩ v
    _ = TeamTape.haltWeight (g.ok && counts) g.minus := by
      simpa only [List.append_nil, value, counts] using D.countGuards_checks e [] g v
    _ = TeamTape.haltWeight f.ok f.minus * D.weight (lookup v) :=
      D.weight_eq_signedGuards (lookup v) f wires counts (by simp [wires]) (by simp [counts])

/-- The sole private-wire guessing block followed by the complete sparse validator. -/
def Directory.program (D : Directory) (privateWires : ℕ) : Stmt :=
  .seq (.loop (.lit privateWires) (.fixed .guess)) D.checkAssignment

/-- Complete signed cell multiplicity, including every private wire exactly once. -/
theorem Directory.value_program (D : Directory) (privateWires : ℕ) (e : List ℕ) (external : List Bool) :
    value ((D.program privateWires).expand e) ⟨true,false⟩ external =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  have h : ((D.program privateWires).expand e) =
      List.replicate privateWires .guess ++ D.checkAssignment.expand e := by
    simp [program, Stmt.expand, NatExpr.eval, List.flatMap_def, List.map_const']
  rw [h, value_guessBlock]
  apply Finset.sum_congr rfl
  intro x _
  simp [D.value_checkAssignment, TeamTape.haltWeight]

/-- The finite stack instruction interpreter gives the same signed count when
supplied with the privately expanded stream and its verified execution budget. -/
theorem Directory.execute_program (D : Directory) (privateWires : ℕ) (external : List Bool) (t : ℕ)
    (h : budget ((D.program privateWires).expand []) ≤ t) :
    let ops := (D.program privateWires).expand []
    let start := ((⟨true,false⟩ : Flags), (.fetch : CellMacro.Phase))
    let input := bank (stream ops) external []
    VPVNP.RAMTape.StopsWithin code t start input ∧
      TeamStack.paths code negative t start input =
        ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  obtain ⟨hs,hv⟩ := execute ((D.program privateWires).expand []) ⟨true,false⟩ external t h
  exact ⟨hs,hv.trans (D.value_program privateWires [] external)⟩

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedCellAddressExecution
section
/-! # Private wire guessing with uniquely forced site staging words

The actual sparse bytecode guesses one flat vector. Splitting that vector at
the private wire end realizes a pair of compact vectors. Whenever all the
staging checks force one word at each site, the bytecode therefore sums the
original local table product once for each wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse CellMacro
open scoped Classical

private def splitGuess (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m+n) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i),fun i => f (Fin.natAdd m i))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    cases i using Fin.addCases <;> simp

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (aux : N.Site → ℕ)

/-- Local sparse bytecode sums precisely the product on the true shared wires, provided
its records check the site staging values and evaluate the constituent site tables. -/
theorem program_factor (dir : Directory) (table : N.Tables ℤ)
    (x : Fin (suppliedSize N cell c) → Bool)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (check : ∀ g a, dir.weight (lookup (bank N cell c aux g a x)) =
      if siteWords N cell c siteID aux a = expected g then factor N cell c edgeID portID table g x else 0)
    (env : List ℕ) :
    value ((dir.program (externalBase N cell c aux)).expand env) ⟨true,false⟩ (List.ofFn x) =
      ∑ g, factor N cell c edgeID portID table g x := by
  rw [Directory.value_program,externalBase,
    ← (splitGuess (guessedSize N cell c) (siteSize N cell c aux)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ g, ∑ a, dir.weight (lookup (List.ofFn (Fin.append g a) ++ List.ofFn x))) = _
  simp only [List.ofFn_fin_append,List.append_assoc]
  change (∑ g, ∑ a, dir.weight (lookup (bank N cell c aux g a x))) = _
  simp only [check]
  exact sum_staged N cell c siteID aux expected _

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileCompact
section
/-! # Public size of the serialized private profile generator

The descriptor stores syntax for each term and route. Its number of tags is independent
of the number of copies and of the number of lanes on a route. Numeric fields contribute
their binary lengths. Copy, candidate and lane repetitions are generated privately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

@[simp] theorem NatExpr.mass_weaken (a : NatExpr) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_weaken (a : Term) : a.weaken.mass = a.mass := by
  induction a <;> simp [weaken,mass, *]

@[simp] theorem Term.mass_equal (a b : Term) : (a.equal b).mass = 2*a.mass+2*b.mass+5 := by
  simp [equal,mass]; omega

@[simp] theorem Term.mass_any (xs : List Term) : (Term.any xs).mass = (xs.map Term.mass).sum+xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.mass] at ih ⊢; omega

namespace Prefix

@[simp] theorem mass_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).mass = 6+i.mass+k.mass := by
  simp [flagTerm,Term.mass,NatExpr.mass]; omega

/-- All rows reuse the same initialization program. -/
theorem initGen_mass_le (base cap : ℕ) : (initGen base cap).mass ≤ 300 := by
  let f := flagTerm base cap (.lit 0) (.index 0)
  have h := f.guard_mass_le
  have h' := f.not.guard_mass_le
  change 2+(3+f.guard.mass+f.not.guard.mass) ≤ 300
  simp [f,Term.mass,NatExpr.mass] at h h' ⊢
  omega

/-- A symbolic single-row check has fixed syntax outside the two copies of the
compiled match test. The size bound includes all gate expansion and temporary reads. -/
theorem stepGen_mass_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).mass ≤ 2000+160*i.mass+120*m.mass := by
  let k := NatExpr.index 0
  let a := rowTest base cap i.weaken k m.weaken (.lit false)
  let b := rowTest base cap i.weaken k m.weaken (flagTerm base cap i.weaken (.sub k (.lit 1)))
  have ha := a.guard_mass_le
  have hb := b.guard_mass_le
  change 2+(3+a.guard.mass+b.guard.mass) ≤ _
  simp only [a,b,k,rowTest,Term.mass_equal,Term.mass,mass_flagTerm,NatExpr.mass,
    Term.mass_weaken,NatExpr.mass_weaken] at ha hb ⊢
  omega

/-- Prefix initialization and all transitions occupy a single compact program even
when the number of prefix flags grows quadratically. -/
theorem generator_mass_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).mass ≤ 2500+120*(m (.index 0)).mass := by
  have h := initGen_mass_le base cap
  have h' := stepGen_mass_le base cap (.index 0) (m (.index 0))
  simp only [NatExpr.mass] at h'
  simp only [generator,Stmt.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

theorem mass_wordIs (as : List NatExpr) (j D : ℕ) (h : ∀ a ∈ as, a.mass ≤ D) :
    (wordIs as j).mass ≤ (10+2*D)*as.length+1 := by
  induction as generalizing j with
  | nil => simp [wordIs,Term.mass]
  | cons a as ih =>
    have he := ih (j/2) (fun b hb => h _ (.tail _ hb))
    have hf := h a List.mem_cons_self
    simp only [wordIs,Term.mass,Term.mass_equal,List.length_cons,Nat.mul_succ]; omega

private theorem mass_selector (off : ℕ) (p : Port) (w t depth : ℕ) :
    (selectTerm off p w t (.index depth)).mass ≤ 40*w+1 := by
  apply (mass_wordIs _ t 15 ?_).trans
  · simp
  · intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp [portExpr,Port.expr,NatExpr.mass]

private theorem mass_range (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).mass ≤ 600*(w+1)*(terms+1) := by
  let ts := (List.range terms).map fun t => selectTerm off s w t (.index 0)
  have h := (Term.any ts).guard_mass_le
  have ht := sum_map_le ts Term.mass (40*w+1) (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact mass_selector ..)
  have hl : ts.length = terms := by simp [ts]
  rw [Term.mass_any,hl] at h
  rw [hl] at ht
  change 2+(Term.any ts).guard.mass ≤ _
  nlinarith

private theorem mass_term (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).mass ≤ 6000*(w+1) := by
  let origin := termBase base copies t
  have h := generator_mass_le origin copies copies (selectTerm off s w t)
  have hs := mass_selector off s w t 0
  have hfin : ((if adv ≤ copies then flagTerm origin copies (.lit copies) (.lit adv)
      else .lit false).guard).mass ≤ 114 := by
    split <;> apply (Term.guard_mass_le _).trans <;> simp [Term.mass,NatExpr.mass]
  change 1+_+_ ≤ _
  dsimp only [origin] at h hfin
  omega

private theorem mass_route (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).mass ≤ 2000*(w+1) := by
  have h := (laneTest base off copies s w r).guard_mass_le
  have hs := mass_selector off s w r.term 2
  simp only [laneTest,Term.implies,Term.mass,Term.mass_equal,mass_flagTerm,NatExpr.mass,
    portExpr,Port.expr] at h
  have ht := (Term.lit (decide (r.term < terms))).guard_mass_le
  simp only [Term.mass] at ht
  simp only [routeGen,Stmt.mass,NatExpr.mass,laneTest,Term.implies,portExpr,Port.expr]; omega

/-- Static syntax is linear in the selector bit width and in the number of term
and route records, independently of copies, histogram counts and route lane counts. -/
theorem profileGen_mass_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).mass ≤ 10000*(w+1)*(hist.length+routes.length+1) := by
  have h₀ := mass_range off copies s w hist.length
  have h₁ := sum_map_le hist.zipIdx (fun p => (termGen base off copies s w p.2 p.1).mass)
    (6000*(w+1)) (fun p _ => mass_term ..)
  have h₂ := sum_map_le routes (fun r => (routeGen base off copies s w hist.length r).mass)
    (2000*(w+1)) (fun r _ => mass_route ..)
  simp only [List.length_zipIdx] at h₁
  simp only [profileGen,Stmt.mass,mass_sequence,List.map_map,Function.comp_def,List.length_map,List.length_zipIdx]
  nlinarith

/-- The actual public serialization has only logarithmic dependence on its largest
numeric field. The iteration counts themselves appear once in binary. -/
theorem profileGen_code_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    let P := profileGen base off copies s w hist routes
    P.code.length ≤ 10000*(w+1)*(hist.length+routes.length+1)*(2*P.field.size+10) :=
  (Stmt.code_length_le _).trans (Nat.mul_le_mul_right _ (profileGen_mass_le ..))

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellCompactFields
section
/-! # Bounding numeric fields in a compact profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every literal and lexical counter embedded in the Boolean test fits in the
given numerical bound. This measures syntax before private expansion. -/
def Term.Fields (M : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => a.field ≤ M
  | .paramBit a b => a.field ≤ M ∧ b.field ≤ M
  | .not a => a.Fields M
  | .and a b | .or a b => a.Fields M ∧ b.Fields M

theorem field_sequence_le (l : List Stmt) {M : ℕ} (hl : ∀ s ∈ l, s.field ≤ M) : (sequence l).field ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons s l ih => exact max_le (hl s List.mem_cons_self) (ih fun t ht => hl _ (.tail _ ht))

@[simp] theorem Term.fields_equal (a b : Term) (M : ℕ) : (a.equal b).Fields M ↔ a.Fields M ∧ b.Fields M := by
  simp [equal,Fields]

theorem Term.fields_any (ts : List Term) (M : ℕ) (h : ∀ a ∈ ts, a.Fields M) : (Term.any ts).Fields M := by
  induction ts with
  | nil => trivial
  | cons a ts ih => exact ⟨h a List.mem_cons_self,ih (fun t ht => h _ (.tail _ ht))⟩

theorem NatExpr.field_weaken_le (a : NatExpr) : a.weaken.field ≤ a.field + 1 := by
  induction a <;> simp [weaken,field] <;> omega

/-- Shift to the candidate-count scope, reserving one extra unit for its lexical
counter depth. -/
theorem Term.fields_weaken (a : Term) {M : ℕ} (ha : a.Fields M) : a.weaken.Fields (M+1) := by
  induction a with
  | lit _ => trivial
  | wire v => exact v.field_weaken_le.trans (Nat.succ_le_succ ha)
  | paramBit v i => exact ⟨v.field_weaken_le.trans (Nat.succ_le_succ ha.1),i.field_weaken_le.trans (Nat.succ_le_succ ha.2)⟩
  | not a ih => exact ih ha
  | and a b ih ih' | or a b ih ih' => exact ⟨ih ha.1,ih' ha.2⟩

/-- Compiler-generated temporary depths do not exceed the starting depth plus
the Boolean node count. All other numeric fields come from the test itself. -/
theorem Term.emit_field_le (t : Term) {d M : ℕ} (hm : t.Fields M) (hd : d+t.nodes ≤ M) :
    (t.emit d).field ≤ M := by
  induction t generalizing d with
  | lit _ => exact Nat.zero_le _
  | wire a => exact max_le (show d ≤ M by omega) hm
  | paramBit a b => exact max_le hm.1 hm.2
  | not a ih =>
    simp only [nodes] at hd
    exact max_le (ih hm (by omega)) (Nat.zero_le _)
  | and a b ha hb | or a b ha hb =>
    simp only [nodes] at hd
    have he := ha hm.1 (show d+a.nodes ≤ M by omega)
    have hf := hb hm.2 (show d+1+b.nodes ≤ M by omega)
    simp [emit,sequence,Stmt.field,flip,he,hf]

theorem Term.guard_field_le (t : Term) {M : ℕ} (hm : t.Fields M) (hn : t.nodes ≤ M) : t.guard.field ≤ M :=
  max_le (t.emit_field_le hm (by simpa using hn)) (Nat.zero_le _)

namespace Prefix

theorem flag_fields (base cap : ℕ) (i k : NatExpr) {M : ℕ} (hb : base ≤ M) (hc : cap+1 ≤ M)
    (hi : i.field ≤ M) (hk : k.field ≤ M) : (flagTerm base cap i k).Fields M := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

/-- Numeric fields in the prefix generator are bounded by its explicit origin,
dimension, selector fields and the selector's bounded temporary depth. -/
theorem generator_field_le (base copies cap : ℕ) (m : NatExpr → Term) (M : ℕ)
    (hb : base ≤ M+1) (hc : cap+1 ≤ M+1) (hj : copies ≤ M+1)
    (hm : (m (.index 0)).Fields M) (hn : 4*(m (.index 0)).nodes+19 ≤ M+1) :
    (generator base copies cap m).field ≤ M+1 := by
  have hz : (flagTerm base cap (.lit 0) (.index 0)).Fields (M+1) := flag_fields _ _ _ _ hb hc (Nat.zero_le _) (Nat.zero_le _)
  have hinit : (initGen base cap).field ≤ M+1 := by
    simp only [initGen,Stmt.field,NatExpr.field,max_le_iff]
    exact ⟨hc,⟨Nat.zero_le _,Nat.zero_le _⟩,
      (Term.guard_field_le _ hz (by simp)),
      (Term.guard_field_le _ hz (by simp [Term.nodes]; omega))⟩
  have test (prior : Term) (hp : prior.Fields (M+1)) (hs : prior.nodes = 1) :
      (rowTest base cap (.index 1) (.index 0) (m (.index 0)).weaken prior).guard.field ≤ M+1 := by
    apply Term.guard_field_le
    · simp only [rowTest, Term.fields_equal, Term.Fields]
      refine ⟨flag_fields _ _ _ _ hb hc ?_ (Nat.zero_le _),
        ⟨Term.fields_weaken _ hm,flag_fields _ _ _ _ hb hc (by change 1 ≤ M+1; omega) (Nat.zero_le _)⟩,
        Term.fields_weaken _ hm,hp⟩
      simp [NatExpr.field]
    · simp [rowTest,Term.nodes,hs]; omega
  have h₀ := test (.lit false) trivial rfl
  have h₁ := test (flagTerm base cap (.index 1) (NatExpr.sub (.index 0) (.lit 1))) (flag_fields _ _ _ _ hb hc
    (by change 1 ≤ M+1; omega) (by simp [NatExpr.field])) rfl
  simp only [generator,Stmt.field,max_le_iff,NatExpr.field,stepGen,NatExpr.weaken]
  exact ⟨hinit,hj,hc,⟨Nat.zero_le _,Nat.zero_le _⟩,h₀,h₁⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellProfileBinarySize
section
/-! # Logarithmic numeric fields of the sparse profile descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

theorem wordIs_fields (as : List NatExpr) (j B : ℕ) (h : ∀ a ∈ as, a.field ≤ B) :
    (wordIs as j).Fields B := by
  induction as generalizing j with
  | nil => trivial
  | cons a as ih =>
    exact ⟨(Term.fields_equal ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,ih _ (fun j hj => h _ (.tail _ hj))⟩

private theorem port_fields (off : ℕ) (p : Port) (i k : NatExpr) {B : ℕ} (ho : off ≤ B)
    (hp : PortBound B p) (hi : i.field ≤ B) (hk : k.field ≤ B) : (portExpr off p i k).field ≤ B := by
  simp [portExpr,Port.expr,NatExpr.field,ho,hp.1,hp.2.1,hp.2.2,hi,hk]

private theorem selectTerm_fields (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {B : ℕ}
    (ho : off ≤ B) (hp : PortBound B p) (hw : w ≤ B) (hi : i.field ≤ B) :
    (selectTerm off p w t i).Fields B := by
  apply wordIs_fields
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact port_fields _ _ _ _ ho hp hi ((List.mem_range.mp hk).le.trans hw)

private theorem flag_fields' (base cap : ℕ) (i k : NatExpr) {B : ℕ} (hb : base ≤ B) (hc : cap+1 ≤ B)
    (hi : i.field ≤ B) (hk : k.field ≤ B) : (flagTerm base cap i k).Fields B := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

private theorem portBound_mono {M B : ℕ} {p : Port} (h : PortBound M p) (hle : M ≤ B) : PortBound B p :=
  ⟨h.1.trans hle,h.2.1.trans hle,h.2.2.trans hle⟩

private theorem nodes_range (off : ℕ) (s : Port) (w terms : ℕ) :
    (Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).nodes ≤ maxNodes w terms := by
  rw [Term.nodes_any, List.length_map, List.length_range]
  have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
    (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
  simp only [List.length_map,List.length_range] at hh
  unfold maxNodes
  nlinarith

/-- The largest literal in the descriptor is bounded cubically by the numeric
cell scale. Scratch offsets are charged alongside original wire and flag offsets. -/
theorem profileGen_field_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3
  have hMB : M+3 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have ho : off ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hs' : PortBound B s := portBound_mono hs (by omega)
  have horig (t : ℕ) (ht : t ≤ M) : termBase base copies t ≤ B := by
    unfold termBase
    calc
      _ ≤ (M+1)^3+M*((M+1)*(M+1)) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hmax : maxNodes w hist.length ≤ B := by
    unfold maxNodes
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hrow : 4*(10*w+1)+19 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  change _ ≤ B+1
  refine max_le ?_ (max_le (field_sequence_le _ ?_) (field_sequence_le _ ?_))
  · apply Nat.le_succ_of_le
    apply max_le (hc.trans (by omega))
    apply Term.guard_field_le
    · apply Term.fields_any
      intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      exact selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _)
    · exact (nodes_range off s w hist.length).trans hmax
  · intro st hst
    obtain ⟨⟨adv,t⟩,hp,rfl⟩ := List.mem_map.mp hst
    have ht : t < hist.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    have hb := horig t (ht.le.trans hh)
    apply max_le
    · exact generator_field_le _ _ _ _ B hb.step (by omega) (by omega)
        (selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _))
        (by simp [selectTerm_nodes]; omega)
    · apply Nat.le_succ_of_le
      split <;> rename_i h <;> apply Term.guard_field_le
      · exact flag_fields' _ _ _ _ hb (by omega) (by change copies ≤ B; omega) (by change adv ≤ B; omega)
      · simp; omega
      · trivial
      · change 1 ≤ B; omega
  · intro st hst
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hst
    obtain ⟨ht,hl,hpo,hpc⟩ := hroute r hr
    have hb := horig r.term ht
    apply Nat.le_succ_of_le
    apply max_le (Term.guard_field_le (.lit _) trivial (by change 1 ≤ B; omega))
    refine max_le (show copies ≤ B by omega) (max_le (show copies+1 ≤ B by omega)
      (max_le (show r.lanes ≤ B by omega) (Term.guard_field_le _ ?_ ?_)))
    · simp only [laneTest,Term.implies,Term.Fields,Term.fields_equal]
      refine ⟨⟨selectTerm_fields _ _ _ _ _ ho hs' (by omega) (by change 2 ≤ B; omega),
        flag_fields' _ _ _ _ hb (by omega) (by change 2 ≤ B; omega) (by change 1 ≤ B; omega)⟩,?_,?_⟩
      · exact port_fields _ _ _ _ ho (portBound_mono hpo (by omega)) (by change 2 ≤ B; omega) (Nat.zero_le _)
      · exact port_fields _ _ _ _ ho (portBound_mono hpc (by omega)) (by change 1 ≤ B; omega) (Nat.zero_le _)
    · simp [laneTest,Term.implies,Term.nodes]; omega

/-- The public descriptor length is linear in its list of local terms and routes and
in the selector width, with only a binary-length factor for the potentially large
repeat counts and addresses. -/
theorem profileGen_binary_length_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).code.length ≤
      10000*(w+1)*(hist.length+routes.length+1)*(2*(100*(M+2)^3+1).size+10) := by
  apply (profileGen_code_le ..).trans
  gcongr
  exact Nat.size_le_size (profileGen_field_le hbase hoff hc hw hh hs hroute)

end CellSparse.Profile

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.CrossingBorderNetwork
section


/-!
# The border identity with a strict wire saving

For a fixed width, the orientation sum of the two explicitly numbered integral side
tables is the antipodal tensor. Replacing its first sides by independent balanced
approximations yields fixed, affordable three-junction networks. Border interpolation
and the selector charge then give an exact paid identity at a positive multiple of
the original width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- A pair of integer side tensors with `D` terminal groups and `p` bridge groups.
The orientation selects one terminal from each antipodal pair. -/
abbrev SidePair (D p m : ℕ) :=
  Bool → (Fin D → Bool) → (Fin D → Fin (2^m)) → (Fin p → Fin (2^m)) → ℤ

/-- Extend the integer entries to a field and collect the two types of ports into one tensor. -/
def fieldSide (K : Type*) [Field K] (B : SidePair D p m)
    (left : Bool) (o : Fin D → Bool) (labels : (Fin D ⊕ Fin p) → Fin (2^m)) : K :=
  B left o (fun i ↦ labels (.inl i)) (fun i ↦ labels (.inr i))

/-- An exact sum of fused two-side integer contractions, before extension to a field. -/
def IsAntipodalDecomposition (B : SidePair D p m) : Prop :=
  ∀ x y, (∑ o, ∑ j, B true o (sideInputs o x y) j * B false o (sideInputs o y x) j) =
    ∏ i, if x i = y i then 1 else 0

/-- The integral mixed-radix side as a field-valued tensor on the terminal and bridge parties. -/
noncomputable abbrev scalarSide (K : Type*) [Field K] (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (D : ℕ) :=
  fieldSide K (fun left ↦ sideTable w num left D)

/-- Contracting the integral fused sides on bit-word ports gives the antipodal tensor
after any change of characteristic. -/
theorem sidesContraction_fieldSide (B : SidePair D p m) (hB : IsAntipodalDecomposition B) :
    sidesContraction (fieldSide K B true) (fieldSide K B false) =
      antipodalTensor K D m := by
  classical
  funext x
  let X (i : Fin D) := cableLabels m (x (i,true))
  let Y (i : Fin D) := cableLabels m (x (i,false))
  have h := congrArg (Int.castRingHom K) (hB X Y)
  simp only [map_sum, map_mul, map_prod, apply_ite, map_one, map_zero] at h
  have hL (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B true o (junctionLabels m o x j) =
        (B true o (sideInputs o X Y) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho]
  have hR (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B false o (junctionLabels m (fun i ↦ !o i) x j) =
        (B false o (sideInputs o Y X) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho] <;> rfl
  unfold sidesContraction
  simp_rw [hL, hR]
  have heq : (∏ i, if X i = Y i then (1 : K) else 0) = antipodalTensor K D m x := by
    rw [Fintype.prod_boole]
    simp only [X, Y, Equiv.apply_eq_iff_eq, antipodalTensor, eq_comm]
  rw [← heq, ← h]
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Section 4.4, including the actual fixed topologies, the finite term count,
antipodal placement and bit-cable cost. The hypothesis is exactly the balanced
border approximation (4.3) of each of the first sides. -/
theorem antipodal_border_networks_of_decomposition (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ (D + (D + p)) ∧
      ∃ N : Fin L → Network D (Fin D × Bool) (fun _ ↦ m),
        (∀ i, (N i).PlacedAt antipodalPosition) ∧
        (∀ i, (N i).cost ≤ 2 * D * m - m/500) ∧
        antipodalTensor K D m ∈ imageClosure
          (Set.range fun T : ∀ i, (N i).Tables K ↦ ∑ i, (N i).value (T i)) := by
  classical
  obtain ⟨g, hcost⟩ := exists_balancedPlacements hD hp hlarge hrank
  let e := (Fintype.equivFin (LayoutIndex D p)).symm
  let N (i : Fin (Fintype.card (LayoutIndex D p))) := g.net m r (e i)
  have h := split_contraction_mem_closure (fieldSide K B true)
    (fieldSide K B false) hA g
  rw [sidesContraction_fieldSide B hB] at h
  refine ⟨_, card_layoutIndex_pos (D := D) (p := p) (by omega), card_layoutIndex_le D p,
    N, fun _ _ ↦ rfl, fun i ↦ hcost (e i), imageClosure_mono ?_ h⟩
  rintro _ ⟨tab, rfl⟩
  refine ⟨fun i ↦ tab (e i), ?_⟩
  funext x
  simp only [Finset.sum_apply]
  exact e.sum_comp fun i ↦ (g.net m r i).value (tab i) x

/-- Choosing the dimension constant as on page 14 pays for the broadcast selector.
The resulting finite identity is exact over the same field as the approximations. -/
theorem paidIdentity_of_decomposition (hm : 0 < m) (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨L, hL, hcount, N, hplace, hcost, hclosure⟩ :=
    antipodal_border_networks_of_decomposition B hB hD hp hlarge hrank hA
  exact paidIdentity_of_border (by omega) hL N (fun T ↦ T) hclosure hplace hcost
    (strict_selector_budget hm hD hp hc hdir hcount hL le_rfl)

/-- Application to the manuscript’s mixed-radix encoding of the integral side tables. -/
theorem paidIdentity_of_balanced_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (hD : 441 ≤ D) (hp : (bridgePorts m D : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, scalarSide K w num D true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (bridgePorts m D)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (fun left ↦ sideTable w num left D)
    (sideTable_identity hm w num D) hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0180x1
section


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionBinary
section
/-!
# Binary fields for a uniformly checkable fused cut

Each mode and the final occupation rank get their own fixed-width binary
field. This costs at most two extra base-`2^m` ports when `D ≤ m`, and each
field bit can then be checked at a single fixed position on a bridge port.
The exact mixed-radix encoding is given in `CrossingFusionTables`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP VPVNP.Crossing Filter
open scoped Topology

/-- The actual dynamic-programming numbering used in the checkable side tables. -/
def rankedStates : StateNumbering := fun E => (StateIndex.energyStateEquiv E).symm

/-- One bit position for a mode label or for the final occupation-state rank. -/
abbrev CutBit (d M s : ℕ) := (Fin d × Fin (Nat.clog 2 M)) ⊕ Fin (Nat.clog 2 s)

private theorem clog_lt (a : ℕ) (ha : 0 < a) :
    (Nat.clog 2 a : ℝ) < Real.logb 2 a + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha))

/-- At the manuscript's direction count the field-wise padding requires at
most two extra bridge ports. -/
theorem binary_capacity {m d : ℕ} (hm : 0 < m) (hd : d ≤ m) :
    d * Nat.clog 2 (2*leastEnergy m) + Nat.clog 2 (stateCountAt (d*leastEnergy m)) ≤
      (bridgePorts m d + 2)*m := by
  let H := leastEnergy m
  have hH : 0 < H := (leastEnergy_spec m).1
  have h₁ := (clog_lt (2*H) (by omega)).le
  have h₂ := (clog_lt (stateCountAt (d*H)) (VPVNP.Crossing.cutoffCount_pos _)).le
  have h₃ := Nat.le_ceil (((d:ℝ)*Real.logb 2 (2*(H:ℝ))+Real.logb 2 (stateCountAt (d*H)))/m)
  have h₄ := (div_le_iff₀ (show (0:ℝ)<m by exact_mod_cast hm)).mp h₃
  change _ ≤ (bridgePorts m d : ℝ) * m at h₄
  push_cast at h₁
  have hdm : (d:ℝ) ≤ m := by exact_mod_cast hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact_mod_cast (show (d:ℝ)*(Nat.clog 2 (2*H):ℝ) + Nat.clog 2 (stateCountAt (d*H)) ≤
      (bridgePorts m d+2:ℝ)*m by nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        h₂, h₄, hdm, hm1])

/-- Contiguous placement of the individual fields across the bridge ports. -/
def cutBitAddress {d M s p m : ℕ} (fits : d * Nat.clog 2 M + Nat.clog 2 s ≤ p*m) :
    CutBit d M s ↪ Fin p × Fin m :=
  ((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).toEmbedding).trans
    (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- The bit selected by a field coordinate in the modes and the occupation rank. -/
def cutValueBit {d M s : ℕ} (v : (Fin d → Fin M) × Fin s) : CutBit d M s → Bool
  | .inl (i,b) => (v.1 i).val.testBit b.val
  | .inr b => v.2.val.testBit b.val

private theorem fin_testBits_injective (t : ℕ) :
    Function.Injective (fun a : Fin t => fun b : Fin (Nat.clog 2 t) => a.val.testBit b.val) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < Nat.clog 2 t
  · exact congrFun hij ⟨b,hb⟩
  · have h := (Nat.le_pow_clog Nat.one_lt_two t).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le h), Nat.testBit_eq_false_of_lt (j.isLt.trans_le h)]

private theorem cutValueBit_injective {d M s : ℕ} :
    Function.Injective (cutValueBit (d := d) (M := M) (s := s)) := by
  intro u v h
  apply Prod.ext
  · funext i
    apply fin_testBits_injective M
    exact funext (fun b => congrFun h (.inl (i,b)))
  · apply fin_testBits_injective s
    exact funext (fun b => congrFun h (.inr b))

/-- The bridge tuple seen by the two tensors, with zeroes at all unused bit
positions. The embedding is fixed before either tensor is evaluated. -/
noncomputable def binaryBridge {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) : Fin p → Fin (2^m) := fun a =>
  (RAMSerialization.wordBits m).symm (fun b => Function.extend addr (cutValueBit v) (fun _ => false) (a,b))

/-- Checking an occupied bridge position reads exactly its original bit. -/
theorem binaryBridge_bit {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (b : CutBit d M s) :
    ((binaryBridge addr v (addr b).1).val).testBit (addr b).2.val = cutValueBit v b := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact addr.injective.extend_apply _ _ _

/-- Bits outside the fields are zero and do not supply extra encodings. -/
theorem binaryBridge_unused {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (a : Fin p × Fin m) (h : a ∉ Set.range addr) :
    ((binaryBridge addr v a.1).val).testBit a.2.val = false := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact Function.extend_apply' _ _ _ h

/-- There is at most one internal mode sequence and occupation rank for a given bridge word. -/
theorem binaryBridge_injective {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m) :
    Function.Injective (binaryBridge addr) := by
  intro u v huv
  apply cutValueBit_injective
  funext b
  rw [← binaryBridge_bit addr u b, ← binaryBridge_bit addr v b, huv]

/-- Sum of a product of two zero-padded tables along a common injective port encoding. -/
theorem sum_padded_tables {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (a b : I → ℤ) :
    (∑ j, Function.extend e a (fun _ => 0) j * Function.extend e b (fun _ => 0) j) =
      ∑ i, a i * b i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, zero_mul]

/-- The side table with bit fields, expressed directly on the canonical state
numbering and padded by zero on unavailable bridge words. -/
noncomputable def binarySide {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (u : Fin p → Fin (2^m)) : ℤ :=
  Function.extend (binaryBridge addr) (fun v =>
    fusedSide (numberedStep w rankedStates) left d b x v.1 v.2) (fun _ => 0) u

/-- The cut tensor identity with the explicit state-ranking algorithm and binary fields. -/
theorem binarySide_identity {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, binarySide w addr true b (sideInputs b x y) u *
      binarySide w addr false b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w rankedStates)]
  apply Finset.sum_congr rfl
  intro b _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  change (∑ u, Function.extend e _ _ u * Function.extend e _ _ u) = _
  rw [sum_padded_tables, Fintype.sum_prod_type]

/-- Two extra ports still leave the displacement margin from §4.4 at every
sufficiently large width. -/
theorem binary_bridge_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m ∧
      ((bridgePorts m (directions c₀ m) + 2 : ℕ):ℝ) ≤ 21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  have htwo : Tendsto (fun m : ℕ => (2:ℝ) / Real.sqrt (directions c₀ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hd))
  have h := (bridgePorts_limit hd hm).add htwo
  rw [add_zero] at h
  filter_upwards [hm, h.eventually_lt_const (by norm_num : (1:ℝ)<21/20), hd.eventually_gt_atTop 0]
    with m hdm hlim hdpos
  rw [← add_div] at hlim
  refine ⟨hdm, ?_⟩
  push_cast
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hdpos))).mp hlim).le

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingBinaryBorderNetwork
section
/-!
# Border shortening for the binary-field encoding of the fused sides

The state rank and crossing modes may occupy separately rounded binary fields.
The concrete decoding identity uses the dynamic-programming state numbering and
still gives an exact antipodal contraction. The two extra padded bridge groups
are charged in the same width estimate as the mixed-radix construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- Independent approximations of the explicitly checkable binary first sides produce
an exact shortening identity after one tensor power. -/
theorem paidIdentity_of_binary_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (binarySide w addr) (binarySide_identity w addr)
    hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFromApproximation
section
/-!
# From an exceptional border approximation to a fixed shortening

All wire-width, dimension, group and rank estimates hold simultaneously from
one absolute length threshold. At any such length where the fused signed
programs are projections of the universal polynomial, a circuit meeting
(4.2) supplies a fixed paid antipodal identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing
universe u

open Filter MvPolynomial VPVNP

/-- The two-padded-port encoding of the side programs, specialized by honest
variable-or-scalar projections of the signed universal source. -/
def HasBinarySideProjections (K : Type*) [Field K] (n m D : ℕ) : Prop :=
  let p := bridgePorts m D + 2
  ∃ (w : WireStates (leastEnergy m) (2^m))
      (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m),
    ∀ o : Fin D → Bool, ∃ φ : Projection K (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial (fieldSide K (binarySide w addr) true o)

private theorem alphabet_le_source {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    2 ^ width c n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn'
  have hm : (width c n : ℝ) ≤ Real.logb 2 n :=
    (Nat.floor_le (mul_nonneg hc.le hl)).trans (mul_le_of_le_one_left hl hc1)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm
  rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)] at hp
  exact_mod_cast hp

private theorem group_count_le_alphabet {D p m : ℕ} (hD : 441 ≤ D) (hdm : D ≤ m)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) : D + p ≤ 2^m := by
  have hr : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  have hpr : (p : ℝ) ≤ D := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (D:ℝ)),
      Real.mul_self_sqrt (Nat.cast_nonneg D), Real.sqrt_nonneg (D:ℝ)]
  have hpd : p ≤ D := by exact_mod_cast hpr
  have hm : 2 * m ≤ 2^m := by
    cases m with
    | zero => norm_num
    | succ k => rw [pow_succ]; have h := Nat.lt_two_pow_self (n := k); omega
  omega

/-- Numerical estimates needed for the placement, valid at every sufficiently large
input length and with the same bounds for all orientations and scalar fields. -/
theorem eventual_layout_dimensions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      let p := bridgePorts m D + 2
      0 < m ∧ 441 ≤ D ∧ D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D ∧
        100 ≤ (m : ℝ) * Real.sqrt D ∧ D + p ≤ n ∧ 2^m ≤ n := by
  have hm := tendsto_width h₁
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hroot.const_mul_atTop h₀)
  filter_upwards [hm.eventually (binary_bridge_eventual h₀),
    (hd.comp hm).eventually_ge_atTop 441, hm.eventually_ge_atTop 100,
    eventually_gt_atTop (0 : ℕ)] with n hcap hD hm' hn
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  change D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D at hcap
  change 441 ≤ D at hD
  change 100 ≤ m at hm'
  have hq := alphabet_le_source h₁ hc₁ hn
  refine ⟨by omega, hD, hcap.1, hcap.2, ?_, (group_count_le_alphabet hD hcap.1 hcap.2).trans hq, hq⟩
  have hrootD : 1 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ D by omega))
  exact (show (100:ℝ) ≤ m by exact_mod_cast hm').trans (le_mul_of_one_le_right (Nat.cast_nonneg m) hrootD)

/-- Applying degree-component approximation, (4.3), the actual rank-bounded networks
and their selector charge at the same length. In particular, all three parameters
`m,D,t` of the resulting fixed shortening are positive and `D≥2`. -/
theorem eventually_paidIdentity_of_small_approximation {c₀ c₁ : ℝ}
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) (hc₀ : 6 * c₀ ^ 2 < 1/500) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
        (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  filter_upwards [eventual_layout_dimensions h₀ h₁ hc₁, eventually_splitWidth_le h₀ h₁] with n hg hr
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hD, _, hp, hlarge, hℓ, hq⟩ := hg
  change 441 ≤ D at hD
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  change ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
    (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
    geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
    2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m))
  intro K _ hprojection s hs happrox
  obtain ⟨w, addr, hproj⟩ := hprojection
  let r := splitWidth n (D+p) (2^m) s
  have hR : (r : ℝ) ≤ (2:ℝ)^(1/50 * m * Real.sqrt D) := by
    have h := hr (D+p) (2^m) s hℓ hq (show (s : ℝ) ≤ (2:ℝ)^((m * Real.sqrt D)/100) by
      convert hs using 2; ring)
    convert h using 2; ring
  have hA (o : Fin D → Bool) : fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r) := by
    obtain ⟨φ, hφ⟩ := hproj o
    have hcard : 3 ≤ Fintype.card (Fin D ⊕ Fin p) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    simpa only [r, Fintype.card_sum, Fintype.card_fin] using
      Pstar_projection_balancedCutSums _ φ hφ hcard happrox
  have hdir : (D : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  obtain ⟨t, ht, he⟩ := paidIdentity_of_binary_sides hm w addr hD hp hlarge hR hA hc₀ hdir
  exact ⟨by omega, t, Nat.mul_pos ht hm, he⟩

end Crossing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamBurstProbeStepWords
section
/-! # Fixed-width address and tick increments for a team's burst probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

/-- The successor of a RAM word, including wraparound at the top address. -/
def next (a : Word w) : Word w := Fin.ofNat (2^w) (a.val+1)

def scan : Routine Bool (Bool ⊕ (Bool × Bool)) where
  entry := .inl true
  code
    | .inl carry => .pop false fun b => b.map fun d => .inr (d ^^ carry, d && carry)
    | .inr (bit, carry) => .push true bit (some (.inl carry))

private def bank (word tmp : List Bool) : Stacks Bool
  | false => word
  | true => tmp

private theorem scan_runs (carry : Bool) (xs tmp : List Bool) :
    StackRuns scan.standalone (2*xs.length+1) (some (.inl carry)) (bank xs tmp) none
      (bank [] ((UnaryWord.incScan carry xs).1.reverse ++ tmp)) := by
  have update (a b v : List Bool) (i : Bool) : Function.update (bank a b) i v =
      (if i then bank a v else bank v b) := by funext j; cases i <;> cases j <;> rfl
  induction xs generalizing carry tmp with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [bank, update, List.head?_nil, List.tail_nil, Option.map_none,
      Bool.false_eq_true, ↓reduceIte, UnaryWord.incScan, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simpa only [bank, update, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.head?_cons,
      Option.map_some, UnaryWord.incScan, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b && carry) ((b ^^ carry)::tmp)

def small : FiniteRoutine Bool :=
  (FiniteRoutine.ofRoutine scan).followedBy (EvaluatorRadixDivision.reverseOnto true false)

private theorem small_runs (xs : List Bool) :
    small.Runs (4*xs.length+2) (bank xs []) (bank (UnaryWord.incScan true xs).1 []) := by
  let y := (UnaryWord.incScan true xs).1
  have first : (FiniteRoutine.ofRoutine scan).Runs (2*xs.length+1) (bank xs []) (bank [] y.reverse) := by
    change StackRuns scan.standalone _ (some (.inl true)) _ none _
    simpa only [List.append_nil] using scan_runs true xs []
  have last := EvaluatorRadixDivision.reverseOnto_runs (src := true) (dst := false) (by decide)
    (bank [] y.reverse) (bank y []) rfl (by simp [bank]) (fun k h h' => by cases k <;> contradiction)
  have hl : y.length = xs.length := UnaryWord.incScan_length ..
  simpa only [small, bank, List.length_reverse, hl,
    show 2*xs.length+1+(2*xs.length+1) = 4*xs.length+2 by omega] using first.followedBy last

def counters (word tmp : K) : Bool → K
  | false => word
  | true => tmp

/-- Scan a word with one carry bit and reverse the result back onto its original stack. -/
def increment (word tmp : K) : FiniteRoutine K := small.onPorts (counters word tmp)

/-- The fixed-width increment uses four stack operations per bit, independent of overflow. -/
theorem increment_runs (word tmp : K) (hne : word ≠ tmp) (s : Stacks K) (a : Word w)
    (hx : s word = wordBits a) (ht : s tmp = []) :
    (increment word tmp).Runs (4*w+2) s (Function.update s word (wordBits (next a))) := by
  let y := (UnaryWord.incScan true (wordBits a)).1
  have hl : y.length = w := (UnaryWord.incScan_length ..).trans (length_wordBits _)
  have hv : TapeWord.value y < 2^w := hl ▸ TapeWord.value_lt y
  have hy : y = wordBits (next a) := by
    apply TapeWord.eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [← Nat.mod_eq_of_lt hv, TapeWord.value_wordBits, next, Fin.val_ofNat]
    have h := congrArg (· % (2^w)) (UnaryWord.incScan_value true (wordBits a))
    simpa only [length_wordBits, Nat.add_mul_mod_self_left, TapeWord.value_wordBits, Bool.toNat_true] using h
  have hr := small_runs (wordBits a)
  rw [length_wordBits, show (UnaryWord.incScan true (wordBits a)).1 = wordBits (next a) from hy] at hr
  have inj : Function.Injective (counters word tmp) := by
    intro i j he; cases i <;> cases j <;> simp_all [counters]
  apply small.runs_onPorts_framed inj hr
  · intro i; cases i <;> assumption
  · intro i; cases i <;> simp [counters, bank, hne.symm, ht]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk false)) ..

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamBurstProbeEntry
section


/-! # Validating a burst and initializing its physical countdown

The guard decides the two bounds before expanding the binary length. On a legal
interval the entry routine copies and decodes the length into one marker per probe.
An illegal interval reaches an explicit rejecting halt after one additional pop.
The cursor, requested length, public cap and empty private input remain available.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstEntry

open VPVNP BurstRAM RAMTape

/-- Physical operands of the guard, the loop countdown, the decoder reversal scratch
and the private input stack that the loop will populate. -/
inductive Port
  | guard (p : TeamBurstGuard.Port)
  | marks
  | high
  | privateInput
  deriving DecidableEq, Fintype

/-- The guard scratch and the three additional ports are clean at callback entry. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian operands and empty comparison scratch. -/
  operands : TeamBurstGuard.Ready a q c (s ∘ Port.guard)
  /-- The old countdown has been consumed. -/
  marks : s .marks = []
  /-- The decoder starts with empty reversal scratch. -/
  high : s .high = []
  /-- The private submachine receives a fresh input buffer. -/
  input : s .privateInput = []

def check := TeamBurstGuard.program.onPorts Port.guard
abbrev flag := Port.guard .flag

private def marked (s : Stacks Port) (b : Bool) := Function.update s flag (b :: s flag)

private theorem check_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    check.Runs (18*w+8) s (marked s (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w))) := by
  refine TeamBurstGuard.program.runs_onPorts_framed (ports := Port.guard) (fun _ _ he => Port.guard.inj he) (TeamBurstGuard.runs a q c _
    h.operands) (fun _ => rfl) ?_ ?_
  · intro k
    by_cases hk : k = .flag <;> simp [marked, flag, hk]
  · intro k hk
    exact Function.update_of_ne (Ne.symm (hk .flag)) ..

def decodePorts : AffinePin.Index.Port → Port
  | .bits => .guard .lengthCopy
  | .high => .high
  | .index => .marks
  | .tmp => .guard .temp

def load : FiniteRoutine Port :=
  (SuccessorFields.prependCopy (.guard .length) (.guard .lengthCopy) (.guard .temp)).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- A single fixed physical entry, independent of word width, cap and burst length. -/
def program : FiniteRoutine Port :=
  check.followedBy (.ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body))

/-- Post-entry bank. The sole change is the installation of the unary countdown. -/
def prepared (s : Stacks Port) (q : ℕ) := Function.update s .marks (List.replicate q true)

private theorem load_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s) :
    ∃ t ≤ 7*q.val+11*w+4, load.Runs t s (prepared s q.val) := by
  let mid := Function.update s (.guard .lengthCopy) (wordBits q)
  have hq : s (.guard .length) = wordBits q := h.operands.length
  have hcopy : s (.guard .lengthCopy) = [] := h.operands.lengthCopy
  have ht : s (.guard .temp) = [] := h.operands.temp
  have copy := SuccessorFields.prependCopy_runs (.guard .length) (.guard .lengthCopy) (.guard .temp)
    (by decide) (by decide) (by decide) s ht
  rw [hq, length_wordBits, hcopy, List.append_nil] at copy
  obtain ⟨k,hk,run⟩ := AffinePin.Index.decode_runs (wordBits q)
  rw [length_wordBits, TapeWord.value_wordBits] at hk
  rw [TapeWord.value_wordBits] at run
  have decode : (AffinePin.Index.decode.onPorts decodePorts).Runs k mid (prepared s q.val) := by
    apply FiniteRoutine.runs_onPorts_framed _ (by decide) run
    · intro i
      cases i <;> simp [mid, decodePorts, AffinePin.Index.bank, h.marks, h.high, ht]
    · intro i
      cases i <;> simp [prepared, decodePorts, AffinePin.Index.bank, hcopy, h.high, ht]
    · intro i hi
      exact (Function.update_of_ne (Ne.symm (hi .index)) ..).trans
        (Function.update_of_ne (Ne.symm (hi .bits)) ..).symm
  exact ⟨_, by omega, copy.followedBy decode⟩

private theorem pop_marked (s : Stacks Port) (b : Bool) :
    Function.update (marked s b) flag (s flag) = s := by
  simp [marked, Function.update_idem, Function.update_eq_self]

/-- A valid interval passes its bounds check and decodes its length in linear time
in the width and the number of requested words. -/
theorem runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (legal : q.val ≤ c.val ∧ a.val + q.val ≤ 2^w) :
    ∃ t ≤ 7*q.val+29*w+13, program.Runs t s (prepared s q.val) := by
  obtain ⟨k,hk,run⟩ := load_runs h
  have guard := check_runs h
  rw [decide_eq_true legal] at guard
  have branch := Routine.runs_popCase_true flag (.halt false) (.halt false) load.body
    (s := marked s true) (tail := s flag) (Function.update_self ..)
    (pop_marked s true ▸ run)
  rw [pop_marked] at branch
  exact ⟨_, by omega, guard.followedBy (b := .ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body)) branch⟩

/-- The invalid branch of the finite table contains a literal rejecting halt. -/
def rejection : program.State := .inr (.inr (.inr (.inl ())))

/-- The rejection occurs inside the routine and survives linking its normal return
to an arbitrary continuation. -/
theorem rejection_code : program.body.code rejection = .halt false := rfl

/-- For an over-cap or out-of-range interval, the guard reaches the rejecting label
after exactly the comparison and one flag pop. No unary expansion is performed. -/
theorem invalid_runs {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) :
    StackRuns program.body.standalone (18*w+9) (some program.body.entry) s (some rejection) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  let branch := Routine.popCase flag (.halt false) (.halt false) load.body
  have lead := guard.link program.body Sum.inl (some (.inr branch.entry)) (fun _ => rfl)
  let dest : Option Bool → Option program.State
    | none => some (.inr (.inr (.inl ())))
    | some false => some rejection
    | some true => some (.inr (.inr (.inr (.inr load.body.entry))))
  have row : program.body.standalone (some (.inr branch.entry)) = .pop flag dest := by
    change StackOp.pop flag _ = StackOp.pop flag dest
    congr 1
    funext b
    rcases b with _ | (_ | _) <;> rfl
  have step : StackStep program.body.standalone (some (.inr branch.entry)) (marked s false)
      (some rejection) s := by
    simpa only [marked, Function.update_self, List.head?_cons, List.tail_cons, Function.update_idem,
      Function.update_eq_self, dest] using (StackStep.pop (s := marked s false) row)
  exact lead.trans (.cons step (.nil ..))

/-- Invalid inputs halt with no obligation on a subsequent routine. The clock includes
the rejecting instruction as well as the comparison and pop. -/
theorem invalid_allStops {w : ℕ} {a q c : Word w} {s : Stacks Port} (h : Ready a q c s)
    (bad : ¬ (q.val ≤ c.val ∧ a.val + q.val ≤ 2^w)) (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+10)) s := by
  have guard := check_runs h
  rw [decide_eq_false bad] at guard
  change (check.body.followedBy _).AllStops _ _ _
  rw [Routine.allStops_followedBy, show fuel+(18*w+10) = (fuel+2)+(18*w+8) by omega,
    guard.allStops_iff]
  change (Routine.popCase flag (.halt false) (.halt false) load.body).AllStops cont (fuel+2) (marked s false)
  simp [Routine.AllStops, Routine.AllStopsFrom, Routine.popCase, marked, Routine.halt,
    Routine.install, StackOp.rename]

end TeamBurstEntry

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamBurstProbeStep
section


/-! # One physical probe in a team's consecutive burst read

A guessed word is both the previous and resulting value of a read-only probe. The
machine emits its two physical records, accumulates its bits for the private verifier
and advances the shared address and tick before starting the next guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP RAMTape BurstRAM RAMSerialization TeamProbeEmit

variable {w H : ℕ}

/-- The emitter's registers, the reversed private string, and the caller's loop ports. -/
inductive Port where
  | probe (p : TeamProbeEmit.Port)
  | privateReverse | privateInput | marks | width | saved
  deriving DecidableEq, Fintype

/-- A logical operand in the shared probe emitter. -/
abbrev word (i : Operand) : Port := .probe (.operand i)

def operands (a tick old : Word w) : Operand → Word w
  | .address => a
  | .tick => tick
  | .before | .after => old

/-- The two widened sorting slots for a read-only burst probe. -/
def pair (a tick old : Word w) : List (WordRecord (w+1)) :=
  let z := operands a tick old
  TeamTapeSorting.wordPair (widenRecord (TeamProbeEmit.probe z)) (probeFits z)

/-- At a burst-word boundary the next guess starts on a blank previous-word stack. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (WordRecord (w+1))) (rev : List Bool) (s : Stacks Port) : Prop where
  /-- Address of the next consecutive word. -/
  address : s (word .address) = BurstRAM.wordBits a
  /-- Logical time of this probe. -/
  time : s (word .tick) = BurstRAM.wordBits tick
  /-- Destination for the next word guess. -/
  before : s (word .before) = []
  /-- The read-only probe's result word will be staged here. -/
  after : s (word .after) = []
  /-- Words read so far, accumulated in reverse bit order. -/
  bytes : s .privateReverse = rev
  /-- Empty temporary stack for copying and incrementing words. -/
  scratch : s (.probe .temp) = []
  /-- Reusable widened registers contain at most one widened word. -/
  lifted : ∀ k, (s (.probe (.lifted k))).length ≤ w+1
  /-- The physical sorter already contains precisely the specified prefix. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serialization registers fit the sorting width. -/
  fields : ∀ j, (s (.probe (.buffer (.field j)))).length ≤ w+1

abbrev tmp : Port := .probe .temp

def finish : FiniteRoutine Port :=
  ((EvaluatorRadixDivision.reverseOnto (word .before) .privateReverse).followedBy
    (SliceArithmetic.CallClear.clear (word .after))).followedBy
    ((increment (word .address) tmp).followedBy (increment (word .tick) tmp))

/-- The deterministic portion of one burst iteration, immediately after the word guess. -/
def program : FiniteRoutine Port :=
  ((TeamWords.assign (word .before) (word .after) tmp).followedBy
    (TeamProbeEmit.program.onPorts Port.probe)).followedBy finish

/-- The post-guess machine emits exactly the read and write halves, collects the old
word in reverse, clears both guess operands, advances both counters modulo the word
range, and preserves the four caller stacks. -/
theorem runs {hw : 2 ≤ w+1} {a tick : Word w} {rs : List (WordRecord (w+1))}
    {rev : List Bool} {s : Stacks Port} (ready : Ready hw H a tick rs rev s)
    (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 200*w+230 ∧ program.Runs n (Function.update s (word .before) (BurstRAM.wordBits old)) out ∧
      Ready hw H (next a) (next tick) (rs++pair a tick old) ((BurstRAM.wordBits old).reverse++rev) out ∧
      out .marks = s .marks ∧ out .width = s .width ∧ out .saved = s .saved ∧
      out .privateInput = s .privateInput := by
  let g := Function.update s (word .before) (BurstRAM.wordBits old)
  let u := Function.update g (word .after) (BurstRAM.wordBits old)
  have hg : g (word .before) = BurstRAM.wordBits old := Function.update_self ..
  have copy := TeamWords.assign_runs (word .before) (word .after) tmp (by decide) (by decide)
    (by decide) g ready.scratch
  rw [hg, length_wordBits, show g (word .after) = [] from ready.after] at copy
  have staged : Staged hw H (operands a tick old) rs (u ∘ Port.probe) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact ready.address
    | tick => exact ready.time
    | before => exact hg
    | after => exact Function.update_self (word .after) (BurstRAM.wordBits old) g
  obtain ⟨n,emitted,hn,emitRun,endStage⟩ := TeamProbeEmit.runs staged free
  let v := installStacks Port.probe u emitted
  have inj : Function.Injective Port.probe := fun _ _ he => Port.probe.inj he
  have inside : v ∘ Port.probe = emitted := funext (installStacks_at inj u emitted)
  have outside {p : Port} (hp : ∀ i, Port.probe i ≠ p) : v p = u p :=
    installStacks_outside u emitted hp
  have emit := TeamProbeEmit.program.runs_onPorts inj u emitRun
  rw [installStacks_eq inj u (u ∘ Port.probe) (fun _ => rfl)] at emit
  rw [← inside] at endStage
  have oldV : v (word .before) = BurstRAM.wordBits old := endStage.operands .before
  have afterV : v (word .after) = BurstRAM.wordBits old := endStage.operands .after
  have revV : v .privateReverse = rev := (outside (by simp)).trans ready.bytes
  let r := Function.update (Function.update v (word .before) []) .privateReverse ((BurstRAM.wordBits old).reverse++rev)
  have collect := EvaluatorRadixDivision.reverseOnto_runs (src := word .before) (dst := .privateReverse)
    (by decide) v r rfl (by simp [r, oldV, revV]) (fun k hk hd => by simp [r, hk, hd])
  rw [oldV, length_wordBits] at collect
  let cleared := Function.update r (word .after) []
  have clear := SliceArithmetic.CallClear.clear_runs (word .after) r
  rw [show r (word .after) = BurstRAM.wordBits old from afterV, length_wordBits] at clear
  let bumped := Function.update cleared (word .address) (BurstRAM.wordBits (next a))
  let out := Function.update bumped (word .tick) (BurstRAM.wordBits (next tick))
  have ha := increment_runs (word .address) tmp (by decide) cleared a
    (endStage.operands .address) endStage.scratch
  have ht := increment_runs (word .tick) tmp (by decide) bumped tick
    (endStage.operands .tick) endStage.scratch
  refine ⟨_, out, ?_, (copy.followedBy emit).followedBy ((collect.followedBy clear).followedBy
    (ha.followedBy ht)), ?_, outside (by simp), outside (by simp), outside (by simp), outside (by simp)⟩
  · simp only [List.length_nil]; omega
  · exact ⟨by simp [out, bumped, word], by simp [out], by simp [out, bumped, cleared, r, word],
      by simp [out, bumped, cleared, word], by simp [out, bumped, cleared, r, word],
      endStage.scratch, endStage.work, endStage.buffer, endStage.fields⟩

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamTapeHandoff
section


/-!
# Register, program-counter, and tick handoffs between processors

Fix a locally replayed accepting path of the adaptive team RAM. At each block
boundary the next processor receives exactly the state obtained by running the
preceding chunk, together with its cumulative logical time. A halt clears its
instruction fields and is propagated through all remaining processors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP BurstRAM Filter

/-- Register state kept across RAM instructions. Private subroutine tapes and signs
belong to the computation inside a block. -/
structure Control (w k : ℕ) where
  /-- Program counter word. -/
  pc : Word w
  /-- The fixed number of live register words. -/
  regs : Fin k → Word w

variable {w k : ℕ}

/-- Close the live instruction fields as soon as the program accepts. -/
def capture (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w) :
    Frame w k :=
  match P s with
  | .accept => .accepted tick
  | _ => .live s.pc s.regs tick

/-- Deterministic register replay on the proposed instruction choices and retrieved old words. -/
def advance (P : Control w k → TeamRAM.Instr w (Control w k)) :
    Control w k → List (TeamRAM.Event w) → Option (Control w k)
  | s, [] => some s
  | s, e :: es => match (P s).advance e.choices e.old with
    | none => none
    | some (next, _) => advance P next es

private theorem advance_prefix (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail)) :
    ∃ s', advance P s front = some s' ∧ TeamRAM.Local P s' tail := by
  induction front generalizing s with
  | nil => exact ⟨s, rfl, hl⟩
  | cons e es ih =>
    obtain ⟨_, next, hnext, hlocal⟩ := hl
    obtain ⟨s', hs, hl'⟩ := ih next hlocal
    exact ⟨s', by simpa [advance, hnext] using hs, hl'⟩

/-- Charge of a chunk of actual adaptive RAM events. -/
abbrev cost (es : List (TeamRAM.Event w)) : ℕ := RAMBuckets.cost (fun e => e.action.extra) es

/-- Local register replay from an incoming shared frame. A halted frame propagates only
across an empty chunk. A live frame accumulates the entire chunk's charge, checking the
global cap before storing the resulting tick word. -/
def nextFrame (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (TeamRAM.Event w) → Option (Frame w k)
  | .accepted t, es => if es.isEmpty && decide (t ≤ limit) then some (.accepted t) else none
  | .live pc regs t, es =>
    if t.val + cost es ≤ limit.val then (advance P ⟨pc, regs⟩ es).map
      (fun s' => capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost es))) else none

/-- A legal incoming state is either the native live register state or its canonical
accepted encoding when the native control is already at its terminal. -/
def Incoming (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k) (tick : Word w)
    (f : Frame w k) : Prop :=
  f = .live s.pc s.regs tick ∨ (P s = .accept ∧ f = .accepted tick)

private theorem incoming_capture (P : Control w k → TeamRAM.Instr w (Control w k))
    (s : Control w k) (t : Word w) : Incoming P s t (capture P s t) := by
  cases h : P s <;> simp [Incoming, capture, h]

/-- Validating a chunk recovers the native successor state, its cumulative tick and
a locally valid residual path. In the halted case the residual path must already be empty. -/
theorem nextFrame_spec (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (front tail : List (TeamRAM.Event w)) (hl : TeamRAM.Local P s (front ++ tail))
    (hc : t.val + cost front ≤ limit.val) :
    ∃ s', TeamRAM.Local P s' tail ∧ nextFrame P limit f front =
      some (capture P s' (RAMTape.PublicExprMachine.packed w (t.val + cost front))) := by
  rcases hf with rfl | ⟨ha, rfl⟩
  · obtain ⟨s', he, hl'⟩ := advance_prefix P s front tail hl
    exact ⟨s', hl', by simp [nextFrame, hc, he]⟩
  · cases front with
    | nil =>
      have htime : t ≤ limit := by simpa [cost, RAMBuckets.cost] using hc
      exact ⟨s, hl, by simp [nextFrame, htime, capture, ha, cost, RAMBuckets.cost]⟩
    | cons e rest =>
      have hx := hl.1
      simp [ha, TeamRAM.Instr.action] at hx

/-- The physical guard's refusal at the next fetched instruction is exactly the local
maximality test for a proposed block, including a call whose read burst would straddle
the boundary. -/
theorem maximalBlock_iff_handoff (H global : ℕ) (front tail : List (TeamRAM.Event w)) :
    Team.MaximalBlock (fun e => e.action.extra) H front tail ↔
      cost front ≤ H ∧ ∀ e rest, tail = e :: rest →
        decision (H-cost front) global e.action.extra = .handoff := by
  change (_ ∧ _) ↔ (_ ∧ _)
  refine ⟨fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩, fun ⟨hc, hs⟩ => ⟨hc, fun e rest h => ?_⟩⟩
  · have he := hs e rest h
    change H < cost front + (1+e.action.extra) at he
    rw [decision_handoff_iff]
    omega
  · have he := (decision_handoff_iff ..).mp (hs e rest h)
    change H < cost front + (1+e.action.extra)
    omega

/-- Inside a scheduled block the next instruction passes both guards at its exact
starting tick. The argument uses the entire burst charge before any private choices. -/
theorem interior_executes (localCap globalCap elapsed : ℕ) (front tail : List (TeamRAM.Event w))
    (e : TeamRAM.Event w) (hl : cost (front ++ e :: tail) ≤ localCap)
    (hg : elapsed + cost (front ++ e :: tail) ≤ globalCap) :
    decision (localCap-cost front) (globalCap-(elapsed+cost front)) e.action.extra = .execute := by
  rw [decision_execute_iff]
  simp only [cost, RAMBuckets.cost_append, RAMBuckets.cost] at hl hg ⊢
  omega

/-- The full list of outgoing processor frames, including the last processor's terminal.
At an internal boundary the compared outgoing raw bits are exactly the successor's inputs. -/
def Chain (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w) :
    Frame w k → List (List (TeamRAM.Event w)) → List (Frame w k) → Prop
  | _, [], fs => fs = []
  | _, _ :: _, [] => False
  | f, block :: blocks, f' :: fs => nextFrame P limit f block = some f' ∧ Chain P limit f' blocks fs

/-- The local boundary tests force every handoff frame, including in singleton teams. -/
theorem chain_unique (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    {f : Frame w k} {blocks : List (List (TeamRAM.Event w))} {fs gs : List (Frame w k)}
    (hf : Chain P limit f blocks fs) (hg : Chain P limit f blocks gs) : fs = gs := by
  induction blocks generalizing f fs gs with
  | nil => exact hf.trans hg.symm
  | cons b bs ih =>
    cases fs with
    | nil => exact hf.elim
    | cons x xs =>
      cases gs with
      | nil => exact hg.elim
      | cons y ys =>
        obtain rfl := Option.some.inj (hf.1.symm.trans hg.1)
        exact congrArg (_ :: ·) (ih hf.2 hg.2)

/-- All processor boundaries can be filled, and the last processor finishes with a
canonical accepted halt at the cumulative charge of the full path. -/
theorem exists_chain (P : Control w k → TeamRAM.Instr w (Control w k)) (s : Control w k)
    (t limit : Word w) (f : Frame w k) (hf : Incoming P s t f)
    (bs : List (List (TeamRAM.Event w))) (hl : TeamRAM.Local P s bs.flatten)
    (hc : t.val + cost bs.flatten ≤ limit.val) :
    ∃ fs : List (Frame w k), Chain P limit f bs fs ∧ fs.length = bs.length ∧
      (bs ≠ [] → fs.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (t.val+cost bs.flatten)))) := by
  induction bs generalizing s t f with
  | nil => exact ⟨[], rfl, rfl, fun h => (h rfl).elim⟩
  | cons x xs ih =>
    have hfull : cost (x :: xs).flatten = cost x + cost xs.flatten := RAMBuckets.cost_append _ _ _
    have hx : t.val + cost x ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨s', hrest, hnext⟩ := nextFrame_spec P s t limit f hf x xs.flatten hl hx
    let t' := RAMTape.PublicExprMachine.packed w (t.val + cost x)
    let next := capture P s' t'
    have ht' : t'.val = t.val+cost x := RAMTape.PublicExprMachine.packed_val (hx.trans_lt limit.isLt)
    have htail : t'.val+cost xs.flatten ≤ limit.val := by rw [hfull] at hc; omega
    obtain ⟨fs, hv, hlen, hend⟩ := ih s' t' next (incoming_capture ..) hrest htail
    refine ⟨next :: fs, ⟨hnext, hv⟩, by simp [hlen], fun _ => ?_⟩
    rw [hfull, ← Nat.add_assoc, ← ht']
    cases xs with
    | nil =>
      have hf' : fs = [] := hv
      subst fs
      have hstop : P s' = .accept := hrest
      simp [cost, RAMBuckets.cost, next, capture, hstop]
    | cons y ys =>
      have he := hend (by simp)
      simp [List.getLast?_cons, he]

/-- For each positive team size, an accepting adaptive execution under the global clock
has one greedy block partition and one list of handoffs from the prescribed initial PC
and registers to the propagated accepted halt. The only transmitted path-dependent data
are the register state and logical time. -/
theorem eventually_unique_handoffs {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2)
    :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → ∀ {w k : ℕ} (P : Control w k → TeamRAM.Instr w (Control w k))
      (start : Control w k) (limit : Word w), limit.val = TeamScales.ticks ξ r n →
      ∀ (es : List (TeamRAM.Event w)), TeamRAM.Local P start es →
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      ∃! joint : List (List (TeamRAM.Event w)) × List (Frame w k),
        joint.1.length = r ∧ joint.1.flatten = es ∧ Team.ValidBlocks (fun e => e.action.extra)
          (TeamScales.block ξ n) joint.1 ∧
        Chain P limit (initial start.pc start.regs) joint.1 joint.2 ∧ joint.2.length = r ∧
        joint.2.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ'] with n ht
  intro r hr w k P start limit hlim es hl hburst hcost
  obtain ⟨blocks, ⟨hrb, hflat, hv⟩, hu⟩ := Team.existsUnique_teamBlocks _ (TeamScales.block ξ n)
    (TeamScales.width n (1/2)) r es hburst (hcost.trans (hlim ▸ (ht r hr).le))
  have hpath : TeamRAM.Local P start blocks.flatten := hflat ▸ hl
  have hcap : (0 : Word w).val + cost blocks.flatten ≤ limit.val := by simpa [hflat] using hcost
  obtain ⟨frames, hchain, hlen, hlast⟩ := exists_chain P start 0 limit _ (Or.inl rfl) blocks hpath hcap
  have hne : blocks ≠ [] := by rintro rfl; simp at hrb; omega
  have hend := hlast hne
  refine ⟨(blocks,frames), ⟨hrb, hflat, hv, hchain, hlen.trans hrb, by simpa [hflat] using hend⟩, ?_⟩
  rintro ⟨bs, fs⟩ ⟨hb', hf', hv', hc', _, _⟩
  obtain rfl := hu bs ⟨hb', hf', hv'⟩
  exact congrArg (Prod.mk bs) (chain_unique P limit hc' hchain)

/-- The rounded binary logarithm of `2nr` suffices for the actual cumulative tick bound. -/
theorem ticks_fit_word {ξ : ℝ} (hξ : 0 ≤ ξ) {n r : ℕ} (hn : 1 ≤ n) (hr : 0 < r) :
    TeamScales.ticks ξ r n < 2 ^ TeamScales.logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have htime : (n : ℝ) ^ (1 - ξ / 2) ≤ n := by
    calc
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
      _ = _ := Real.rpow_one _
  have hcap : TeamScales.ticks ξ r n ≤ r*n := by
    have h := (Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (r : ℝ))
      (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)))).trans
      (mul_le_mul_of_nonneg_left htime (by positivity : 0 ≤ (r : ℝ)))
    exact_mod_cast h
  have hw : TeamScales.logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold TeamScales.logWidth
    rw [← Real.natCeil_logb_natCast]; push_cast; rfl
  rw [hw]
  apply hcap.trans_lt (lt_of_lt_of_le _ (Nat.le_pow_clog (by decide) (2*n*r)))
  have hnpos : 0 < n*r := Nat.mul_pos (by omega) hr
  rw [Nat.mul_comm r n, Nat.mul_assoc]
  omega

/-- The `r-1` physical link strings are the encodings of all but the final outgoing frame. -/
def sharedBits (fs : List (Frame w k)) : List (List Bool) := fs.dropLast.map Frame.bits

/-- Every actual typed processor trace determines the correct number of successor links. -/
theorem sharedBits_length (fs : List (Frame w k)) : (sharedBits fs).length = fs.length-1 := by
  simp [sharedBits]

/-- A complete processor assignment, including the register handoffs and the sorted
memory checks and predecessor records within the team. -/
structure Joint (w k r h : ℕ) where
  /-- Per-processor instruction blocks, records, and cross-block sorting checks. -/
  history : TeamTranscript.History (TeamRAM.Event w) (Word w) r h
  /-- The successive outgoing register frames, with a final local verdict. -/
  frames : List (Frame w k)

/-- The accepted local data agree with all globally shared fields, preserving the native
program counter, registers, clock and per-instruction sign contributions. -/
def Joint.Valid {r h : ℕ} (t : Joint w k r h) (hr : 0 < r) (H : ℕ)
    (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k)
    (limit : Word w) (I : ℕ) (header : ℕ → Word w) (es : List (TeamRAM.Event w))
    (bits : List (List Bool)) (place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r)))) : Prop :=
  t.history.Valid hr H TeamRAM.Event.action I header place es ∧ TeamRAM.Local P start es ∧
    TeamRAM.Claims 1 es (t.history.records.drop I) ∧ es.map TeamRAM.Event.choices = bits ∧
    Chain P limit (initial start.pc start.regs) t.history.chunks t.frames ∧ t.frames.length = r ∧
    t.frames.getLast? = some (.accepted (RAMTape.PublicExprMachine.packed w (cost es))) ∧
    t.history.weight (TeamRAM.Sign.value ∘ TeamRAM.Event.sign) =
      (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod

/-- At the exact team clock, a genuine accepting adaptive RAM path has a unique joint
assignment of scheduled events, checked memory, physical Batcher data, and successor
register frames. Conversely a passing joint assignment recovers the native accepting path.
The choice of a sufficiently wide word, the global cap and the initial state precede all
path data. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ hr : 0 < r, ∀ {w k : ℕ}
      (P : Control w k → TeamRAM.Instr w (Control w k)) (start : Control w k) (limit : Word w),
      limit.val = TeamScales.ticks ξ r n → ∀ I : ℕ, I ≤ r*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → cost es ≤ limit.val →
      let h := Nat.clog 2 (4 * TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2 ^ (h+Nat.clog 2 r))),
        TeamRAM.execute P start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : Joint w k r h, t.Valid hr (TeamScales.block ξ n) P start limit I header es bits place := by
  filter_upwards [TeamScales.eventually_ticks_fit hξ hξ', eventually_unique_handoffs hξ hξ'] with n ht hj
  intro r hr w k P start limit he I hi header es bits hburst hcost h place
  have hc := hcost.trans (he ▸ (ht r hr).le)
  have fit := TeamTranscript.accesses_length_le TeamRAM.Event.action header es hi
    (hc.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  obtain ⟨hist, hv, uh⟩ := TeamTranscript.existsUnique_history hr h _ _ TeamRAM.Event.action I header
    place es hburst hc fit
  constructor
  · intro actual
    obtain ⟨hl, hm, hb⟩ := TeamRAM.execute_spec actual
    obtain ⟨⟨bs, fs⟩, ⟨hlen, hf, hs, chain, hfs, hend⟩, _⟩ := hj r hr P start limit he es hl hburst hcost
    have hchunks : hist.chunks = bs := by
      have h₁ := hv.2.2.1.eq_teamBlocks
      have h₂ := hs.eq_teamBlocks
      rw [hv.1, hv.2.1] at h₁
      rw [hlen, hf] at h₂
      exact h₁.symm.trans h₂
    rw [← hchunks] at chain
    refine ⟨⟨hist,fs⟩, ⟨hv, hl, (TeamRAM.claims_of_history_iff hv fit).mpr hm, hb,
      chain, hfs, hend, hv.weight_eq _⟩, ?_⟩
    rintro ⟨hist',fs'⟩ ⟨hv', _, _, _, hc', _, _, _⟩
    obtain rfl := uh hist' hv'
    obtain rfl := chain_unique P limit hc' chain
    rfl
  · rintro ⟨t, ⟨hv', hl, old, hb, _, _, _, _⟩, _⟩
    exact TeamRAM.execute_iff.mpr ⟨hl, (TeamRAM.claims_of_history_iff hv' fit).mp old, hb⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamTapeHandoffStartup
section


/-!
# Starting a time block from the predecessor's elapsed-tick word

The cumulative clock is checked against the team's public limit before the
global countdown is initialized. The local countdown is the new processor's
full block. A halted predecessor is propagated without executing an instruction,
and the last processor requires the canonical accepting status.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord RAMTape.PublicExprMachine

/-- Terminal status bit test on the final processor. It reads the first physical
bit of the canonical outgoing register frame. -/
inductive EndState where
  | read | done (accept : Bool)
  deriving Fintype

/-- Inspect the final status tag, rejecting a missing bit or a live register state. -/
def endCode : StackCode Unit EndState
  | .read => .pop () fun b => .done (b.getD false)
  | .done accept => .halt accept

/-- Last-processor acceptance reads the halt bit and leaves the payload unmodified. -/
theorem end_run {w k : ℕ} (f : Frame w k) (suffix : List Bool) :
    StackRuns endCode 1 .read (fun _ => f.bits ++ suffix) (.done f.halted)
      (fun _ => f.words.flatMap wordBits ++ suffix) := by
  refine .cons (.pop (k := ()) (f := fun b => .done (b.getD false)) rfl) ?_
  have he : Function.update (fun _ : Unit => f.bits ++ suffix) () (f.bits ++ suffix).tail =
      fun _ => f.words.flatMap wordBits ++ suffix := by funext u; cases u; rfl
  rw [he]
  exact .nil ..

/-- Startup register bank. The limit in slot one will be replaced by the available
global countdown; slots zero and two already hold the new full block and incoming time. -/
def startupRegisters {w : ℕ} (H limit elapsed q : Word w) : Fin 6 → Word w :=
  chargeRegisters H limit elapsed q

def startupPorts : ScanPort → ISA.Port 6 0
  | .left => .reg 2
  | .right => .reg 1
  | .tmp => .work 0
  | .out => .work 1

private theorem startupPorts_injective : Function.Injective startupPorts := by
  intro i j h
  cases i <;> cases j <;> first | rfl | contradiction

abbrev subtractElapsed : FiniteRoutine (ISA.Port 6 0) := Arithmetic.sub.code 1 1 2

/-- Read the clock comparison and prepare the global countdown only on a valid incoming time. -/
inductive StartupState where
  | scan (q : SuccessorCap.State)
  | subtract (q : subtractElapsed.State)
  | done (ok : Bool)
  deriving Fintype

def startupDispatch : SuccessorCap.State → StartupState
  | .done valid => if valid then .subtract subtractElapsed.body.entry else .done false
  | q => .scan q

/-- Finite startup controller shared by all word widths and all processor numbers. -/
def startupCode : StackCode (ISA.Port 6 0) StartupState
  | .scan q => (SuccessorCap.code q).rename startupPorts startupDispatch
  | .subtract q => (subtractElapsed.body.code q).rename id
      (fun next => next.elim (.done true) StartupState.subtract)
  | .done ok => .halt ok

/-- An over-budget predecessor is rejected with all its register words intact. Otherwise
the genuine word subtractor replaces the cap with `limit-elapsed`, preserving the incoming
clock and the new full local block. -/
theorem startup_run {w : ℕ} (H limit elapsed q persist : Word w) (log : PrivateRAM.WriteLog w) :
    ∃ T ≤ 8*w+2 + 150*(w+1)^2, StackRuns startupCode T (.scan (.left true))
      (ISA.bank Fin.elim0 persist (startupRegisters H limit elapsed q) log)
      (.done (decide (elapsed ≤ limit)))
      (ISA.bank Fin.elim0 persist (if elapsed ≤ limit
        then chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q
        else startupRegisters H limit elapsed q) log) := by
  let reg := startupRegisters H limit elapsed q
  let s := ISA.bank Fin.elim0 persist reg log
  have scan := SuccessorCap.run_lift startupPorts startupPorts_injective startupDispatch
    (target := startupCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    s (by change (wordBits elapsed).length = (wordBits limit).length; simp) rfl rfl
  change StackRuns startupCode (8 * (wordBits elapsed).length + 2) (.scan (.left true)) s
    (startupDispatch (.done (decide (value (wordBits elapsed) ≤ value (wordBits limit))))) s at scan
  simp only [length_wordBits, value_wordBits] at scan
  by_cases hv : elapsed ≤ limit
  · obtain ⟨t, ht, r⟩ := Arithmetic.runs Arithmetic.sub (1 : Fin 6) 1 2 Fin.elim0 persist reg log
    let label (u : Option subtractElapsed.State) : StartupState := u.elim (.done true) StartupState.subtract
    have hc := r.lift id Function.injective_id label s (target := startupCode) (by
      intro u hu; cases u with | none => contradiction | some _ => rfl)
    have hid (b : Stacks (ISA.Port 6 0)) : installStacks id s b = b :=
      funext fun p => installStacks_at Function.injective_id s b p
    rw [hid, hid] at hc
    have he : Function.update reg 1 (packed w (Arithmetic.sub.eval (reg 1).val (reg 2).val)) =
        chargeRegisters H (packed w (limit.val-elapsed.val)) elapsed q := by
      funext i; fin_cases i <;> rfl
    have hv' : elapsed.val ≤ limit.val := hv
    simp only [hv', decide_true, startupDispatch, ↓reduceIte] at scan
    exact ⟨8*w+2+t, Nat.add_le_add_left ht _, by
      simpa only [he, hv, decide_true, ↓reduceIte, label, Option.elim_none, Option.elim_some,
        s, reg] using scan.trans hc⟩
  · have hv' : ¬elapsed.val ≤ limit.val := hv
    exact ⟨8*w+2, Nat.le_add_right .., by simpa [startupDispatch, hv, hv', s, reg] using scan⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0207x1
section


-- SOURCE OAI.Computability.BorderVNP.CellBoxFactorCompact
section
/-! # Size and numeric fields of one stored factor fragment

The generator stores each one-copy factor fragment once. Truth, sign and gadget tables have
one word comparison per row; the emitted constants encode row decisions as literal bits.
The number of repeated copies and the numerical row index do not enlarge this syntax.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse






/-- One-copy size of the stored comparison matrix, including its empty boundaries. -/
def Factor.staticMass : Factor → ℕ
  | .truth ws rs | .sign ws rs => (ws.length+1)*(rs.length+1)
  | .gadget ws rs => (ws.length+1)*(rs.length+1)
  | .unary .. => 1

/-- Every one-copy factor consumes at least one syntax node. -/
theorem Factor.one_le_staticMass (f : Factor) : 1 ≤ f.staticMass := by
  cases f <;> simp [staticMass] <;> nlinarith

@[simp] theorem Factor.staticMass_shift (f : Factor) (aux : ℕ) :
    (f.shift aux).staticMass = f.staticMass := by cases f <;> rfl

/-- Bound private metadata dimensions and the named wire, base and stride fields. -/
def Factor.FieldBound (f : Factor) (M : ℕ) : Prop :=
  f.TableBound M ∧ match f with
    | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, w ≤ M
    | .unary w p => w ≤ M ∧ p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

private theorem row_mass {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (ho : off.mass ≤ 7) : (rowTest (tableWires off ws) p rs).mass ≤ 30*((ws.length+1)*(rs.length+1)) := by
  let as := tableWires off ws
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs as z.2) else none
  have hl : ts.length ≤ rs.length := (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hsum := sum_map_le ts Term.mass (28*ws.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member _ _ _ _ ht
    apply (Profile.mass_wordIs _ j 9 ?_).trans_eq
    · simp [as,tableWires]
    · intro a ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      change 1+off.mass+1 ≤ 9
      omega)
  have hm := Nat.mul_le_mul_right (28*ws.length+1) hl
  change (Term.any ts).mass ≤ _
  rw [Term.mass_any]
  nlinarith

private theorem pass_mass (f : Factor) (off copy : NatExpr) (ho : off.mass ≤ 7) (hc : copy.mass ≤ 1) :
    (factorPass off copy f).mass ≤ 50*f.staticMass := by
  cases f with
  | truth w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | sign w r | gadget w r => exact (row_mass off w (fun _ => true) r ho).trans (by simp only [Factor.staticMass]; omega)
  | unary w p => simp [factorPass, Term.mass, Port.expr, NatExpr.mass, Factor.staticMass]; omega

private theorem sign_mass (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (factorSign off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | sign w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

/-- Syntax mass of a gadget selector with the shifted copy-offset expression. -/
theorem factorSelect_mass_le (off : NatExpr) (id : ℕ) (f : Factor) (ho : off.mass ≤ 7) :
    (factorSelect off id f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r => exact (row_mass off w (fun x => decide (x = id)) r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

private theorem range_mass (limit : ℕ) (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (rangeTerm limit off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r =>
    have ht := row_mass off w (fun x => decide (limit ≤ x)) r ho
    have hp := Factor.one_le_staticMass (.gadget w r)
    change 1 + (rowTest ..).mass ≤ _
    change 1 ≤ (w.length+1)*(r.length+1) at hp
    simp only [Factor.staticMass]
    omega
  | _ => change 1 ≤ _; omega

/-- Public syntax of a presence/sign update, independent of all numerical offsets. -/
theorem factorBody_mass_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hOff : off.mass ≤ 5) (hCopy : copy.mass ≤ 1) :
    (factorBody aux f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  let g := f.shift aux
  let pass := factorPass a copy g
  let sign := factorSign a g
  have hp : pass.mass ≤ 50*f.staticMass := by simpa [pass,g] using pass_mass g a copy ha hCopy
  have hs : sign.mass ≤ 50*f.staticMass := by simpa [sign,g] using sign_mass g a ha
  have hg := pass.guard_mass_le
  have ht := sign.emit_mass_le 0
  have hf := f.one_le_staticMass
  change 1 + pass.guard.mass + (1 + (sign.emit 0).mass + 1) ≤ _
  omega

/-- Public syntax of an out-of-range guard. -/
theorem rangeBody_mass_le (limit : ℕ) (f : Factor) (off : NatExpr) (hOff : off.mass ≤ 5) :
    (rangeTerm limit off f).guard.mass ≤ 10000*f.staticMass := by
  have h := range_mass limit f off (by omega)
  have hg := (rangeTerm limit off f).guard_mass_le
  have hf := f.one_le_staticMass
  omega

/-- The candidate loop stores a fixed template and two copies of the same gadget test. -/
theorem Gadget.stepBody_mass_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hIdx : idx.mass ≤ 7) (hOff : off.mass ≤ 5) :
    (stepBody cap aux id f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  have hm := factorSelect_mass_le a id (f.shift aux) ha
  rw [Factor.staticMass_shift] at hm
  have h := Prefix.stepGen_mass_le 0 cap idx (factorSelect a id (f.shift aux))
  have hf := f.one_le_staticMass
  change (Prefix.stepGen 0 cap idx (factorSelect a id (f.shift aux))).mass ≤ _
  omega

private theorem row_fields {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {B : ℕ} (ho : off.field ≤ B) (hw : ∀ w ∈ ws, w ≤ B) :
    (rowTest (tableWires off ws) p rs).Fields B := by
  apply Term.fields_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ _ ht
  apply Profile.wordIs_fields
  intro a ha
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp ha
  exact max_le ho (hw _ h)

/-- Field bounds for a gadget-ID selector depend only on the actual wire literals. -/
theorem factorSelect_fields (off : NatExpr) (id : ℕ) (f : Factor) {M B : ℕ}
    (hf : f.FieldBound M) (hM : M ≤ B) (ho : off.field ≤ B) : (factorSelect off id f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (x=id)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem shifted_fields (aux : ℕ) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (h : aux+M ≤ B) : (f.shift aux).FieldBound B := by
  have hM : M ≤ B := by omega
  constructor
  · rw [Factor.tableBound_shift]
    have ht := hf.1
    cases f <;> simp_all [Factor.TableBound] <;> omega
  · have hg := hf.2
    cases f <;> simp only [Factor.shift, Port.shift] at hg ⊢
    all_goals first | exact fun w hw => (hg w hw).trans hM | exact ⟨hg.1.trans hM,by omega,hg.2.2.1.trans hM,hg.2.2.2.trans hM⟩

private theorem pass_fields (off copy : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) (hc : copy.field ≤ B) : (factorPass off copy f).Fields B := by
  cases f with
  | truth w r => exact row_fields off w id r ho hf.2
  | sign w r | gadget w r => exact row_fields off w (fun _ => true) r ho hf.2
  | unary w p =>
    have ⟨hw,hb,hcs,hls⟩ := hf.2
    simp [factorPass,Term.Fields,Port.expr,NatExpr.field,ho,hc,hw,hb,hcs,hls]

private theorem sign_fields (off : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) : (factorSign off f).Fields B := by
  cases f with
  | sign w r => exact row_fields off w id r ho hf.2
  | _ => trivial

private theorem range_fields (limit : ℕ) (off : NatExpr) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (hM : M ≤ B) (ho : off.field ≤ B) : (rangeTerm limit off f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (limit ≤ x)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private def capacity (M : ℕ) := 100*(M+2)^2

private theorem capacity_bounds (M : ℕ) : M ≤ capacity M ∧ (M+1)^2 + M ≤ capacity M ∧
    4*factorNodeBound M+19 ≤ capacity M ∧ capacity M+1 ≤ 10000*(M+2)^3 := by
  simp only [capacity, factorNodeBound]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- Numeric fields in the ordinary sign/presence template, including temporary stack addresses. -/
theorem factorBody_field_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ} (hf : f.FieldBound M)
    (hAux : aux ≤ (M+1)^2) (hOff : off.field ≤ M) (hCopy : copy.field ≤ M) :
    (factorBody aux f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := (f.tableBound_shift aux M).mpr hf.1
  have hp := factorPass_nodes_le a copy g ht
  have hs := factorSign_nodes_le a g ht
  apply (le_trans · (show capacity M ≤ 10000*(M+2)^3 by omega))
  change max (factorPass a copy g).guard.field (factorSign a g).sign.field ≤ _
  exact max_le (Term.guard_field_le _ (pass_fields a copy g hg hfield (hCopy.trans hM)) (by omega))
    (max_le (Term.emit_field_le _ (sign_fields a g hg hfield) (by omega)) (Nat.zero_le _))

/-- Numeric fields in the range guard contain no gadget-value numeral. -/
theorem rangeBody_field_le (limit : ℕ) (f : Factor) (off : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hOff : off.field ≤ M) :
    (rangeTerm limit off f).guard.field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,_,hn,hB⟩ := capacity_bounds M
  have h := rangeTerm_nodes_le limit off f hf.1
  exact (Term.guard_field_le _ (range_fields limit off f hf hM (hOff.trans hM)) (by omega)).trans (by omega)

private theorem step_fields (cap : ℕ) (i : NatExpr) (m : Term) {B : ℕ}
    (hc : cap ≤ B) (hi : i.field ≤ B) (hm : m.Fields B) (hn : 4*m.nodes+19 ≤ B) :
    (Prefix.stepGen 0 cap i m).field ≤ B+1 := by
  let k := NatExpr.index 0
  let j := i.weaken
  let t := m.weaken
  have hj : j.field ≤ B+1 := i.field_weaken_le.trans (by omega)
  have ht : t.Fields (B+1) := m.fields_weaken hm
  have htn : t.nodes = m.nodes := m.nodes_weaken
  have hf (x y : NatExpr) (hx : x.field ≤ B+1) (hy : y.field ≤ B+1) :
      (Prefix.flagTerm 0 cap x y).Fields (B+1) := Prefix.flag_fields _ _ _ _ (Nat.zero_le _) (by omega) hx hy
  have hk : k.field ≤ B+1 := Nat.zero_le _
  have hnext : (.add j (.lit 1) : NatExpr).field ≤ B+1 := max_le hj (by change 1 ≤ B+1; omega)
  have hrow (prior : Term) (hp : prior.Fields (B+1)) (hpn : prior.nodes = 1) :
      (Prefix.rowTest 0 cap j k t prior).guard.field ≤ B+1 := by
    apply Term.guard_field_le
    · apply (Term.fields_equal ..).mpr
      exact ⟨hf _ _ hnext hk,⟨ht,hf _ _ hj hk⟩,ht,hp⟩
    · simp [Prefix.rowTest,Term.nodes,hpn,htn]; omega
  have h₁ := hrow (.lit false) trivial rfl
  have h₂ := hrow (Prefix.flagTerm 0 cap j (.sub k (.lit 1))) (hf _ _ hj (max_le hk (by change 1 ≤ B+1; omega))) rfl
  exact max_le (show cap+1 ≤ B+1 by omega) (max_le (Nat.zero_le _) (max_le h₁ h₂))

/-- Numeric fields in the gadget count-step template, including a fresh lexical scope. -/
theorem Gadget.stepBody_field_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hCap : cap ≤ M) (hAux : aux ≤ (M+1)^2)
    (hIdx : idx.field ≤ M) (hOff : off.field ≤ M) :
    (stepBody cap aux id f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := factorSelect_nodes_le a id g ((f.tableBound_shift aux M).mpr hf.1)
  exact (step_fields cap idx (factorSelect a id g) (hCap.trans hM) (hIdx.trans hM)
    (factorSelect_fields a id g hg le_rfl hfield) (by omega)).trans hB

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSweepCompact
section
/-! # Static syntax of a repeated-box sweep

Each factor contributes its one-copy syntax exactly once per block. Copy multiplicities
affect the size of an address literal, never the number of stored instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Total mass for one sweep with a static node budget for each local factor. -/
def sweepMass (w : Factor → ℕ) (bs : List BoxBlock) : ℕ :=
  (bs.map fun b => 4 + b.factors.length + (b.factors.map w).sum).sum + 1

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem fragment_mass (w : Factor → ℕ) (b : BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 →
      (body f j off copy).mass ≤ w f) :
    (b.fragment start body).mass ≤ 3 + b.factors.length + (b.factors.map w).sum := by
  let emit (z : Factor × ℕ) := body z.1
    (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
    (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0)
  have hh := sum_map_mono b.factors.zipIdx (Stmt.mass ∘ emit) (w ∘ Prod.fst)
    (fun z hz => h z.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)) _ _ _ le_rfl le_rfl le_rfl)
  have eq : b.factors.zipIdx.map (w ∘ Prod.fst) = b.factors.map w := by
    rw [← List.map_map, List.zipIdx_map_fst]
  rw [eq] at hh
  change 2+(sequence (b.factors.zipIdx.map emit)).mass ≤ _
  rw [mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  omega

/-- A static copy of each factor body, its row delimiter, and one loop header per block. -/
theorem sweep_mass_le (w : Factor → ℕ) (bs : List BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 → (body f j off copy).mass ≤ w f) :
    (sweep body bs start).mass ≤ sweepMass w bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    have hb := fragment_mass w b body start (h b List.mem_cons_self)
    have ht := ih (start + b.copies*b.factors.length) (fun y hy => h y (.tail _ hy))
    simp only [sweep,Stmt.mass,sweepMass,List.map_cons,List.sum_cons] at ht ⊢
    omega

/-- Numeric literals introduced by the box header and the starting row number, before
any local factor-specific checks. -/
def BoxBlock.HeaderBound (b : BoxBlock) (M : ℕ) : Prop :=
  b.base ≤ M ∧ b.stride ≤ M ∧ b.copies ≤ M ∧ b.factors.length ≤ M

private theorem fragment_field (b : BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hb : b.HeaderBound M) (hs : start ≤ M) (hM : M ≤ B)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.field ≤ M → off.field ≤ M → copy.field ≤ M →
      (body f j off copy).field ≤ B) : (b.fragment start body).field ≤ B := by
  obtain ⟨hbase,hstride,hcopies,hlen⟩ := hb
  apply max_le (hcopies.trans hM) (field_sequence_le _ ?_)
  intro t ht
  obtain ⟨⟨f,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  have hget := List.mem_zipIdx_iff_getElem?.mp hi
  have hix := (List.getElem?_eq_some_iff.mp hget).1
  apply h f (List.mem_of_getElem? hget) _ _ _ <;> simp only [NatExpr.field,max_le_iff] <;> omega

/-- All derived start indices are bounded by the last global occurrence number, while
the lexical index and per-block offsets use only the public header fields. -/
theorem sweep_field_le (bs : List BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hM : M ≤ B) (hs : start + (bs.map fun b => b.copies*b.factors.length).sum ≤ M)
    (hb : ∀ b ∈ bs, b.HeaderBound M)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.field ≤ M → off.field ≤ M → copy.field ≤ M → (body f j off copy).field ≤ B) :
    (sweep body bs start).field ≤ B := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons] at hs
    apply max_le (fragment_field _ _ _ (hb _ List.mem_cons_self) (by omega) hM (h _ List.mem_cons_self))
    exact ih _ (by omega) (fun x hx => hb x (.tail _ hx)) (fun x hx => h x (.tail _ hx))

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellGadgetFinishCompact
section
/-! # Binary subtotal comparisons in the public generator description -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Address leaves may add nodes to the syntax mass, beyond the Boolean gate count. -/
theorem Term.nodes_le_mass (t : Term) : t.nodes ≤ t.mass := by
  induction t <;> simp_all [nodes,mass] <;> omega

private theorem mass_all (l : List Term) :
    (Term.all l).mass = (l.map Term.mass).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Term.all,Term.mass] at ih ⊢; omega

/-- One constant-size comparison per reported bit, including its Boolean equality gates. -/
theorem digitChecks_mass (off : ℕ) (bits : List ℕ) :
    (digitChecks off bits (.index 0)).mass = 16*bits.length+1 := by
  simp [digitChecks,mass_all,List.map_map,Function.comp_def,Term.mass,NatExpr.mass,List.map_const']
  omega

/-- The final candidate loop contributes a constant number of syntax nodes plus a
linear scan of the binary reported digits, independently of its numerical trip count. -/
theorem finishCount_mass_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).mass ≤ 500*(bits.length+1) := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hm : flag.mass = 8 := rfl
  have ha := (flag.implies (digitChecks off bits (.index 0))).guard_mass_le
  have hb := flag.not.guard_mass_le
  change 2 + (5 + (flag.implies _).guard.mass + flag.not.guard.mass) ≤ _
  simp only [Term.implies,Term.mass,digitChecks_mass,hm] at ha hb ⊢
  omega

private theorem fields_all (ts : List Term) {B : ℕ} (h : ∀ t ∈ ts, t.Fields B) : (Term.all ts).Fields B := by
  induction ts with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih (fun t ht => h t (.tail _ ht))⟩

private theorem digits_fields (off : ℕ) (bits : List ℕ) {B : ℕ}
    (h : ∀ b ∈ bits, off+b ≤ B) (hl : bits.length ≤ B) :
    (digitChecks off bits (.index 0)).Fields B := by
  apply fields_all
  intro t ht
  obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hit,hai⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
  rw [Term.fields_equal]
  exact ⟨h _ (hai ▸ List.getElem_mem _),Nat.zero_le _,hit.le.trans hl⟩

/-- The candidate cutoff is at most the actual occurrence cap. It contributes no
exponential literal even for a long reported field. -/
theorem finishCount_field_le (base off cap : ℕ) (bits : List ℕ) {B : ℕ}
    (hb : base ≤ B) (hc : cap+1 ≤ B) (ha : ∀ b ∈ bits, off+b ≤ B)
    (hd : 16*bits.length+20 ≤ B) : (finishCount base off cap bits).field ≤ B := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hf : flag.Fields B := by
    simp [flag,Prefix.flagTerm,Term.Fields,NatExpr.field,hb,hc]
  have hu := digits_fields off bits ha (by omega)
  have ht := Nat.min_le_left cap (2^bits.length-1)
  apply max_le hc (max_le (max_le (max_le (Nat.zero_le _) (ht.trans (by omega))) (Nat.zero_le _)) ?_)
  refine max_le (Term.guard_field_le _ (show (flag.implies _).Fields B from ⟨hf,hu⟩) ?_)
    (Term.guard_field_le _ (show flag.not.Fields B from hf) ?_)
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.implies,Term.mass,Prefix.mass_flagTerm,NatExpr.mass,digitChecks_mass]; omega
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.mass,Prefix.mass_flagTerm,NatExpr.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCellDirectory
section
/-! # Physical sparse entries for a finite-field bit network

Both ends of each internal lane read one and the same bank address. The local
row number follows the little-endian convention of the private cell checker.
Every scalar, including zero, is stored as an ordinary finite-field position.
A degree-three site with unit lanes therefore needs at most eight positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A bit of an original internal cable or one external port. -/
abbrev Wire := (Σ e : N.Edge, Fin (N.width e)) ⊕ (Σ p : P, Fin (bits p))

/-- Number the private cable bits first, followed by the externally supplied
terminal bits. The field table reader and the sparse macro use this same order. -/
noncomputable def wireNumber : Wire N ≃ Fin (Fintype.card (Wire N)) :=
  ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv).trans
    (finCongr (Fintype.card_sum ..).symm)

/-- Private bit positions form the initial interval of the assignment bank. -/
theorem number_internal (e : Σ k : N.Edge, Fin (N.width k)) :
    (wireNumber N (.inl e)).val = (Fintype.equivFin _ e).val := rfl

/-- Supplied port values immediately follow all private cable bits. -/
theorem number_external (p : Σ k : P, Fin (bits k)) :
    (wireNumber N (.inr p)).val = Fintype.card (Σ k : N.Edge, Fin (N.width k)) +
      (Fintype.equivFin _ p).val := rfl

/-- Original lanes incident to a site, in the domain of its local table. -/
abbrev Lane (s : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = s ∨ N.dst e = s}, Fin (N.width e.val)) ⊕
  (Σ p : {p : P // N.attach p = s}, Fin (bits p.val))

/-- The endpoint and external port restrictions name a bit without copying it. -/
def wire (s : N.Site) : Lane N s → Wire N
  | .inl ⟨e,j⟩ => .inl ⟨e.val,j⟩
  | .inr ⟨p,j⟩ => .inr ⟨p.val,j⟩

/-- Fixed scalar-independent addresses of the one-copy lane names. -/
noncomputable def addresses (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (Lane N s)) => (wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm i))).val

/-- One row of the literal site table, with all incidence and port bits decoded. -/
noncomputable def row {F : Type*} (table : N.Tables F) (s : N.Site) (k : ℕ) : F :=
  table s (fun e j => k.testBit (Fintype.equivFin (Lane N s) (.inl ⟨e,j⟩)).val)
    (fun p j => k.testBit (Fintype.equivFin (Lane N s) (.inr ⟨p,j⟩)).val)

variable {F : Type*} [Fintype F]

/-- Literal field-code positions, ordered by the private checker's row numbering. -/
noncomputable def rowIds (table : N.Tables F) (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (2^Fintype.card (Lane N s)) => (Fintype.equivFin F (row N table s i.val)).val

/-- One stored sparse factor for an actual input site. -/
noncomputable def factor (table : N.Tables F) (s : N.Site) : Factor := .gadget (addresses N s) (rowIds N table s)

/-- The private store bound for a site having at most three incident bits. -/
theorem literal_size (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (addresses N s).length ≤ 3 ∧ (rowIds N table s).length ≤ 8 :=
  ⟨by simpa [addresses] using h, by simpa [rowIds] using Nat.pow_le_pow_right (by decide : 0 < 2) h⟩

/-- One physical bank carries all selected cable bits and supplied external port bits.
Unused addresses can be used by the verifier for independent auxiliary fields. -/
noncomputable def bank (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (j : ℕ) : Bool :=
  if h : j < Fintype.card (Wire N) then
    match (wireNumber N).symm ⟨j,h⟩ with
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i
  else tail j

omit [Fintype F] in
/-- The two ends of a cable and the attached external ports all read their
original values at the address selected by the row encoding. -/
theorem row_read (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (table : N.Tables F) (s : N.Site) :
    row N table s (word (bank N a x tail) (addresses N s)) = N.read table a x s := by
  have digit (u : Lane N s) :
      (word (bank N a x tail) (addresses N s)).testBit (Fintype.equivFin (Lane N s) u).val =
      bank N a x tail (wireNumber N (wire N s u)).val := by
    have hu := (Fintype.equivFin (Lane N s) u).isLt
    rw [word_digit _ _ _ (by simpa only [addresses,List.length_ofFn] using hu)]
    simp [addresses]
  have atWire (u : Wire N) : bank N a x tail (wireNumber N u).val =
      u.elim (fun e => a e.1 e.2) (fun p => x p.1 p.2) := by
    rw [bank,dite_eq_left (wireNumber N u).isLt,Fin.eta,Equiv.symm_apply_apply]
    cases u <;> rfl
  unfold row Network.read
  simp only [digit,atWire,wire,Sum.elim_inl,Sum.elim_inr]

/-- The actual sparse checker returns precisely the original field table position.
This remains a successful observation when the associated scalar equals zero. -/
theorem observe_factor (table : N.Tables F) (s : N.Site) (a : N.Assignment) (x : Ports bits) (tail : ℕ → Bool) (copy : ℕ) :
    (factor N table s).observe (bank N a x tail) 0 copy = some (false, some (Fintype.equivFin F (N.read table a x s)).val) := by
  let j := word (bank N a x tail) (addresses N s)
  have hj : j < 2^Fintype.card (Lane N s) := by simpa only [j,addresses,List.length_ofFn] using word_bound (bank N a x tail) (addresses N s)
  simp only [factor,Factor.observe,Nat.zero_add]
  rw [show (fun z : ℕ => z) = id from rfl,List.map_id]
  have hr : (rowIds N table s)[j]? = some (Fintype.equivFin F (row N table s j)).val := by
    rw [List.getElem?_eq_getElem (by simpa only [rowIds,List.length_ofFn] using hj)]
    simp only [rowIds,List.getElem_ofFn]
  rw [hr]
  simp [j,row_read]

end FieldDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalGroupLoad
section
/-! # Communication and delivery widths at a grouping symbol -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- The shared lists incident to a symbol. A same-symbol row has no shared list. -/
def incidentWidth {n d : ℕ} (blocks K h : ℕ) (D : LengthDeclaration n d) (s : Fin d) :=
  ∑ t : Fin d, if s = t then 0 else
    D.2 (Sym2.mk s t) D.1 + rowSelectorBits n d blocks K h D.1 (Sym2.mk s t)

/-- All delivery bits whose receiving cell is in a specified symbol group. -/
def incomingWidth {n d : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (w : A → ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ a, if label (recv a) i = s then w a else 0

/-- A label's unit-bit delivery count equals the sum of the actual widths of
the delivery descriptors at that label. -/
theorem datum_load_eq_widths {n d : ℕ} {Cell A : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (w : A → ℕ) (u : Label (n+1) d) :
    Balancing.load (Balancing.datum (fun b : Balancing.Bits w => recv b.1) u) label =
      ∑ a, if label (recv a) = u then (w a : ℝ) else 0 := by
  simp only [Balancing.load,Balancing.hit,Balancing.datum,Finset.mem_singleton,forall_eq]
  rw [Balancing.sum_bits w (fun a => if label (recv a) = u then (1 : ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamOpcodeDispatch
section


/-! # Physical word instructions in a signed RAM block

The fixed control dispatches each native arithmetic instruction on bit stacks. Division and
remainder first scan and restore the *original* divisor, including when it is also the output
register. Binary guesses, shared-memory loads/stores and private calls reach distinct typed
exits. No instruction consults shared memory during this preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode.Dispatch

open VPVNP.RAMTape VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {p r k m w : ℕ}

/-- Control states for the ordinary dispatcher, the divisor check and its typed exits. -/
inductive Label (P : Program p r k m) where
  | enter (pc : Fin p)
  | preflight (pc : Fin p) (operand : Fin r) (q : SuccessorEnds.State)
  | select (idReg address length : Fin r) (next : Fin p) (q : TeamOpcodeSelect.State m)
  | isa (q : ISA.State P.base)
  | exit (out : Exit p r m)
  deriving Fintype

/-- The arithmetic preparation table, independent of the runtime word width. -/
def rows (P : Program p r k m) : StackCode (ISA.Port r k) (Label P)
  | .enter pc => match P.tag pc with
    | .sign b next => .goto (.exit (.sign b next))
    | .call j a l next => .goto (.exit (.call j a l next))
    | .callReg idReg a l next => .goto (.select idReg a l next .enter)
    | .native => let i := P.base.code pc
                 if permitted i then match divisor i with
                   | some y => .goto (.preflight pc y (.read false false))
                   | none => .goto (.isa (ISA.entry P.base pc))
                 else .goto (.exit (.native .reject))
  | .preflight pc _ (.done _ nz) =>
    .goto (if nz then .isa (ISA.entry P.base pc) else .exit (.native .reject))
  | .preflight pc operand q =>
    (SuccessorEnds.code (.reg operand) (.work 15) q).rename id (Label.preflight pc operand)
  | .select _ a l next (.done j) => .goto (.exit (selectedExit j a l next))
  | .select idReg a l next q => (TeamOpcodeSelect.code m idReg q).rename id (Label.select idReg a l next)
  | .isa q => match ISA.resume? P.base q with
    | none => (ISA.code P.base q).rename id Label.isa
    | some cb => .goto (.exit (.native cb))
  | .exit _ => .halt true

private theorem install_id {K : Type*} (base small : Stacks K) : installStacks id base small = small := by
  funext i; exact installStacks_at Function.injective_id ..

private theorem native_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let i := P.base.code s.pc
    let cb := ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)
    ∃ t ≤ 100*(w+1)^2 + 3, StackRuns (rows P) t (.isa (ISA.entry P.base s.pc))
      (ISA.configBank pub s.logged) (.exit (.native cb)) (ISA.configBank pub (ISA.post i pub s.logged)) := by
  intro i cb
  obtain ⟨t, ht, run⟩ := ISA.dispatch_step P.base pub s.logged
  have hc (q) (h : (ISA.code P.base q).returns = false) :
      rows P (.isa q) = (ISA.code P.base q).rename id Label.isa := by
    simp only [rows, ISA.resume_none_of_continuing _ _ h]
  have lifted := run.lift id Function.injective_id Label.isa (ISA.configBank pub s.logged) hc
  simp only [install_id] at lifted
  let b := ISA.configBank pub (ISA.post i pub s.logged)
  have last : StackRuns (rows P) 1 (.isa (ISA.callback P.base cb)) b (.exit (.native cb)) b :=
    .cons (.goto (by simp [rows])) (.nil ..)
  change t ≤ 100*(w+1)^2*(0+1)+2 at ht
  exact ⟨t+1, by omega, lifted.trans last⟩

private theorem preflight_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (y : Fin r) :
    let z := s.reg y
    let endLabel : Label P := if z ≠ 0 then .isa (ISA.entry P.base s.pc) else .exit (.native .reject)
    StackRuns (rows P) (4*w+3) (.preflight s.pc y (.read false false)) (ISA.configBank pub s.logged)
      endLabel (ISA.configBank pub s.logged) := by
  intro z endLabel
  let bank := ISA.configBank pub s.logged
  let scanner := SuccessorEnds.code (ISA.Port.reg y : ISA.Port r k) (.work 15)
  have hc (q) (h : (scanner q).returns = false) :
      rows P (.preflight s.pc y q) = (scanner q).rename id (Label.preflight s.pc y) := by
    cases q <;> first | rfl | contradiction
  have hr := SuccessorEnds.word_run (ISA.Port.reg y) (.work 15) (by intro h; cases h) bank z rfl rfl
  have lift := hr.lift id Function.injective_id (Label.preflight s.pc y) bank hc
  simp only [install_id] at lift
  have hz : decide (0 < z.val) = decide (z ≠ 0) := by simp [Fin.pos_iff_ne_zero]
  have tail : StackRuns (rows P) 1 (.preflight s.pc y (.done (decide (z.val+1 < 2^w)) (decide (0<z.val))))
      bank endLabel bank := by
    refine .cons (.goto ?_) (.nil ..)
    simp only [rows, hz, decide_eq_true_eq, endLabel]
  exact lift.trans tail

/-- The actual named-stack table produces the native instruction's signed/probe/call exit
and the correct post-instruction register bank in a quadratic number of elementary steps. -/
theorem step (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let prepared := prepare P pub s
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (ISA.configBank pub s.logged)
      (.exit prepared.1) (ISA.configBank pub prepared.2) := by
  intro result
  have spare : 4*w + 7 ≤ 10*(w+1)^2 := by nlinarith [Nat.zero_le (w*w)]
  have cap : 1 ≤ 110*(w+1)^2 := by nlinarith
  cases tag : P.tag s.pc with
  | sign b pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | call j a l pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | callReg idReg addr len pc =>
    let bank := ISA.configBank pub s.logged
    let j := TeamOpcodeSelect.select m (s.reg idReg).val
    have run := TeamOpcodeSelect.run_linked m idReg bank (s.reg idReg) rfl rfl
      (rows P) (Label.select idReg addr len pc) (by
        intro q hc; cases q <;> first | rfl | simp [TeamOpcodeSelect.code] at hc)
    have first : StackRuns (rows P) 1 (.enter s.pc) bank (.select idReg addr len pc .enter) bank :=
      .cons (.goto (by simp [rows,tag])) (.nil ..)
    have last : StackRuns (rows P) 1 (.select idReg addr len pc (.done j)) bank (.exit (selectedExit j addr len pc)) bank :=
      .cons (.goto rfl) (.nil ..)
    exact ⟨1+(4*w+6)+1,by nlinarith [Nat.zero_le (w*w)],by simpa only [result,prepare,tag] using (first.trans run).trans last⟩
  | native =>
    let i := P.base.code s.pc
    by_cases allow : permitted i = true
    · cases hd : divisor i with
      | none =>
        have hg : enabled i s = true := by simp [enabled, allow, hd]
        obtain ⟨t, ht, run⟩ := native_run P pub s
        refine ⟨t+1, by nlinarith, .cons (.goto (q' := .isa (ISA.entry P.base s.pc)) ?_) ?_⟩
        · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
        · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, ↓reduceIte] using run
      | some y =>
        have pre := preflight_run P pub s y
        dsimp only at pre
        have hg : enabled i s = decide (s.reg y ≠ 0) := by simp [enabled, allow, hd]
        by_cases nz : s.reg y ≠ 0
        · obtain ⟨t, ht, run⟩ := native_run P pub s
          refine ⟨(4*w+3+t)+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · rw [ite_eq_left nz] at pre
            have valid : enabled i s = true := hg.trans (decide_eq_true nz)
            simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, valid, ↓reduceIte] using pre.trans run
        · refine ⟨4*w+3+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, nz, decide_false,
              Bool.false_eq_true, ↓reduceIte] using pre
    · have dis : permitted i = false := Bool.eq_false_iff.mpr allow
      have hg : enabled i s = false := by simp [enabled, dis]
      refine ⟨1, cap, .cons (.goto (q' := .exit (.native .reject)) ?_) ?_⟩
      · simp only [rows, tag]; change (if permitted i then _ else _) = _; simp [dis]
      · simp only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, Bool.false_eq_true, ↓reduceIte]
        exact .nil ..

end TeamOpcode.Dispatch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0198x4
section


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClock
section
/-!
# Processor clock and architecture on a common stack bank

The word dispatcher uses the persistent architectural register bank. Its clock
guard has six separate registers. A private call copies its length from the
architectural bank, and a successful instruction records its first probe tick
on a separate stack. No architectural register is changed by this clock code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Work port layout of the callback loop. The private burst cap is a read-only parameter. -/
inductive Port (r k : ℕ) where
  | isa (port : ISA.Port r k)
  | meter (port : ISA.Port 6 0)
  | stamp | copyScratch | maxBurst
  deriving DecidableEq, Fintype

/-- Put the logged architectural bank and the six-word clock bank at disjoint physical ports. -/
def banks (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg : Fin 6 → Word w)
    (maxBurst : Word w) (stamp : List Bool) : Stacks (Port r k)
  | .isa u => ISA.configBank pub s u
  | .meter u => ISA.bank Fin.elim0 0 reg [] u
  | .stamp => stamp
  | .copyScratch => []
  | .maxBurst => wordBits maxBurst

/-- Canonical instruction entry; no previous probe data or transient burst word is available. -/
def bank (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (H left elapsed maxBurst : Word w) :
    Stacks (Port r k) := banks pub s.logged (chargeRegisters H left elapsed 0) maxBurst []

/-- Replace a word stack from a disjoint read-only source, preserving its bit order. -/
def assign (src dst : Port r k) : FiniteRoutine (Port r k) :=
  (SliceArithmetic.CallClear.clear dst).followedBy
    (SuccessorFields.prependCopy src dst Port.copyScratch)

/-- Copying the length register into the meter takes a linear number of bit instructions
and preserves the actual program state at a handoff. -/
theorem assign_runs (src dst : Port r k) (hd : src ≠ dst) (hs : src ≠ .copyScratch)
    (ht : dst ≠ .copyScratch) (s : Stacks (Port r k)) (hc : s .copyScratch = []) :
    (assign src dst).Runs ((s dst).length+1+(5*(s src).length+2)) s (Function.update s dst (s src)) := by
  have clear := SliceArithmetic.CallClear.clear_runs dst s
  have copy := SuccessorFields.prependCopy_runs src dst Port.copyScratch hd hs ht
    (Function.update s dst []) (by simp [Function.update_of_ne ht.symm, hc])
  simp only [Function.update_of_ne hd, Function.update_self, List.append_nil, Function.update_idem] at copy
  exact clear.followedBy copy

/-- The chosen private-call length is the current word in the named register. -/
def stageLength (length : Fin r) : FiniteRoutine (Port r k) := assign (.isa (.reg length)) (.meter (.reg 3))

private theorem banks_update (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) (dst : Fin 6) (x : Word w) :
    Function.update (banks pub s reg max stamp) (.meter (.reg dst)) (wordBits x) =
      banks pub s (Function.update reg dst x) max stamp := by
  funext u
  cases u with
  | meter v =>
    cases v with
    | reg j => by_cases h : j = dst <;> simp [banks, ISA.bank, h]
    | pub j => exact Fin.elim0 j
    | persistent | work | logPort => simp [banks, ISA.bank]
  | isa | stamp | copyScratch | maxBurst => simp [banks]

/-- Physical staging from an existing RAM register, including when its word is zero. -/
theorem stageLength_runs (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (j : Fin r) :
    (stageLength (k := k) j).Runs (6*w+3) (bank pub s H left elapsed max)
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg j)) max []) := by
  have h := assign_runs (Port.isa (.reg j)) (.meter (.reg 3)) (by simp) (by simp) (by simp)
    (bank pub s H left elapsed max) rfl
  have he : Function.update (chargeRegisters H left elapsed 0) 3 (s.reg j) =
      chargeRegisters H left elapsed (s.reg j) := by funext a; fin_cases a <;> rfl
  change (stageLength j).Runs ((wordBits (0 : Word w)).length+1+(5*(wordBits (s.reg j)).length+2))
    _ (Function.update (banks pub s.logged (chargeRegisters H left elapsed 0) max [])
      (.meter (.reg 3)) (wordBits (s.reg j))) at h
  rwa [length_wordBits, length_wordBits, show w+1+(5*w+2)=6*w+3 by omega, banks_update, he] at h

/-- Replace only the meter bank after a word-kernel operation. -/
theorem install_meter (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w)
    (max : Word w) (stamp : List Bool) :
    installStacks Port.meter (banks pub s reg max stamp) (ISA.bank Fin.elim0 0 reg' []) =
      banks pub s reg' max stamp := by
  funext u
  cases u with
  | meter v => exact installStacks_at (fun _ _ h => Port.meter.inj h) _ _ _
  | isa | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Replace only the architecture bank after dispatching an opcode. -/
theorem install_isa (pub : Fin k → Word w) (s s' : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    installStacks Port.isa (banks pub s reg max stamp) (ISA.configBank pub s') =
      banks pub s' reg max stamp := by
  funext u
  cases u with
  | isa v => exact installStacks_at (fun _ _ h => Port.isa.inj h) _ _ _
  | meter | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Install a meter operation without disturbing any saved probe or architectural operand. -/
theorem meter_runs {a : FiniteRoutine (ISA.Port 6 0)} {t : ℕ} (pub : Fin k → Word w)
    (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w) (max : Word w) (stamp : List Bool)
    (h : a.Runs t (ISA.bank Fin.elim0 0 reg []) (ISA.bank Fin.elim0 0 reg' [])) :
    (a.onPorts Port.meter).Runs t (banks pub s reg max stamp) (banks pub s reg' max stamp) := by
  simpa only [install_meter] using a.runs_onPorts (fun _ _ h => Port.meter.inj h) (banks pub s reg max stamp) h

/-- Clear the staged burst and arithmetic result words to the canonical zero word. -/
def clearMeter : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral 0 (3 : Fin 6)).followedBy (ISA.loadLiteral 0 (5 : Fin 6))).onPorts Port.meter

/-- Clearing the staging registers restores the entry invariant while preserving the stamp. -/
theorem clearMeter_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q scratch max : Word w) (stamp : List Bool) :
    clearMeter.Runs (2*(8*w+3)) (banks pub s ![H,left,elapsed,q,1,scratch] max stamp)
      (banks pub s (chargeRegisters H left elapsed 0) max stamp) := by
  let reg := ![H,left,elapsed,q,(1 : Word w),scratch]
  let r' := Function.update reg (3 : Fin 6) (0 : Word w)
  have first := ISA.loadLiteral_run 0 3 Fin.elim0 (0 : Word w) reg []
  have second := ISA.loadLiteral_run 0 5 Fin.elim0 (0 : Word w) r' []
  have he : Function.update r' 5 (Fin.ofNat (2^w) 0) = chargeRegisters H left elapsed 0 := by
    funext j; fin_cases j <;> rfl
  rw [he] at second
  exact meter_runs pub s reg _ max stamp (by simpa only [two_mul] using first.followedBy second)

/-- After a successful charge, subtract the private burst length from the new elapsed
tick. This recovers the first probe time, one past the previous logical tick. -/
def finishCharge : FiniteRoutine (Port r k) :=
  (((Arithmetic.sub.code 5 2 3).onPorts Port.meter).followedBy
    (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch)).followedBy clearMeter

/-- The first probe timestamp is saved separately, even when the private call reads zero
words. Transient meter words are cleared before the callback takes control. -/
theorem finishCharge_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q max : Word w) (pass : decision H.val left.val q.val = .execute)
    (safe : elapsed.val+left.val < 2^w) :
    ∃ T ≤ 150*(w+1)^2 + 5*w+2 + 2*(8*w+3), finishCharge.Runs T
      (banks pub s (chargedRegisters H left elapsed q) max [])
      (banks pub s (chargeRegisters (packed w (H.val-(1+q.val))) (packed w (left.val-(1+q.val)))
        (packed w (elapsed.val+(1+q.val))) 0) max (wordBits (packed w (elapsed.val+1)))) := by
  let reg := chargedRegisters H left elapsed q
  let firstTick := packed w (elapsed.val+1)
  let r' := Function.update reg (5 : Fin 6) firstTick
  obtain ⟨t, ht, hr⟩ := Arithmetic.runs Arithmetic.sub (5 : Fin 6) 2 3 Fin.elim0 (0 : Word w) reg []
  obtain ⟨_, _, htime⟩ := charge_values H left elapsed q pass safe
  have hv : Arithmetic.sub.eval (reg 2).val (reg 3).val = elapsed.val+1 := by
    change (packed w (elapsed.val+(1+q.val))).val - q.val = elapsed.val+1
    rw [htime]; omega
  rw [hv] at hr
  have first := meter_runs pub s reg r' max [] hr
  let b := banks pub s r' max []
  have second := SuccessorFields.prependCopy_runs (Port.meter (.reg 5)) Port.stamp Port.copyScratch
    (by simp) (by simp) (by simp) b rfl
  have hst : Function.update b Port.stamp (wordBits firstTick ++ []) =
      banks pub s r' max (wordBits firstTick) := by
    funext u; cases u <;> simp [banks, b]
  change (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch).Runs
    (5*(wordBits firstTick).length+2) b (Function.update b Port.stamp (wordBits firstTick ++ [])) at second
  rw [hst, length_wordBits] at second
  let h' := packed w (H.val-(1+q.val))
  let g' := packed w (left.val-(1+q.val))
  let e' := packed w (elapsed.val+(1+q.val))
  have he : r' = ![h',g',e',q,(1 : Word w),firstTick] := by funext j; fin_cases j <;> rfl
  have last := clearMeter_runs pub s h' g' e' q firstTick max (wordBits firstTick)
  rw [← he] at last
  exact ⟨t+(5*w+2)+2*(8*w+3), by omega, (first.followedBy second).followedBy last⟩

end TeamLocalClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.TeamLocalClockStartupLayout
section
/-!
# Wiring the successor decoder directly into the local processor

Register words land on the architectural ISA register stacks and the last
word lands on clock register two. Status, PC, scratch and unread incident
data have their own ports beside the existing local clock bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {p r k w : ℕ}

/-- Physical startup stacks beside the architecture and meter. -/
inductive Port (r k : ℕ) where
  | wire | width | tmp | tag | pc | clock (u : TeamLocalClock.Port r k)
  deriving DecidableEq, Fintype

/-- The first word is the PC, the middle words are ISA registers and the last is elapsed time. -/
def fieldPort : Fin (r + 2) → Port r k :=
  Fin.cons .pc (Fin.snoc (fun i => .clock (.isa (.reg i))) (.clock (.meter (.reg 2))))

/-- Installation of the canonical frame decoder at the startup bank. -/
def codecPorts : Codec.Port r → Port r k
  | .field i => fieldPort i
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag

private def sourcePort : Port r k → Codec.Port r
  | .clock (.isa (.reg i)) => .field i.castSucc.succ
  | .clock (.meter (.reg _)) => .field (Fin.last r).succ
  | .pc => .field 0
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .clock _ => .tmp

theorem codecPorts_injective : Function.Injective (@codecPorts r k) := by
  apply Function.LeftInverse.injective (g := sourcePort)
  intro a
  cases a with
  | field i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp only [codecPorts, fieldPort, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
          sourcePort]
  | _ => rfl

/-- Architectural register values recovered from a canonical incoming frame. -/
def registers : Frame w r → Fin r → Word w
  | .live _ regs _ => regs
  | .accepted _ => fun _ => 0

def pcWord : Frame w r → Word w
  | .live pc _ _ => pc
  | .accepted _ => 0

private theorem words_eq (f : Frame w r) :
    f.words = List.ofFn (Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ']
  cases f <;> simp [Frame.words, Frame.elapsed, registers, pcWord, List.concat_eq_append,
    List.ofFn_const]

private theorem field_word (f : Frame w r) (i : Fin (r + 2)) :
    Codec.fields f i =
      wordBits ((Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed) :
        Fin (r + 2) → Word w) i) := by
  unfold Codec.fields
  congr 1
  simp only [List.get_eq_getElem, Fin.val_cast, words_eq f, List.getElem_ofFn]

/-- Bank after a decoded frame has been installed, with the public local block and global count. -/
def decoded (pub : Fin k → Word w) (f : Frame w r) (H global max : Word w)
    (suffix : List Bool) : Stacks (Port r k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tag => [f.halted]
  | .pc => wordBits (pcWord f)
  | .tmp => []
  | .clock (.isa u) => ISA.bank pub 0 (registers f) [] u
  | .clock (.meter u) => ISA.bank Fin.elim0 0 (chargeRegisters H global f.elapsed 0) [] u
  | .clock .stamp | .clock .copyScratch => []
  | .clock .maxBurst => wordBits max

/-- The entry stack bank contains raw incident bits, public initialization words and
empty decoder destinations. It depends only on the raw message and public parameters. -/
noncomputable def input (pub : Fin k → Word w) (H limit max : Word w) (raw : List Bool) :
    Stacks (Port r k) :=
  installStacks codecPorts (decoded pub (.accepted 0) H limit max []) (Codec.incoming r w raw)

theorem decoded_codec (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Codec.Port r) :
    decoded pub f H g max suffix (codecPorts u) = Codec.bank f suffix u := by
  cases u with
  | field i =>
    change decoded pub f H g max suffix (fieldPort i) = Codec.fields f i
    rw [field_word]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp [fieldPort, decoded, ISA.bank, chargeRegisters]
  | _ => rfl

private theorem decoded_outside (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Port r k) (outside : ∀ v, codecPorts v ≠ u) :
    decoded pub f H g max suffix u = decoded pub (.accepted 0) H g max [] u := by
  cases u with
  | wire => exact (outside .wire rfl).elim
  | width => exact (outside .width rfl).elim
  | tmp => exact (outside .tmp rfl).elim
  | tag => exact (outside .tag rfl).elim
  | pc => exact (outside (.field 0) rfl).elim
  | clock u =>
    cases u with
    | isa u =>
      cases u with
      | reg i =>
        apply False.elim (outside (.field i.castSucc.succ) ?_)
        simp [codecPorts, fieldPort]
      | _ => rfl
    | meter u =>
      cases u with
      | reg i =>
        have h : i ≠ 2 := by
          rintro rfl
          apply outside (.field (Fin.last r).succ)
          simp [codecPorts, fieldPort]
        fin_cases i <;> first | rfl | contradiction
      | _ => rfl
    | _ => rfl

/-- Frame decoding installs real register and clock words into their final physical ports. -/
theorem decoded_install (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) :
    installStacks codecPorts (input pub H g max (f.bits ++ suffix)) (Codec.bank f suffix) =
      decoded pub f H g max suffix := by
  apply installStacks_frame codecPorts_injective (decoded_codec pub f H g max suffix)
  intro u hu
  exact (decoded_outside pub f H g max suffix u hu).trans (installStacks_outside _ _ hu).symm

/-- A live frame gives exactly the bank expected by the local clock dispatcher. -/
theorem decoded_clock (pub : Fin k → Word w) (pc : Fin p) (z elapsed : Word w)
    (regs : Fin r → Word w) (H g max : Word w) (suffix : List Bool) (u : TeamLocalClock.Port r k) :
    decoded pub (.live z regs elapsed) H g max suffix (.clock u) =
      TeamLocalClock.bank pub ⟨pc, regs⟩ H g elapsed max u := by
  cases u <;> rfl

/-- Updating the clock bank leaves the instruction fields and unread link suffix in place. -/
theorem meter_install (pub : Fin k → Word w) (f : Frame w r) (H g g' max : Word w)
    (suffix : List Bool) :
    installStacks (Port.clock ∘ TeamLocalClock.Port.meter) (decoded pub f H g max suffix)
      (ISA.bank Fin.elim0 0 (chargeRegisters H g' f.elapsed 0) []) =
      decoded pub f H g' max suffix := by
  apply installStacks_frame (fun _ _ h => TeamLocalClock.Port.meter.inj (Port.clock.inj h))
  · intro u; rfl
  · intro u hu
    cases u with
    | clock u =>
      cases u with
      | meter v => exact (hu v rfl).elim
      | _ => rfl
    | _ => rfl

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamLocalClockLoop
section


/-! # Clocked physical opcode dispatch at a processor boundary

The opcode and its source registers determine the burst length before any
arithmetic updates, probes, private calls or path choices. The live PC label
is retained on a refusal. A successful charge stores the first probe time and
then enters the project's physical opcode implementation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Loop

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Static kind of an instruction at the point where its tick guard runs. -/
inductive Kind (r : ℕ) where
  | accept | reject | ordinary | burst (length : Fin r)
  deriving Fintype

/-- Native halts and forbidden opcodes are terminal; private macros take their burst
length from the named live register. -/
def kind (P : TeamOpcode.Program p r k m) (pc : Fin p) : Kind r :=
  match P.tag pc with
  | .call _ _ len _ | .callReg _ _ len _ => .burst len
  | .sign .. => .ordinary
  | .native => match P.base.code pc with
    | .accept => .accept
    | .reject | .loadPrivate .. | .storePrivate .. | .returnState .. => .reject
    | _ => .ordinary

/-- A refusal retains the fetched PC for the successor; a checked opcode exit requests
the actual callback with its freshly prepared architectural state. -/
inductive Exit (p r m : ℕ) where
  | accepted | reject | handoff (pc : Fin p) | callback (out : TeamOpcode.Exit p r m)
  deriving Fintype

/-- All labels of the fixed pre-callback code. -/
inductive Label (P : TeamOpcode.Program p r k m) where
  | enter (pc : Fin p)
  | size (pc : Fin p) (len : Fin r) (q : SuccessorCap.State)
  | stage (pc : Fin p) (len : Fin r) (q : (stageLength (k := k) len).State)
  | check (pc : Fin p) (q : StepState)
  | clear (out : Exit p r m) (q : (clearMeter (r := r) (k := k)).State)
  | finish (pc : Fin p) (q : (finishCharge (r := r) (k := k)).State)
  | opcode (q : TeamOpcode.Dispatch.Label P)
  | exit (out : Exit p r m)
  deriving Fintype

def sizePorts (len : Fin r) : TapeWord.ScanPort → Port r k
  | .left => .isa (.reg len)
  | .right => .maxBurst
  | .tmp => .meter (.work 0)
  | .out => .meter (.work 1)

private theorem sizePorts_inj (len : Fin r) : Function.Injective (sizePorts (k := k) len) := by
  intro u v he
  cases u <;> cases v <;> simp_all [sizePorts]

def sizeLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) (len : Fin r) :
    SuccessorCap.State → Label P
  | .done ok => if ok then .stage pc len (stageLength len).body.entry else .exit .reject
  | q => .size pc len q

def checkLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) : StepState → Label P
  | .done .handoff => .clear (.handoff pc) clearMeter.body.entry
  | .done .reject => .clear .reject clearMeter.body.entry
  | .done .execute => .finish pc finishCharge.body.entry
  | q => .check pc q

def opcodeLabel {P : TeamOpcode.Program p r k m} : TeamOpcode.Dispatch.Label P → Label P
  | .exit out => .exit (.callback out)
  | q => .opcode q

/-- The physical guard, charge, timestamp preparation and opcode dispatch share one table.
Its labels depend on the fixed program, not on the word width or processor length. -/
def rows (P : TeamOpcode.Program p r k m) : StackCode (Port r k) (Label P)
  | .enter pc => .goto (match kind P pc with
    | .accept => .exit .accepted
    | .reject => .exit .reject
    | .ordinary => .check pc (.guard (.scan false (.left true)))
    | .burst len => .size pc len (.left true))
  | .size pc len q => (SuccessorCap.code q).rename (sizePorts len) (sizeLabel pc len)
  | .stage pc len q => ((stageLength len).body.code q).rename id
      (fun u => u.elim (.check pc (.guard (.scan false (.left true)))) (.stage pc len))
  | .check pc q => (stepCode q).rename Port.meter (checkLabel pc)
  | .clear out q => (clearMeter.body.code q).rename id (fun u => u.elim (.exit out) (.clear out))
  | .finish pc q => (finishCharge.body.code q).rename id
      (fun u => u.elim (.opcode (.enter pc)) (.finish pc))
  | .opcode q => (TeamOpcode.Dispatch.rows P q).rename Port.isa opcodeLabel
  | .exit _ => .halt false

private theorem installRoutine {K Z : Type} [DecidableEq K] (routine : FiniteRoutine K) (C : StackCode K Z)
    (label : routine.State → Z) (exit : Z) (hc : ∀ q, C (label q) = (routine.body.code q).rename id
      (fun u => u.elim exit label)) {t : ℕ} {s b : Stacks K} (run : routine.Runs t s b) :
    StackRuns C t (label routine.body.entry) s exit b := by
  have h := run.lift id Function.injective_id (fun u => u.elim exit label) s (target := C) (by
    rintro (_ | q) hr
    · contradiction
    · exact hc q)
  have hi (v : Stacks K) : installStacks id s v = v := funext fun j => installStacks_at Function.injective_id s v j
  simpa only [hi, Option.elim_some, Option.elim_none] using h

/-- The literal word limit on a private read is checked against the actual live register
before entering the staging or metering code. -/
theorem size_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (8*w+2) (.size s.pc len (.left true)) (bank pub s H left elapsed max)
      (if s.reg len ≤ max then .stage s.pc len (stageLength len).body.entry else .exit .reject)
      (bank pub s H left elapsed max) := by
  have h := SuccessorCap.run_lift (sizePorts len) (sizePorts_inj len) (sizeLabel s.pc len)
    (target := rows P) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (bank pub s H left elapsed max)
    (show (wordBits (s.reg len)).length = (wordBits max).length by simp) rfl rfl
  change StackRuns (rows P) (8*(wordBits (s.reg len)).length+2) _ _
    (sizeLabel s.pc len (.done (decide (TapeWord.value (wordBits (s.reg len)) ≤ TapeWord.value (wordBits max))))) _ at h
  simpa only [length_wordBits, TapeWord.value_wordBits, sizeLabel, decide_eq_true_eq, Fin.le_def] using h

private theorem stage_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (6*w+3) (.stage s.pc len (stageLength len).body.entry) (bank pub s H left elapsed max)
      (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg len)) max []) :=
  installRoutine (stageLength (k := k) len) (rows P) (Label.stage s.pc len) _ (fun _ => rfl) (stageLength_runs ..)

private theorem check_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) :
    ∃ t ≤ 2*(8*w+2)+600*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max [])
      (checkLabel s.pc (.done (decision H.val left.val q.val)))
      (banks pub s.logged (if decision H.val left.val q.val = .execute then chargedRegisters H left elapsed q
        else chargeRegisters H left elapsed q) max []) := by
  obtain ⟨t, ht, hr⟩ := step_run H left elapsed q 0 []
  have h := hr.lift Port.meter (fun _ _ he => Port.meter.inj he) (checkLabel s.pc)
    (banks pub s.logged (chargeRegisters H left elapsed q) max []) (target := rows P) (by
      intro z hz; cases z with
      | guard | charge => rfl
      | done d => simp [stepCode] at hz)
  exact ⟨t, ht, by simpa only [install_meter, checkLabel] using h⟩

private theorem opcode_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.opcode (.enter s.pc)) (banks pub s.logged reg max stamp)
      (.exit (.callback (TeamOpcode.prepare P pub s).1)) (banks pub (TeamOpcode.prepare P pub s).2 reg max stamp) := by
  obtain ⟨t, ht, run⟩ := TeamOpcode.Dispatch.step P pub s
  have h := run.lift Port.isa (fun _ _ he => Port.isa.inj he) opcodeLabel (banks pub s.logged reg max stamp)
    (target := rows P) (by intro q hq; cases q <;> first | rfl | simp [TeamOpcode.Dispatch.rows] at hq)
  exact ⟨t, ht, by simpa only [install_isa, opcodeLabel] using h⟩

/-- Exact callback and physical bank produced after guard/charge for one staged opcode.
A refused handoff restores the entire entry bank. -/
def afterGuard (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) : Exit p r m × Stacks (Port r k) :=
  match decision H.val left.val q.val with
  | .handoff => (.handoff s.pc, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .execute => let prep := TeamOpcode.prepare P pub s
                (.callback prep.1, banks pub prep.2 (chargeRegisters (packed w (H.val-(1+q.val)))
                  (packed w (left.val-(1+q.val))) (packed w (elapsed.val+(1+q.val))) 0)
                  max (wordBits (packed w (elapsed.val+1))))

private theorem after_guard_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (H left elapsed q max : Word w) (safe : elapsed.val+left.val < 2^w) :
    ∃ t ≤ 1000*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max []) (.exit (afterGuard P pub s H left elapsed q max).1)
      (afterGuard P pub s H left elapsed q max).2 := by
  obtain ⟨t, ht, hcheck⟩ := check_run P pub s H left elapsed q max
  cases hd : decision H.val left.val q.val with
  | handoff =>
    have hc := installRoutine clearMeter (rows P) (.clear (.handoff s.pc)) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | reject =>
    have hc := installRoutine clearMeter (rows P) (.clear .reject) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | execute =>
    obtain ⟨tf, hf, finish⟩ := finishCharge_runs pub s.logged H left elapsed q max hd safe
    have hfinish := installRoutine finishCharge (rows P) (.finish s.pc) _ (fun _ => rfl) finish
    obtain ⟨top, ho, hop⟩ := opcode_run P pub s _ max (wordBits (packed w (elapsed.val+1)))
    simp only [hd, checkLabel, ↓reduceIte] at hcheck
    exact ⟨t+tf+top, by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd] using (hcheck.trans hfinish).trans hop⟩

/-- Native terminal instructions bypass charging; all other instructions use the pre-fetched
length, and a private call above the read cap is rejected before entering the guard. -/
def result (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) : Exit p r m × Stacks (Port r k) :=
  match kind P s.pc with
  | .accept => (.accepted, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .ordinary => afterGuard P pub s H left elapsed 0 max
  | .burst len => if s.reg len ≤ max then afterGuard P pub s H left elapsed (s.reg len) max
    else (.reject, bank pub s H left elapsed max)

/-- One concrete fixed table guards the whole instruction, stamps its first probe tick
and dispatches it on the actual `ISA.configBank`. Local refusal, over-budget rejection,
and native halt all return their prescribed architecture without executing the opcode. -/
theorem step (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (safe : elapsed.val + left.val < 2^w) :
    ∃ t ≤ 1050*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (bank pub s H left elapsed max)
      (.exit (result P pub s H left elapsed max).1) (result P pub s H left elapsed max).2 := by
  cases hk : kind P s.pc with
  | accept | reject =>
    exact ⟨1, by nlinarith [Nat.zero_le (w*w)], by simp only [result, hk]; exact .cons (.goto (by simp [rows, hk])) (.nil ..)⟩
  | ordinary =>
    obtain ⟨t, ht, hrun⟩ := after_guard_run P pub s H left elapsed 0 max safe
    simp only [result, hk]
    exact ⟨t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hrun⟩
  | burst len =>
    have hs := size_run P pub s H left elapsed max len
    by_cases hb : s.reg len ≤ max
    · rw [ite_eq_left hb] at hs
      obtain ⟨t, ht, run⟩ := after_guard_run P pub s H left elapsed (s.reg len) max safe
      have all := (hs.trans (stage_run P pub s H left elapsed max len)).trans run
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+(6*w+3)+t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) all⟩
    · rw [ite_eq_right hb] at hs
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hs⟩

end TeamLocalClock.Loop

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamLocalClockModel
section


/-!
# Finite program-counter labels and full-word successor frames

A decoded register message has a word-sized PC. The physical dispatcher names
only the valid labels of its fixed table. Encoding a valid finite PC commutes
with every adaptive RAM instruction, including the sign and private choice
tape of a subroutine. An out-of-range PC rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Model

open VPVNP BurstRAM RAMTape.PublicExprMachine Filter

variable {w p r k m : ℕ} {S R : Type*}

/-- Relabel only the continuing register state. Read addresses, intervals, private
choice identities, terminal signs and branch slots are preserved literally. -/
def mapControl (f : S → R) : TeamRAM.Instr w S → TeamRAM.Instr w R
  | .accept => .accept
  | .reject => .reject
  | .localStep next sign => .localStep (f next) sign
  | .choose next => .choose (f ∘ next)
  | .load a next => .load a (f ∘ next)
  | .store a v next => .store a v (f next)
  | .call a n run next => .call a n run (f next)

/-- The local memory actions are invariant under control relabeling. -/
theorem action_mapControl (f : S → R) (i : TeamRAM.Instr w S) :
    (mapControl f i).action = i.action := by cases i <;> rfl

/-- Successful private or ordinary continuations retain the same output sign. -/
theorem advance_mapControl (f : S → R) (i : TeamRAM.Instr w S) (bs : List Bool) (vs : List (Word w)) :
    (mapControl f i).advance bs vs = (i.advance bs vs).map (fun z => (f z.1,z.2)) := by
  cases i with
  | accept | reject => rfl
  | localStep next sign => cases bs <;> cases vs <;> rfl
  | choose next =>
    cases bs with
    | nil => rfl
    | cons b tail => cases tail <;> cases vs <;> rfl
  | load a next | store a _ next =>
    cases bs <;> cases vs with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  | call a n run next =>
    simp only [mapControl, TeamRAM.Instr.advance]
    split <;> simp [Option.map_map, Function.comp_def]

/-- Commuting with fetch suffices for equality of complete native signed event histories
on every initial memory and every proposed choice tape. -/
theorem execute_commutes (f : S → R) (P : S → TeamRAM.Instr w S) (T : R → TeamRAM.Instr w R)
    (h : ∀ s, T (f s) = mapControl f (P s)) (s : S) (mem : Memory w) (bs : List (List Bool)) :
    TeamRAM.execute T (f s) mem bs = TeamRAM.execute P s mem bs := by
  induction bs generalizing s mem with
  | nil => cases e : P s <;> simp [TeamRAM.execute, h, e, mapControl]
  | cons bits tail ih =>
    rw [TeamRAM.execute, TeamRAM.execute, h, action_mapControl]
    cases he : (P s).action with
    | none => rfl
    | some act =>
      simp only [advance_mapControl]
      cases ha : (P s).advance bits (TeamRAM.previous mem act) with
      | none => rfl
      | some result =>
        obtain ⟨next, sign⟩ := result
        simp only [Option.map_some, ih]

/-- Encode the fixed PC label and retain all architectural register words. -/
def encode (s : TeamOpcode.State w p r) : TeamTapeHandoff.Control w r := ⟨packed w s.pc.val, s.reg⟩

/-- The actual full-word fetch, using the physical finite-PC decoder before accessing the table. -/
def wordFetch (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) : TeamRAM.Instr w (TeamTapeHandoff.Control w r) :=
  match TeamLocalClockPC.lookup p s.pc.val with
  | .live pc => mapControl encode (P.fetch pub macros ⟨pc, s.regs⟩)
  | .accepted | .reject => .reject

/-- Every fixed table label has the same fetched instruction in the word-sized model. -/
theorem fetch_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) :
    wordFetch P pub macros (encode s) = mapControl encode (P.fetch pub macros s) := by
  rw [wordFetch, encode, TeamLocalClockPC.lookup_packed _ fits]

/-- An invalid full-word PC is rejected before indexing the finite program. -/
theorem fetch_badPC (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) (bad : p ≤ s.pc.val) :
    wordFetch P pub macros s = .reject := by
  rw [wordFetch, (TeamLocalClockPC.lookup_reject_iff ..).mpr bad]

/-- Full-word and finite-PC runs are identical on the exact choice blocks, at all memories. -/
theorem execute_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (start : TeamOpcode.State w p r) (mem : Memory w) (bits : List (List Bool)) :
    TeamRAM.execute (wordFetch P pub macros) (encode start) mem bits =
      TeamRAM.execute (P.fetch pub macros) start mem bits :=
  execute_commutes encode _ _ (fetch_encode P pub macros fits) start mem bits

/-- The quantitative typed handoff and sorted-record theorem for the actual finite
instruction-table program. One word-sized PC frame at each boundary represents precisely
the native finite-PC run, including the private word interval and all signed callbacks. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k m : ℕ}
      (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (limit : Word w),
      limit.val = TeamScales.ticks ξ teams n → ∀ I : ℕ, I ≤ teams*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → TeamTapeHandoff.cost es ≤ limit.val →
      let h := Nat.clog 2 (4*TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub macros) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : TeamTapeHandoff.Joint w r teams h,
          t.Valid hr (TeamScales.block ξ n) (wordFetch P pub macros) (encode start) limit I header es bits place := by
  filter_upwards [TeamTapeHandoff.eventually_execute_iff_joint hξ hξ'] with n h
  intro teams hr w p r k m P pub macros fits start limit he I hi header es bits hb ht width place
  rw [← execute_encode P pub macros fits]
  exact h teams hr _ _ limit he I hi header es bits hb ht place

end TeamLocalClock.Model

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamLocalClockFinish
section


/-!
# Emitting and checking the computed successor frame

A continuing handoff copies the architectural registers, the elapsed clock and
a binary word generated from the retained finite PC. An accepted halt copies
one canonical zero word into all instruction fields. Register contents in the
architectural bank are preserved in both cases. The computed stream is compared
with the actual successor-link bits; the last processor simply requires a halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Finish

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k : ℕ}

/-- Only these three extra bit stacks are needed outside the shared loop bank. -/
inductive Port (r k : ℕ) where
  | clock (u : TeamLocalClock.Port r k)
  | payload | candidate | tmp
  deriving DecidableEq, Fintype

/-- The terminal outcome or the retained program-counter label for a live handoff. -/
inductive Mode (p : ℕ) where
  | accepted | live (pc : Fin p)
  deriving Fintype

/-- The bit for the physical outgoing register frame. -/
def Mode.halted : Mode p → Bool
  | .accepted => true
  | .live _ => false

/-- Integer literal to be staged into the PC/zero word workspace. -/
def Mode.pcValue : Mode p → ℕ
  | .accepted => 0
  | .live pc => pc.val

/-- Exact typed frame read from the current architectural registers and cumulative time. -/
def frame (mode : Mode p) (regs : Fin r → Word w) (elapsed : Word w) : Frame w r :=
  match mode with
  | .accepted => .accepted elapsed
  | .live pc => .live (packed w pc.val) regs elapsed

/-- Fixed layout for arbitrary actual candidate bits and an in-progress encoded payload. -/
def bank (core : Stacks (TeamLocalClock.Port r k)) (payload candidate : List Bool) : Stacks (Port r k)
  | .clock u => core u
  | .payload => payload
  | .candidate => candidate
  | .tmp => []

private theorem install_clock (core core' : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) :
    installStacks Port.clock (bank core payload raw) core' = bank core' payload raw := by
  funext p
  cases p with
  | clock i => exact installStacks_at (fun _ _ he => Port.clock.inj he) _ _ _
  | payload | candidate | tmp => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

def sources (mode : Mode p) : List (TeamLocalClock.Port r k) :=
  .meter (.reg 5) :: (List.ofFn fun j : Fin r => if mode.halted then .meter (.reg 5) else .isa (.reg j)) ++
    [.meter (.reg 2)]

def copyFields : List (TeamLocalClock.Port r k) → FiniteRoutine (Port r k)
  | [] => .ret
  | x :: xs => (copyFields xs).followedBy (SuccessorFields.prependCopy (.clock x) .payload .tmp)

private theorem copy_fields_run (fields : List (TeamLocalClock.Port r k))
    (core : Stacks (TeamLocalClock.Port r k)) (payload raw : List Bool) (width : ℕ)
    (hw : ∀ i ∈ fields, (core i).length = width) :
    (copyFields fields).Runs (fields.length*(5*width+2)+1) (bank core payload raw)
      (bank core (fields.flatMap core ++ payload) raw) := by
  induction fields with
  | nil => simp only [copyFields, List.length_nil, zero_mul, zero_add, List.flatMap_nil, List.nil_append]; exact Routine.runs_ret _
  | cons x xs ih =>
    have tail := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
    let mid := bank core (xs.flatMap core ++ payload) raw
    have hp := SuccessorFields.prependCopy_runs (Port.clock x) Port.payload Port.tmp
      (by simp) (by simp) (by simp) mid rfl
    have he : Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload)) =
        bank core ((x::xs).flatMap core ++ payload) raw := by
      funext i; cases i <;> simp [bank, mid, List.append_assoc]
    change (SuccessorFields.prependCopy (Port.clock x) Port.payload Port.tmp).Runs (5*(core x).length+2)
      mid (Function.update mid Port.payload (core x ++ (xs.flatMap core ++ payload))) at hp
    rw [he, hw x (List.mem_cons_self ..)] at hp
    rw [show (x::xs).length*(5*width+2)+1 = (xs.length*(5*width+2)+1)+(5*width+2) by simp only [List.length_cons, Nat.succ_mul]; omega]
    exact tail.followedBy hp

def literal (n : ℕ) : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).onPorts Port.clock

private theorem literal_run (n : ℕ) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (regs : Fin 6 → Word w) (max : Word w) (stamp payload raw : List Bool) :
    (literal n).Runs (8*w+3) (bank (banks pub s regs max stamp) payload raw)
      (bank (banks pub s (Function.update regs 5 (packed w n)) max stamp) payload raw) := by
  have hm := meter_runs pub s regs _ max stamp (ISA.loadLiteral_run n (5 : Fin 6) Fin.elim0 (0 : Word w) regs [])
  simpa only [literal, packed, install_clock] using ((ISA.loadLiteral n (5 : Fin 6)).onPorts TeamLocalClock.Port.meter).runs_onPorts
    (fun _ _ he => Port.clock.inj he) (bank (banks pub s regs max stamp) payload raw) hm

/-- The physical serializer stages the actual PC literal and clears its workspace before
return. For a halt its all-zero PC word also supplies every canonical zero register. -/
def serialize (mode : Mode p) : FiniteRoutine (Port r k) :=
  (((literal mode.pcValue).followedBy (copyFields (sources mode))).followedBy
    (.ofRoutine (Routine.push .payload mode.halted))).followedBy (literal 0)

private theorem source_data (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp : List Bool) :
    let reg := Function.update (chargeRegisters l g elapsed 0) 5 (packed w mode.pcValue)
    let core := banks pub s reg max stamp
    (sources (r := r) (k := k) mode).flatMap core = (frame mode s.reg elapsed).words.flatMap wordBits ∧
      ∀ i ∈ sources mode, (core i).length = w := by
  intro reg core
  cases mode with
  | live pc =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters]
      rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, List.map_ofFn]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;>
        simp [core, banks, reg, ISA.bank, ISA.configBank, chargeRegisters]
  | accepted =>
    constructor
    · simp [sources, Mode.halted, Mode.pcValue, frame, Frame.words, core, banks, reg, ISA.bank,
        chargeRegisters, List.ofFn_const]
      rw [List.flatMap_def, List.flatMap_def, List.map_replicate, List.map_replicate]; rfl
    · intro i hi
      simp [sources, Mode.halted] at hi
      rcases hi with h | ⟨j, h⟩ | h <;> subst i <;> simp [core, banks, reg, ISA.bank, chargeRegisters]

/-- Finish serialization yields precisely the typed frame and restores the original clock
and architectural bank. Its cost is linear in the physical word width. -/
theorem serialize_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (serialize (r := r) (k := k) mode).Runs (2*(8*w+3)+(r+2)*(5*w+2)+2) (bank core [] raw)
      (bank core (frame mode s.reg elapsed).bits raw) := by
  intro core
  let regs := chargeRegisters l g elapsed 0
  let mid := Function.update regs 5 (packed w mode.pcValue)
  let arch := banks pub s mid max stamp
  let f := frame mode s.reg elapsed
  have load := literal_run mode.pcValue pub s regs max stamp [] raw
  obtain ⟨hbits, hwidth⟩ := source_data mode pub s l g elapsed max stamp
  have copy := copy_fields_run (sources mode) arch [] raw w hwidth
  have hcount : (sources (r := r) (k := k) mode).length = r+2 := by simp [sources]
  change (sources mode).flatMap arch = f.words.flatMap wordBits at hbits
  rw [hbits, List.append_nil, hcount] at copy
  have htag : (FiniteRoutine.ofRoutine (Routine.push (Port.payload : Port r k) mode.halted)).Runs 1
      (bank arch (f.words.flatMap wordBits) raw) (bank arch f.bits raw) := by
    have hp := Routine.runs_push (Port.payload : Port r k) mode.halted (bank arch (f.words.flatMap wordBits) raw)
    have eq : Function.update (bank arch (f.words.flatMap wordBits) raw) .payload
        (mode.halted :: (f.words.flatMap wordBits)) = bank arch f.bits raw := by
      funext z; cases z <;> cases mode <;> simp [f, frame, Frame.bits, Frame.halted, Mode.halted, bank]
    rw [← eq]; exact hp
  have clear := literal_run 0 pub s mid max stamp f.bits raw
  have he : Function.update mid 5 (packed w 0) = regs := by
    funext j; fin_cases j <;> rfl
  rw [he] at clear
  have total := ((load.followedBy copy).followedBy htag).followedBy clear
  rw [show 2*(8*w+3)+(r+2)*(5*w+2)+2 = (((8*w+3)+((r+2)*(5*w+2)+1))+1)+(8*w+3) by ring]
  exact total

/-- The fixed sender controller compares the computed physical frame against the
shared candidate, or directly tests the final halt on the last processor. -/
inductive Label (p r k : ℕ) where
  | enter (mode : Mode p) (last : Bool)
  | write (mode : Mode p) (q : (serialize (r := r) (k := k) mode).State)
  | compare (q : CompareState)
  | done (ok : Bool)
  deriving Fintype

def cmpPorts : Bool → Port r k
  | false => .payload
  | true => .candidate

def cmpLabel : CompareState → Label p r k
  | .done ok => .done ok
  | q => .compare q

/-- The sender and last-processor controls have no nondeterministic rows. -/
def rows : StackCode (Port r k) (Label p r k)
  | .enter mode last => .goto (if last then .done mode.halted else .write mode (serialize mode).body.entry)
  | .write mode q => ((serialize mode).body.code q).rename id (fun next => next.elim (.compare (.left true)) (.write mode))
  | .compare q => (compareCode q).rename cmpPorts cmpLabel
  | .done ok => .halt ok

/-- With no successor, a processor must have accepted. No guessed link or path choice
is introduced. -/
theorem last_run (mode : Mode p) (s : Stacks (Port r k)) :
    StackRuns rows 1 (.enter mode true) s (.done mode.halted) s :=
  .cons (.goto (by simp [rows])) (.nil ..)

/-- On a nonfinal processor exactly the computed frame passes the successor comparison.
The architecture, elapsed time, local probe stamp, and read cap are unaffected. -/
theorem successor_run (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    let f := frame mode s.reg elapsed
    ∃ out : Stacks (Port r k), StackRuns rows
      ((2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1)
      (.enter mode false) (bank core [] raw) (.done (decide (f.bits=raw))) out ∧
      ∀ j, out (.clock j) = core j := by
  intro core f
  let label (u : Option (serialize (r := r) (k := k) mode).State) : Label p r k :=
    u.elim (.compare (.left true)) (.write mode)
  have r₁ := (serialize_run mode pub s l g elapsed max stamp raw).lift id Function.injective_id label
    (bank core [] raw) (target := rows) (by
      rintro (_ | q) h
      · contradiction
      · rfl)
  have hi (u : Stacks (Port r k)) : installStacks id (bank core [] raw) u = u :=
    funext fun j => installStacks_at Function.injective_id _ _ j
  rw [hi, hi] at r₁
  obtain ⟨t, rt⟩ := outgoing_checked f raw
  have hinj : Function.Injective (cmpPorts (r := r) (k := k)) := by intro x y h; cases x <;> cases y <;> first | rfl | contradiction
  let b := bank core f.bits raw
  have r₂ := rt.lift cmpPorts hinj (cmpLabel (p := p)) b (target := rows (p := p)) (by
    intro q h; cases q <;> rfl)
  have hb : installStacks cmpPorts b (streams f.bits raw) = b :=
    installStacks_eq hinj _ _ (by intro j; cases j <;> rfl)
  rw [hb] at r₂
  refine ⟨_, .cons (.goto (by simp [rows, label])) (r₁.trans r₂), ?_⟩
  intro j
  rw [installStacks_outside (hl := fun a => by cases a <;> simp [cmpPorts])]
  rfl

/-- Acceptance of an arbitrary outgoing link by the actual finish routine
determines the exact canonical frame generated from the physical register bank. -/
theorem successor_accept_iff (mode : Mode p) (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (l g elapsed max : Word w) (stamp raw : List Bool) :
    let core := banks pub s (chargeRegisters l g elapsed 0) max stamp
    (∃ t out, StackRuns rows t (.enter mode false) (bank core [] raw) (.done true) out) ↔
      (frame mode s.reg elapsed).bits = raw := by
  intro core
  obtain ⟨st, run, _⟩ := successor_run mode pub s l g elapsed max stamp raw
  constructor
  · rintro ⟨t, out, h⟩
    let bound := (2*(8*w+3)+(r+2)*(5*w+2)+2) + (2*min (1+(r+2)*w) raw.length+2)+1
    have a := h.paths (bound+1)
    have b := run.paths (t+1)
    rw [show bound+1+t = t+1+bound by omega, b] at a
    simpa [stackPaths, rows] using a
  · intro he
    exact ⟨_, _, by simpa only [he, decide_true] using run⟩

end TeamLocalClock.Finish

end BorderVNP
end Computability
end OAI
end
