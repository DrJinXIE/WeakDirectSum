module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Init
public import Mathlib.Data.Fin.Basic
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Positivity
public import OAI.Compact.P009
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.B0005x0
section


-- SOURCE OAI.Computability.VPVNP.RAMMemory
section
/-!
# Memory checks in the distributed RAM transcript

In Lemma 10.1, the guessed values of external reads are checked using only the
previous record in address-sorted order. Initialization records are writes.
The chronological semantics below leaves memory unchanged on a read, and
checks the guessed value against the actual current memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

/-- Memory transcript operation, distinguished as a header initialization, an external read or
an external write. -/
inductive Kind where
  | init | read | write
  deriving DecidableEq

/-- Nonempty five-word records. Padding is represented by `none`. -/
structure Record (Word : Type*) where
  /-- Operation that produced this record, used to give header initialization priority over
  later probes. -/
  kind : Kind
  /-- External address to which this initialization or probe refers. -/
  address : ℕ
  /-- Word installed by an initialization or write, or the value claimed by a read. -/
  value : Word
  /-- Cumulative cost at the start of the issuing call. Initialization records use their own
  address in this timestamp field. -/
  startCost : ℕ
  /-- Probe index within its issuing call, used with the start cost to order probes
  chronologically. -/
  ordinal : ℕ
  deriving DecidableEq

variable {Word : Type*}

/-- Initialization precedes every probe. Probes are ordered by the starting
cost of their call and their ordinal within that call. -/
def Record.timestamp (r : Record Word) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (if r.kind = .init then 0 else 1, toLex (r.startCost, r.ordinal))

/-- The order of events in the RAM computation. -/
def Chronological (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.timestamp < y.timestamp

/-- Strict order of the nonempty keys in the sorted probe array. -/
def AddressSorted (records : List (Record Word)) : Prop :=
  records.Pairwise fun x y => x.address < y.address ∨
    x.address = y.address ∧ x.timestamp < y.timestamp

/-- Execute one probe. A read does not modify memory. -/
def afterRecord (mem : ℕ → Word) (r : Record Word) : ℕ → Word :=
  fun a => if r.kind = .read then mem a else Function.update mem r.address r.value a

/-- Correctness of the claimed read values under ordinary sequential RAM
execution from the given memory. Writes may overwrite any previous value. -/
def ReadsCorrect (mem : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = mem r.address) ∧
      ReadsCorrect (afterRecord mem r) rs

variable [Zero Word]

/-- Previous value if the previous record addresses this cell, and zero
otherwise. This needs only the predecessor site's last record at a block edge. -/
def previousValue (previous : Option (Record Word)) (address : ℕ) : Word :=
  match previous with
  | none => 0
  | some r => if r.address = address then r.value else 0

/-- The local predecessor test on all reads of one block. -/
def PredecessorCheck (previous : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PredecessorCheck (some r) rs

private def atAddress (a : ℕ) (records : List (Record Word)) :=
  records.filter fun r => r.address == a

private def cellCheck (v : Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => (r.kind = .read → r.value = v) ∧
      cellCheck (if r.kind = .read then v else r.value) rs

omit [Zero Word] in
private theorem readsCorrect_iff_cells (mem : ℕ → Word) (records : List (Record Word)) :
    ReadsCorrect mem records ↔ ∀ a, cellCheck (mem a) (atAddress a records) := by
  induction records generalizing mem with
  | nil => simp [ReadsCorrect, atAddress, cellCheck]
  | cons r rs ih =>
    rw [ReadsCorrect, ih]
    have hsame : afterRecord mem r r.address =
        if r.kind = .read then mem r.address else r.value := by
      split <;> simp_all [afterRecord]
    have hother (a : ℕ) (ha : r.address ≠ a) : afterRecord mem r a = mem a := by
      simp [afterRecord, Function.update_of_ne ha.symm]
    constructor
    · rintro ⟨hread, htail⟩ a
      by_cases ha : r.address = a
      · subst a
        simpa [atAddress, cellCheck, hsame] using And.intro hread (htail r.address)
      · simpa [atAddress, ha, hother a ha] using htail a
    · intro hall
      have h := hall r.address
      simp [atAddress, cellCheck] at h
      refine ⟨h.1, fun a => ?_⟩
      by_cases ha : r.address = a
      · subst a
        simpa [hsame, atAddress] using h.2
      · simpa [atAddress, ha, hother a ha] using hall a

omit [Zero Word] in
/-- Sorting groups each address while preserving its complete probe history,
including intermediate reads. Strict timestamps prevent tie ambiguities. -/
private theorem address_histories_eq {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) (a : ℕ) :
    atAddress a chron = atAddress a sorted := by
  let p := fun (r : Record Word) => r.address == a
  have hchron := hc.filter p
  have hsorted := hs.filter p
  have htime : (sorted.filter p).Pairwise fun x y => x.timestamp < y.timestamp := by
    apply hsorted.imp_of_mem
    intro x y hx hy hxy
    have hxa : x.address = a := by simpa [p] using (List.mem_filter.mp hx).2
    have hya : y.address = a := by simpa [p] using (List.mem_filter.mp hy).2
    simpa [hxa, hya] using hxy
  exact (hp.filter p).eq_of_pairwise (fun _ _ _ _ hxy hyx => (lt_asymm hxy hyx).elim)
    hchron htime

private theorem predecessorCheck_iff_sorted {previous : Option (Record Word)}
    {mem : ℕ → Word} {sorted : List (Record Word)} (hs : AddressSorted sorted)
    (hp : ∀ p ∈ previous, ∀ r ∈ sorted, p.address ≤ r.address)
    (hm : ∀ r ∈ sorted, mem r.address = previousValue previous r.address) :
    PredecessorCheck previous sorted ↔ ReadsCorrect mem sorted := by
  induction sorted generalizing previous mem with
  | nil => simp [PredecessorCheck, ReadsCorrect]
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := List.pairwise_cons.mp hs
    have hle (s : Record Word) (hsr : s ∈ rs) : r.address ≤ s.address :=
      (hr s hsr).elim le_of_lt (fun h => h.1.le)
    rw [PredecessorCheck, ReadsCorrect, hm r (List.mem_cons_self ..)]
    apply and_congr_right
    intro hread
    apply ih htail
    · simpa using hle
    · intro s hsr
      by_cases heq : r.address = s.address
      · rw [← heq]
        simp only [previousValue, afterRecord]
        by_cases hk : r.kind = .read
        · simpa [hk, hm r (List.mem_cons_self ..)] using (hread hk).symm
        · simp [hk]
      · have hzero : previousValue previous s.address = 0 := by
          cases previous with
          | none => rfl
          | some p =>
            have hpr := hp p (by simp) r (List.mem_cons_self ..)
            have hps : p.address ≠ s.address :=
              (lt_of_le_of_lt hpr (lt_of_le_of_ne (hle s hsr) heq)).ne
            simp [previousValue, hps]
        simp [afterRecord, Function.update_of_ne (Ne.symm heq), previousValue, heq,
          (hm s (List.mem_cons_of_mem _ hsr)).trans hzero]

/-- The neighboring-record tests on the actual sorted permutation accept
exactly the chronological histories whose read answers are correct. -/
theorem predecessorCheck_iff_readsCorrect {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (hc : Chronological chron) (hs : AddressSorted sorted) :
    PredecessorCheck none sorted ↔ ReadsCorrect (fun _ => 0) chron := by
  rw [predecessorCheck_iff_sorted (mem := fun _ => 0) hs (by simp) (by simp [previousValue])]
  rw [readsCorrect_iff_cells, readsCorrect_iff_cells]
  exact forall_congr' fun a => by rw [address_histories_eq hp hc hs a]

/-- Successor messages suffice for blockwise checking, including the case
of an empty block. -/
theorem predecessorCheck_append (previous : Option (Record Word)) (xs ys : List (Record Word)) :
    PredecessorCheck previous (xs ++ ys) ↔
      PredecessorCheck previous xs ∧ PredecessorCheck (xs.getLast?.or previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PredecessorCheck]
  | cons r rs ih =>
    rw [List.cons_append, PredecessorCheck, PredecessorCheck, ih]
    cases rs <;> simp [and_assoc, List.getLast?_cons]

/-- The initialization writes specified by the headers at addresses below S. -/
def initRecord (header : ℕ → Word) (a : ℕ) : Record Word := ⟨.init, a, header a, a, 0⟩

/-- Header initialization writes for the consecutive addresses from zero through `S - 1`,
listed in address order. -/
def initialRecords (S : ℕ) (header : ℕ → Word) : List (Record Word) :=
  (List.range S).map (initRecord header)

/-- External memory with the supplied header words below `S` and zero at every higher address. -/
def initialMemory (S : ℕ) (header : ℕ → Word) (a : ℕ) : Word :=
  if a < S then header a else 0

/-- Processing the synthetic initialization writes installs exactly the header
memory, retaining zero on all other addresses. -/
theorem readsCorrect_initialRecords_append (S : ℕ) (header : ℕ → Word)
    (probes : List (Record Word)) :
    ReadsCorrect (fun _ => 0) (initialRecords S header ++ probes) ↔
      ReadsCorrect (initialMemory S header) probes := by
  induction S generalizing probes with
  | zero =>
    have hz : initialMemory 0 header = fun _ => 0 := by funext a; simp [initialMemory]
    simp [initialRecords, hz]
  | succ S ih =>
    have hlist : initialRecords (S + 1) header = initialRecords S header ++ [initRecord header S] := by
      simp [initialRecords, List.range_succ]
    rw [hlist, List.append_assoc, List.singleton_append, ih, ReadsCorrect]
    have hmem : afterRecord (initialMemory S header) (initRecord header S) =
        initialMemory (S + 1) header := by
      funext a
      by_cases h : a = S
      · subst a
        simp [afterRecord, initRecord, initialMemory]
      · have hequiv : a < S + 1 ↔ a < S := by omega
        simp [afterRecord, initRecord, Function.update_of_ne h, initialMemory, hequiv]
    rw [hmem]
    simp [initRecord]

omit [Zero Word] in
theorem chronological_initialRecords_append {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} (ht : Chronological probes)
    (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    Chronological (initialRecords S header ++ probes) := by
  apply List.pairwise_append.mpr
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by
      simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, h]
  · intro r hr s hs
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp [initRecord, Record.timestamp, Prod.Lex.toLex_lt_toLex, hprobe s hs]

/-- The nonempty key has four components: address, initialization priority,
starting cost, and ordinal. A padding record is larger than every such key. -/
def paddedKey : Option (Record Word) → WithTop (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))))
  | none => ⊤
  | some r => ↑(toLex (r.address, r.timestamp))

omit [Zero Word] in
theorem addressSorted_of_padded_sort {chron : List (Record Word)}
    {sorted : List (Option (Record Word))} (hp : chron.Perm (sorted.filterMap id))
    (hc : Chronological chron) (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    AddressSorted (sorted.filterMap id) := by
  have hle : (sorted.filterMap id).Pairwise fun x y =>
      x.address < y.address ∨ x.address = y.address ∧ x.timestamp ≤ y.timestamp := by
    apply hs.filterMap id
    intro x y h s hx t hy
    change x = some s at hx
    change y = some t at hy
    subst x
    subst y
    simpa [paddedKey, Prod.Lex.toLex_le_toLex] using h
  have hn : (chron.map Record.timestamp).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr (hc.imp fun h => h.ne))
  have hn' := (hp.map Record.timestamp).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hle.and hne).imp fun ⟨hord, hd⟩ => hord.imp_right fun ⟨ha, ht⟩ =>
    ⟨ha, lt_of_le_of_ne ht hd⟩

/-- Validation after sorting and removing padding agrees with executing the
probes against the specified headers. The premises on the sort are its usual
permutation and non-strict ordering postconditions. -/
theorem padded_predecessorCheck_iff {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PredecessorCheck none (sorted.filterMap id) ↔ ReadsCorrect (initialMemory S header) probes := by
  have hp := hrecords.trans (hperm.filterMap id)
  have hc := chronological_initialRecords_append (S := S) (header := header) ht hprobe
  exact (predecessorCheck_iff_readsCorrect hp hc (addressSorted_of_padded_sort hp hc hsorted)).trans
    (readsCorrect_initialRecords_append S header probes)

/-- The site validator scans its physical slots, including empties. Its
incoming predecessor field is the final physical slot of the preceding site. -/
def PaddedCheck (previous : Option (Record Word)) : List (Option (Record Word)) → Prop
  | [] => True
  | none :: rs => PaddedCheck none rs
  | some r :: rs => (r.kind = .read → r.value = previousValue previous r.address) ∧
      PaddedCheck (some r) rs

theorem paddedCheck_append (previous : Option (Record Word))
    (xs ys : List (Option (Record Word))) :
    PaddedCheck previous (xs ++ ys) ↔
      PaddedCheck previous xs ∧ PaddedCheck (xs.getLast?.getD previous) ys := by
  induction xs generalizing previous with
  | nil => simp [PaddedCheck]
  | cons r rs ih =>
    cases r with
    | none =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons]
    | some r =>
      rw [List.cons_append, PaddedCheck, PaddedCheck, ih]
      simp [List.getLast?_cons, and_assoc]

/-- In a sorted array a padding record cannot interrupt an address history. -/
theorem paddedCheck_iff_filter {sorted : List (Option (Record Word))}
    (hs : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) (previous : Option (Record Word)) :
    PaddedCheck previous sorted ↔ PredecessorCheck previous (sorted.filterMap id) := by
  induction sorted generalizing previous with
  | nil => simp [PaddedCheck, PredecessorCheck]
  | cons r rs ih =>
    obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases r with
    | none =>
      have hempty : rs.filterMap id = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hx
        change r = some x at he
        subst r
        simpa [paddedKey] using hh _ hr
      rw [PaddedCheck, ih ht none, List.filterMap_cons_none (by rfl), hempty]
      rfl
    | some r => simp [PaddedCheck, PredecessorCheck, ih ht]

/-- Physical site checks, with actual empty slots, recover precisely the
valid RAM reads starting from the headers. -/
theorem paddedCheck_iff_readsCorrect {S : ℕ} {header : ℕ → Word}
    {probes : List (Record Word)} {raw sorted : List (Option (Record Word))}
    (hrecords : (initialRecords S header ++ probes).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y)
    (ht : Chronological probes) (hprobe : ∀ r ∈ probes, r.kind ≠ .init) :
    PaddedCheck none sorted ↔ ReadsCorrect (initialMemory S header) probes :=
  (paddedCheck_iff_filter hsorted none).trans
    (padded_predecessorCheck_iff hrecords hperm hsorted ht hprobe)

end RAMMemory

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMRecordOrder
section
/-!
# Deterministic comparison of complete RAM record slots

The sorting network moves a whole five-word record at each comparison.
The address and timestamp decide the primary order. When keys tie, the
kind and value distinguish the remaining payload using fields already in
the record. The unique empty slot sorts after every nonempty one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMMemory

variable {Word : Type*}

/-- Tie-breaking rank of an initialization, read, or write in the sort order, numbered zero,
one, and two respectively. -/
def Kind.code : Kind → ℕ
  | .init => 0
  | .read => 1
  | .write => 2

private theorem kind_code_injective : Function.Injective Kind.code := by
  intro a b h
  cases a <;> cases b <;> simp_all [Kind.code]

/-- Physical record with the network's deterministic total order. -/
structure OrderedSlot (Word : Type*) where
  /-- Optional memory record at a sorting wire, with the empty option representing a padding
  slot. -/
  record : Option (Record Word)

/-- Lexicographic sorting key for an occupied slot, using address and timestamp followed by
kind rank and value. Padding sorts above every record. -/
def OrderedSlot.code (s : OrderedSlot Word) :
    WithTop (Lex (Lex (ℕ × Lex (ℕ × Lex (ℕ × ℕ))) × Lex (ℕ × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.timestamp), toLex (Kind.code r.kind, r.value)))

theorem slot_code_injective : Function.Injective (@OrderedSlot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code]
  | some r =>
    cases b with
    | none => simp [OrderedSlot.code] at h
    | some s =>
      simp [OrderedSlot.code, Record.timestamp] at h
      obtain ⟨⟨ha, _, hc, hj⟩, hk, hv⟩ := h
      have he := kind_code_injective hk
      cases r
      cases s
      simp_all

instance [LinearOrder Word] : LinearOrder (OrderedSlot Word) :=
  LinearOrder.lift' OrderedSlot.code slot_code_injective

/-- Every ascending comparator output is ascending in the paper's primary
key even when a tie required consulting the remaining fields. -/
theorem paddedKey_mono [LinearOrder Word] : Monotone (fun s : OrderedSlot Word => paddedKey s.record) := by
  rintro ⟨a⟩ ⟨b⟩ h
  change OrderedSlot.code ⟨a⟩ ≤ OrderedSlot.code ⟨b⟩ at h
  cases a with
  | none =>
    cases b <;> simp_all [OrderedSlot.code, paddedKey]
  | some r =>
    cases b with
    | none => simp [paddedKey]
    | some s =>
      simp only [OrderedSlot.code, WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h
      simpa [paddedKey] using h.elim le_of_lt (fun e => e.1.le)

end RAMMemory

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMBoundary
section
/-!
# Last-record fields in the distributed RAM transcript

In Lemma 10.1 each interior successor link carries the final physical slot of its
source's sorted block. The receiving validator uses this slot as the predecessor
of its first record. Flattening the blocks gives precisely the same read checks.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBoundary

open RAMMemory

variable {S B : ℕ} {Word : Type*}

/-- Each interior successor edge has one shared last-record field. -/
abbrev Sends (S : ℕ) (Word : Type*) := Fin (S - 1) → Option (Record Word)

/-- Physical slots in site-major order. -/
def flat (blocks : Fin S → Fin B → Option (Record Word)) : List (Option (Record Word)) :=
  (List.ofFn fun v ↦ List.ofFn (blocks v)).flatten

/-- Last slot of a nonempty block, including its padding if present. -/
def lastSlot (hB : 0 < B) (block : Fin B → Option (Record Word)) : Option (Record Word) :=
  block ⟨B - 1, by omega⟩

/-- The fields prescribed by the final sorted blocks. -/
def actual (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) : Sends S Word :=
  fun i ↦ lastSlot hB (blocks ⟨i.val, by have := i.isLt; omega⟩)

/-- The physical send at the final site is clamped. -/
def outgoing (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  if h : v.val + 1 < S then sent ⟨v.val, by omega⟩ else none

def receiveFrom (initial : Option (Record Word)) (sent : Sends S Word) :
    Fin S → Option (Record Word)
  | ⟨0, _⟩ => initial
  | ⟨i + 1, _⟩ => sent ⟨i, by omega⟩

/-- An incoming field is the preceding site's shared send. The first receive
has the clamped value, so a read with no preceding write must return zero. -/
def receive (sent : Sends S Word) (v : Fin S) : Option (Record Word) :=
  receiveFrom none sent v

@[simp] theorem receive_first (sent : Sends (S + 1) Word) : receive sent 0 = none := rfl

@[simp] theorem outgoing_last (sent : Sends (S + 1) Word) :
    outgoing sent (Fin.last S) = none := by simp [outgoing]

theorem receive_succ (sent : Sends (S + 1) Word) (v : Fin S) :
    receive sent v.succ = outgoing sent v.castSucc := by
  simp only [outgoing, Fin.val_castSucc, Nat.add_lt_add_iff_right, v.isLt, dite_true]
  rfl

/-- At a singleton site both endpoint fields are clamped and there are no interior sends. -/
theorem singleton_clamps (sent : Sends 1 Word) :
    outgoing sent 0 = none ∧ receive sent 0 = none := ⟨rfl, rfl⟩

variable [Zero Word]

/-- The validator checks each read using its incoming field and, when a successor
exists, checks its outgoing field against its own final physical slot. -/
def checkAt (hB : 0 < B) (sent : Sends S Word) (v : Fin S)
    (block : Fin B → Option (Record Word)) : Prop :=
  PaddedCheck (receive sent v) (List.ofFn block) ∧
    (v.val + 1 < S → outgoing sent v = lastSlot hB block)

/-- Apply the one-site validator to the corresponding block of the sorted array. -/
def checks (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) (v : Fin S) : Prop := checkAt hB sent v (blocks v)

omit [Zero Word] in
private theorem block_last (hB : 0 < B) (block : Fin B → Option (Record Word)) :
    (List.ofFn block).getLast? = some (lastSlot hB block) := by
  have hne : List.ofFn block ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.ne_of_gt hB)
  rw [List.getLast?_eq_some_getLast hne, List.getLast_ofFn]
  rfl

private theorem paddedCheck_flat_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (previous : Option (Record Word)) :
    PaddedCheck previous (flat blocks) ↔
      ∀ v, PaddedCheck (receiveFrom previous (actual hB blocks) v) (List.ofFn (blocks v)) := by
  induction S generalizing previous with
  | zero => simp [flat, PaddedCheck]
  | succ S ih =>
    let rest := fun v : Fin S ↦ blocks v.succ
    have hflat : flat blocks = List.ofFn (blocks 0) ++ flat rest := by
      unfold flat
      rw [List.ofFn_succ, List.flatten_cons]
    rw [hflat, paddedCheck_append, block_last hB, Option.getD_some, ih rest, Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun v ↦ ?_)
    have hreceive : receiveFrom (lastSlot hB (blocks 0)) (actual hB rest) v =
        receiveFrom previous (actual hB blocks) v.succ := by
      rcases v with ⟨i, hi⟩
      cases i <;> rfl
    rw [hreceive]

/-- The outgoing checks force the complete assignment of interior fields.
The remaining site checks are equivalent to one scan of the physical array. -/
theorem checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word))
    (sent : Sends S Word) :
    (∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) ∧ sent = actual hB blocks := by
  constructor
  · intro hv
    have he : sent = actual hB blocks := by
      funext i
      have hi : i.val + 1 < S := by have := i.isLt; omega
      let v : Fin S := ⟨i.val, by omega⟩
      simpa only [v, outgoing, hi, dite_eq_left, actual] using (hv v).2 hi
    subst sent
    exact ⟨(paddedCheck_flat_iff hB blocks none).mpr (fun v ↦ (hv v).1), rfl⟩
  · rintro ⟨hp, rfl⟩ v
    refine ⟨(paddedCheck_flat_iff hB blocks none).mp hp v, fun hv ↦ ?_⟩
    simp [outgoing, hv, actual]

/-- Exactly one shared last-record assignment passes all the local checks
when the flattened physical array passes its global predecessor check. -/
theorem existsUnique_checks_iff (hB : 0 < B) (blocks : Fin S → Fin B → Option (Record Word)) :
    (∃! sent : Sends S Word, ∀ v, checks hB blocks sent v) ↔ PaddedCheck none (flat blocks) := by
  constructor
  · rintro ⟨sent, h, _⟩
    exact ((checks_iff hB blocks sent).mp h).1
  · intro h
    exact ⟨actual hB blocks, (checks_iff ..).mpr ⟨h, rfl⟩,
      fun sent hs ↦ ((checks_iff ..).mp hs).2⟩

end RAMBoundary

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMBuckets
section
/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

/-- Cost of a contiguous sequence of calls. -/
def cost (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => (1 + probes a) + cost probes xs

@[simp] theorem cost_append (probes : Call → ℕ) (xs ys : List Call) :
    cost probes (xs ++ ys) = cost probes xs + cost probes ys := by
  induction xs with
  | nil => simp [cost]
  | cons a xs ih => simp [cost, ih, Nat.add_assoc]

@[simp] theorem cost_eq_zero_iff (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = 0 ↔ xs = [] := by
  cases xs <;> simp [cost]

/-- All calls start before the boundary, including a last call that may finish
on or beyond the boundary. -/
def StartsBefore (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → Prop
  | _, [] => True
  | start, a :: xs =>
    start < boundary ∧ StartsBefore probes boundary (start + (1 + probes a)) xs

/-- Split immediately before the first call that starts on or beyond the boundary. -/
def split (probes : Call → ℕ) (boundary : ℕ) : ℕ → List Call → List Call × List Call
  | _, [] => ([], [])
  | start, a :: xs =>
    if start < boundary then
      let rest := split probes boundary (start + (1 + probes a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- The site takes an initial segment. It can stop with work left only after
reaching its boundary. -/
structure IsSplit (probes : Call → ℕ) (boundary start : ℕ) (xs front rest : List Call) : Prop where
  append_eq : front ++ rest = xs
  before : StartsBefore probes boundary start front
  stopped : rest ≠ [] → boundary ≤ start + cost probes front

theorem split_spec (probes : Call → ℕ) (boundary start : ℕ) (xs : List Call) :
    IsSplit probes boundary start xs (split probes boundary start xs).1
      (split probes boundary start xs).2 := by
  induction xs generalizing start with
  | nil => exact ⟨rfl, trivial, by simp [split]⟩
  | cons a xs ih =>
    by_cases h : start < boundary
    · simp only [split, h, ↓reduceIte]
      have hr := ih (start + (1 + probes a))
      exact ⟨by simp [hr.append_eq], ⟨h, hr.before⟩,
        fun hn => by simpa [cost, Nat.add_assoc] using hr.stopped hn⟩
    · simp only [split, h, ↓reduceIte]
      exact ⟨rfl, trivial, fun _ => by simpa [cost] using Nat.le_of_not_gt h⟩

theorem IsSplit.eq_split {probes : Call → ℕ} {boundary start : ℕ} {xs front rest : List Call}
    (h : IsSplit probes boundary start xs front rest) :
    split probes boundary start xs = (front, rest) := by
  rcases h with ⟨rfl, hbefore, hstop⟩
  induction front generalizing start with
  | nil =>
    cases rest with
    | nil => rfl
    | cons a rest =>
      have hc := hstop (by simp)
      simp only [cost, Nat.add_zero] at hc
      simp [split, Nat.not_lt.mpr hc]
  | cons a front ih =>
    obtain ⟨hlt, htail⟩ := hbefore
    simp [split, hlt, ih htail (by simpa [cost, Nat.add_assoc] using hstop)]

/-- Starting with site `v`, run the successive start-cost cutoffs. Sites after a
halt receive empty lists. -/
def partition (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → List Call → List (List Call)
  | _, 0, _, _ => []
  | v, sites + 1, start, xs =>
    let parts := split probes ((v + 1) * H) start xs
    parts.1 :: partition probes H (v + 1) sites (start + cost probes parts.1) parts.2

/-- The local cost checks on the successor chain. -/
def Valid (probes : Call → ℕ) (H : ℕ) : ℕ → ℕ → List (List Call) → Prop
  | _, _, [] => True
  | v, start, front :: blocks =>
    (front ≠ [] → v * H ≤ start) ∧
    StartsBefore probes ((v + 1) * H) start front ∧
    (blocks.flatten ≠ [] → (v + 1) * H ≤ start + cost probes front) ∧
    Valid probes H (v + 1) (start + cost probes front) blocks

@[simp] theorem length_partition (probes : Call → ℕ) (H v sites start : ℕ) (xs : List Call) :
    (partition probes H v sites start xs).length = sites := by
  induction sites generalizing v start xs with
  | zero => rfl
  | succ k ih => simp [partition, ih]

theorem partition_spec {probes : Call → ℕ} {H v sites start : ℕ} {xs : List Call}
    (hlower : xs ≠ [] → v * H ≤ start)
    (hcap : start + cost probes xs ≤ (v + sites) * H) :
    (partition probes H v sites start xs).flatten = xs ∧
      Valid probes H v start (partition probes H v sites start xs) := by
  induction sites generalizing v start xs with
  | zero =>
    have hempty : xs = [] := by
      by_contra hn
      have h := hlower hn
      have hp := (cost_eq_zero_iff probes xs).not.mpr hn
      simp only [Nat.add_zero] at hcap
      omega
    exact ⟨hempty.symm, trivial⟩
  | succ k ih =>
    let p := split probes ((v + 1) * H) start xs
    have hs : IsSplit probes ((v + 1) * H) start xs p.1 p.2 := split_spec ..
    have htotal : cost probes p.1 + cost probes p.2 = cost probes xs := by
      rw [← cost_append, hs.append_eq]
    obtain ⟨hflat, hvalid⟩ := ih (v := v + 1) (xs := p.2) hs.stopped (by
      rw [Nat.add_assoc, htotal]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcap)
    refine ⟨?_, ?_⟩
    · change p.1 ++ (partition probes H (v + 1) k _ p.2).flatten = xs
      rw [hflat, hs.append_eq]
    · refine ⟨fun h => hlower ?_, hs.before, ?_, hvalid⟩
      · rw [← hs.append_eq]
        exact fun he => h (List.append_eq_nil_iff.mp he).1
      · change (partition probes H (v + 1) k _ p.2).flatten ≠ [] → _
        rw [hflat]
        exact hs.stopped

theorem Valid.eq_partition {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (h : Valid probes H v start blocks) :
    partition probes H v blocks.length start blocks.flatten = blocks := by
  induction blocks generalizing v start with
  | nil => rfl
  | cons front blocks ih =>
    obtain ⟨_, hbefore, hstop, htail⟩ := h
    have hs : IsSplit probes ((v + 1) * H) start (front ++ blocks.flatten) front blocks.flatten :=
      ⟨rfl, hbefore, hstop⟩
    simp [partition, hs.eq_split, ih htail]

/-- There is exactly one contiguous grouping into the given number of sites
that recovers the original path and passes the local start/stop cost checks. -/
theorem existsUnique_partition (probes : Call → ℕ) (S H : ℕ) (xs : List Call)
    (hcap : cost probes xs ≤ S * H) :
    ∃! blocks : List (List Call), blocks.length = S ∧ blocks.flatten = xs ∧
      Valid probes H 0 0 blocks := by
  have hs := partition_spec (v := 0) (start := 0) (sites := S) (xs := xs)
    (fun _ => by simp) (by simpa using hcap)
  refine ⟨partition probes H 0 S 0 xs, ⟨length_partition .., hs⟩, ?_⟩
  rintro blocks ⟨hlen, hxs, hv⟩
  simpa [hlen, hxs] using hv.eq_partition.symm

/-- Inspect the start cost of a specified call after a prefix of its block. -/
theorem StartsBefore.start_lt {probes : Call → ℕ} {boundary start : ℕ}
    {front rest : List Call} {a : Call}
    (h : StartsBefore probes boundary start (front ++ a :: rest)) :
    start + cost probes front < boundary := by
  induction front generalizing start with
  | nil => simpa [cost] using h.1
  | cons b front ih =>
    simpa [cost, Nat.add_assoc] using ih h.2

/-- Every call in a valid site block has exactly the site number prescribed by
the floor of its starting cost divided by the bucket size. -/
theorem call_site {probes : Call → ℕ} {H v start : ℕ} {front rest : List Call} {a : Call}
    (hH : 0 < H) (hlower : v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start (front ++ a :: rest)) :
    (start + cost probes front) / H = v := by
  have hlo : v ≤ (start + cost probes front) / H :=
    (Nat.le_div_iff_mul_le hH).mpr (Nat.le_trans hlower (Nat.le_add_right ..))
  have hhi : (start + cost probes front) / H < v + 1 :=
    (Nat.div_lt_iff_lt_mul hH).mpr hb.start_lt
  omega

/-- A permitted call can only stay in its bucket or advance one bucket. -/
theorem next_bucket {H start charge : ℕ} (hH : 0 < H) (hc : charge ≤ H) :
    (start + charge) / H = start / H ∨ (start + charge) / H = start / H + 1 := by
  have hl : start / H ≤ (start + charge) / H := Nat.div_le_div_right (Nat.le_add_right ..)
  have hb : start < (start / H + 1) * H :=
    (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  have hu : (start + charge) / H < (start / H + 1 + 1) := by
    apply (Nat.div_lt_iff_lt_mul hH).mpr
    rw [Nat.succ_mul]
    omega
  omega

theorem StartsBefore.finish_lt {probes : Call → ℕ} {boundary H start : ℕ} {xs : List Call}
    (hb : StartsBefore probes boundary start xs) (hne : xs ≠ [])
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    start + cost probes xs < boundary + H := by
  induction xs generalizing start with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨hs, ht⟩ := hb
    have ha := hc a (by simp)
    by_cases he : xs = []
    · subst xs
      simp only [cost, Nat.add_zero]
      omega
    · simpa [cost, Nat.add_assoc] using ih ht he (fun b hm => hc b (by simp [hm]))

/-- The last call starts before the upper boundary and costs at most `H`. -/
theorem site_cost_lt {probes : Call → ℕ} {H v start : ℕ} {xs : List Call}
    (hH : 0 < H) (hlower : xs ≠ [] → v * H ≤ start)
    (hb : StartsBefore probes ((v + 1) * H) start xs)
    (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    cost probes xs < 2 * H := by
  by_cases he : xs = []
  · simp [he, cost, hH]
  have hf := hb.finish_lt he hc
  have hl := hlower he
  rw [Nat.succ_mul] at hf
  omega

/-- One record is emitted per probe, independently of its kind and value. -/
def probeCount (probes : Call → ℕ) : List Call → ℕ
  | [] => 0
  | a :: xs => probes a + probeCount probes xs

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

/-- The one initialization record and all probe records fit in the site's block. -/
theorem records_fit {probes : Call → ℕ} {H : ℕ} {xs : List Call}
    (hcost : cost probes xs < 2 * H) :
    1 + probeCount probes xs ≤ 4 * H := by
  rw [cost_eq_length_add_probes] at hcost
  omega

theorem Valid.block_bounds {probes : Call → ℕ} {H v start : ℕ} {blocks : List (List Call)}
    (hH : 0 < H) (hv : Valid probes H v start blocks)
    (hc : ∀ a ∈ blocks.flatten, 1 + probes a ≤ H) :
    ∀ xs ∈ blocks, cost probes xs < 2 * H ∧ 1 + probeCount probes xs ≤ 4 * H := by
  induction blocks generalizing v start with
  | nil => simp
  | cons xs blocks ih =>
    obtain ⟨hl, hb, _, ht⟩ := hv
    intro ys hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have h := site_cost_lt hH hl hb (fun a ha => hc a (by simp [ha]))
      exact ⟨h, records_fit h⟩
    · exact ih ht (fun a ha => hc a (by simp [ha])) ys hm

/-- With both of the paper's caps, the canonical site grouping satisfies the
local cost and record capacity bounds simultaneously. -/
theorem partition_block_bounds {probes : Call → ℕ} {S H : ℕ} {xs : List Call}
    (hH : 0 < H) (hcap : cost probes xs ≤ S * H) (hc : ∀ a ∈ xs, 1 + probes a ≤ H) :
    ∀ ys ∈ partition probes H 0 S 0 xs,
      cost probes ys < 2 * H ∧ 1 + probeCount probes ys ≤ 4 * H := by
  obtain ⟨hflat, hv⟩ := partition_spec (v := 0) (start := 0) (sites := S)
    (xs := xs) (fun _ => by simp) (by simpa using hcap)
  exact hv.block_bounds hH (by rw [hflat]; exact hc)

/-- If the final call consumes the entire cap, its start still belongs to
the last site. This applies equally to an accepting final call. -/
theorem last_site_at_cap {S H start probes : ℕ}
    (hcall : 1 + probes ≤ H) (hcap : start + (1 + probes) = (S + 1) * H) :
    start / H = S := by
  have hH : 0 < H := by omega
  have hl : S ≤ start / H := (Nat.le_div_iff_mul_le hH).mpr (by
    rw [Nat.succ_mul] at hcap
    omega)
  have hu : start / H < S + 1 := (Nat.div_lt_iff_lt_mul hH).mpr (by omega)
  omega

/-- At the last available unit, starting a call is possible exactly when
there are no subsequent probes in it. -/
theorem final_unit_iff {cap start probes : ℕ} (h : start + 1 = cap) :
    start + (1 + probes) ≤ cap ↔ probes = 0 := by omega

/-- A running continuation at the cap cannot start even a probe-free call. -/
theorem next_call_exceeds_cap (cap probes : ℕ) : cap < cap + (1 + probes) := by omega

end RAMBuckets

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0006
section


-- SOURCE OAI.Computability.VPVNP.RAMSortRouting
section
/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The comparator partner of an array index in a layer with stride `2^j`. -/
def partner (j x : ℕ) : ℕ := x ^^^ 2 ^ j

@[simp] theorem partner_partner (j x : ℕ) : partner j (partner j x) = x :=
  by simp [partner, Nat.xor_assoc]

theorem partner_ne (j x : ℕ) : partner j x ≠ x := by
  intro heq
  have h := congrArg (fun y ↦ x ^^^ y) heq
  simp [partner, ← Nat.xor_assoc] at h

/-- A comparator partner is a valid position in the same power-of-two array. -/
theorem partner_lt {b j x : ℕ} (hx : x < 2 ^ b) (hj : j < b) : partner j x < 2 ^ b :=
  Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hj)

private theorem partner_split (j site h : ℕ) {off : ℕ} (ho : off < 2 ^ h) :
    partner j (site * 2 ^ h + off) =
      (site ^^^ 2 ^ j / 2 ^ h) * 2 ^ h + (off ^^^ 2 ^ j % 2 ^ h) := by
  have hdiv : (site * 2 ^ h + off) / 2 ^ h = site := by
    rw [Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos h), Nat.div_eq_of_lt ho,
      Nat.add_zero]
  rw [← Nat.div_add_mod' (partner j (site * 2 ^ h + off)) (2 ^ h)]
  simp only [partner, Nat.xor_div_two_pow, Nat.xor_mod_two_pow, hdiv, Nat.mul_add_mod_of_lt ho]

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

/-- Stride exponents in phase `a` are `a-1, …, 0`. The ones requiring a whole-block
exchange are exactly those at least `h`. -/
def crossStrides (h a : ℕ) : Finset ℕ := (Finset.range a).filter (h ≤ ·)

@[simp] theorem mem_crossStrides {h a j : ℕ} : j ∈ crossStrides h a ↔ h ≤ j ∧ j < a := by
  simp [crossStrides, and_comm]

@[simp] theorem card_crossStrides (h a : ℕ) : (crossStrides h a).card = a - h := by
  have hIco : crossStrides h a = Finset.Ico h a := Finset.ext fun _ ↦ by simp
  rw [hIco, Nat.card_Ico]

/-- Summing over the phases of a `2^(h+d)` array gives the factor in equation (10.1).
Phase zero is included in the index set and has no comparator layers. -/
theorem total_crossStrides (h d : ℕ) :
    ∑ a ∈ Finset.range (h + d + 1), (crossStrides h a).card = (d + 1).choose 2 := by
  rw [Nat.add_assoc, Finset.sum_range_add]
  have hlocal : ∑ a ∈ Finset.range h, (crossStrides h a).card = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    simp [Nat.sub_eq_zero_of_le (Finset.mem_range.mp ha).le]
  rw [hlocal]
  simp [Finset.sum_range_id, Nat.choose_two_right]

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMLayout
section
/-!
# The communication fields of the RAM transcript

Lemma 10.1 of *VP and VNP differ over every field* uses two successor fields and
two fields for each cross-site sorting layer. We number the layers in phase order,
with decreasing stride within each phase. A field bit has a contiguous local
offset and either a unique matching bit at another site or a prescribed zero.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

/-- Number of cross-site layers for `2^d` sites. -/
def layerCount (d : ℕ) : ℕ := (d + 1).choose 2

theorem layerCount_succ (d : ℕ) : layerCount (d + 1) = layerCount d + (d + 1) := by
  rw [layerCount, Nat.choose_succ_succ (d + 1) 1, Nat.choose_one_right, Nat.add_comm]
  rfl

/-- In phase `h + phase + 1` of an array with `2^h` positions per site,
the cross-site strides decrease from `2^(h+phase)` to `2^h`. -/
@[ext] structure Layer (d : ℕ) where
  /-- Zero-based phase of the cross-site sorting network, below the number of site-index bits. -/
  phase : ℕ
  /-- Zero-based step in a sorting phase, ranging from zero through the phase number in
  decreasing stride order. -/
  step : ℕ
  phase_lt : phase < d
  step_le : step ≤ phase
  deriving DecidableEq

variable {d : ℕ}

/-- Site-index bit flipped to find the partner at this layer, equal to the phase number minus
its step. -/
def Layer.siteBit (s : Layer d) : ℕ := s.phase - s.step

theorem Layer.siteBit_lt (s : Layer d) : s.siteBit < d :=
  lt_of_le_of_lt (Nat.sub_le _ _) s.phase_lt

/-- Translate a cross-site layer to its ordinal among all exchanges. -/
def Layer.ordinal (s : Layer d) : Fin (layerCount d) :=
  ⟨layerCount s.phase + s.step, by
    have h := Nat.choose_le_choose 2 (Nat.succ_le_succ s.phase_lt)
    change layerCount (s.phase + 1) ≤ layerCount d at h
    rw [layerCount_succ] at h
    have := s.step_le
    omega⟩

/-- Decode a layer ordinal by comparing against one triangular prefix per phase. -/
def layerAt : (d : ℕ) → Fin (layerCount d) → Layer d
  | 0, i => Fin.elim0 i
  | d + 1, i =>
    if h : i.val < layerCount d then
      let s := layerAt d ⟨i.val, h⟩
      ⟨s.phase, s.step, Nat.lt_succ_of_lt s.phase_lt, s.step_le⟩
    else
      ⟨d, i.val - layerCount d, Nat.lt_succ_self _, by
        have hbound := i.isLt
        have := layerCount_succ d
        omega⟩

theorem ordinal_layerAt (i : Fin (layerCount d)) : (layerAt d i).ordinal = i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    apply Fin.ext
    simp only [Layer.ordinal, layerAt]
    split
    · exact congrArg Fin.val (ih _)
    · change layerCount d + (i.val - layerCount d) = i.val
      omega

theorem Layer.ordinal_injective : Function.Injective (Layer.ordinal (d := d)) := by
  intro a b hab
  have hn := congrArg Fin.val hab
  change layerCount a.phase + a.step = layerCount b.phase + b.step at hn
  have upper (s : Layer d) : layerCount s.phase + s.step < layerCount (s.phase + 1) := by
    rw [layerCount_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le s.step_le) _
  have mono : Monotone layerCount := fun _ _ h ↦ Nat.choose_le_choose 2 (Nat.succ_le_succ h)
  have hp : a.phase = b.phase := by
    rcases lt_trichotomy a.phase b.phase with h | h | h
    · have : layerCount (a.phase + 1) ≤ layerCount b.phase := mono h
      have := upper a
      omega
    · exact h
    · have : layerCount (b.phase + 1) ≤ layerCount a.phase := mono h
      have := upper b
      omega
  exact Layer.ext hp (by rw [hp] at hn; omega)

/-- Bijection between physical sorting layers and their consecutive field numbers. -/
def layerEquiv (d : ℕ) : Layer d ≃ Fin (layerCount d) where
  toFun := Layer.ordinal
  invFun := layerAt d
  left_inv s := Layer.ordinal_injective (ordinal_layerAt s.ordinal)
  right_inv := ordinal_layerAt

/-- One block in a sorting direction contains five words per padded record. -/
def blockBits (H w : ℕ) : ℕ := 4 * H * 5 * w

/-- Successor fields carry status, cost, state, and one final five-word record.
The direction is zero for send and one for receive. -/
abbrev Slot (d H w : ℕ) :=
  (Fin 2 × Fin (8 * w)) ⊕ (Layer d × (Fin 2 × Fin (blockBits H w)))

/-- Number of incident bits at one site, counting both successor fields and a send and receive
block at every cross-site sorting layer. -/
def width (d H w : ℕ) : ℕ := 2 * (8 * w) + layerCount d * (2 * blockBits H w)

/-- Equation (10.1), with `d = log₂ S`. Both endpoints reserve both successor fields. -/
theorem width_eq (d H w : ℕ) :
    width d H w = 16 * w + 40 * H * w * (d + 1).choose 2 := by
  unfold width blockBits layerCount
  ring

/-- A uniform constant in the asymptotic estimate of (10.1), with `H = 2^e`
and `S = 2^d`. The sort has `log₂ (4HS)` phases. -/
theorem width_le (d e w : ℕ) :
    width d (2 ^ e) w ≤ 56 * (2 ^ e) * w * ((4 * 2 ^ e * 2 ^ d).log2) ^ 2 := by
  have hlog : (4 * 2 ^ e * 2 ^ d).log2 = 2 + e + d := by
    rw [show 4 * 2 ^ e * 2 ^ d = 2 ^ (2 + e + d) by rw [pow_add, pow_add]; rfl]
    exact Nat.log2_two_pow
  have hcount : (d + 1).choose 2 ≤ (2 + e + d) ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul (by omega) (by omega))
  have hpos := Nat.two_pow_pos e
  have hsquare : 1 ≤ (2 + e + d) ^ 2 := Nat.one_le_pow _ _ (by omega)
  rw [width_eq, hlog]
  calc
    16 * w + 40 * 2 ^ e * w * (d + 1).choose 2 ≤
        (16 * 2 ^ e * w + 40 * 2 ^ e * w) * (2 + e + d) ^ 2 := by
      rw [Nat.add_mul]
      apply Nat.add_le_add
      · exact (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ hpos)).trans
          (Nat.le_mul_of_pos_right _ hsquare)
      · exact Nat.mul_le_mul_left _ hcount
    _ = _ := by ring

/-- A contiguous, invertible bit address: the two successor fields precede the
send/receive field pair for each sorting layer in chronological order. -/
def offset (d H w : ℕ) : Slot d H w ≃ Fin (width d H w) :=
  (finProdFinEquiv.sumCongr
    (((layerEquiv d).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv

variable {H w : ℕ}

theorem offset_successor (dir : Fin 2) (j : Fin (8 * w)) :
    (offset d H w (.inl (dir, j))).val = 8 * w * dir.val + j.val := by
  change j.val + 8 * w * dir.val = _
  omega

theorem offset_sort (s : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (offset d H w (.inr (s, dir, j))).val =
      16 * w + s.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val := by
  change 2 * (8 * w) + (j.val + blockBits H w * dir.val + 2 * blockBits H w * s.ordinal.val) = _
  ring

/-- The common partner of all records sent by a site at this layer. -/
def Layer.partner (s : Layer d) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨RAMSort.partner s.siteBit v.val, RAMSort.partner_lt v.isLt s.siteBit_lt⟩

@[simp] theorem Layer.partner_partner (s : Layer d) (v : Fin (2 ^ d)) :
    s.partner (s.partner v) = v :=
  Fin.ext (RAMSort.partner_partner _ _)

theorem Layer.partner_ne (s : Layer d) (v : Fin (2 ^ d)) : s.partner v ≠ v :=
  fun h ↦ RAMSort.partner_ne _ _ (congrArg Fin.val h)

theorem Layer.record_partner (s : Layer d) (v : Fin (2 ^ d)) {h : ℕ} (j : Fin (2 ^ h)) :
    RAMSort.partner (h + s.siteBit) (v.val * 2 ^ h + j.val) =
      (s.partner v).val * 2 ^ h + j.val := by
  simpa [Layer.partner] using RAMSort.partner_cross v.val j.isLt (Nat.le_add_right h s.siteBit)

/-- The missing successor send at the last site and receive at the first site
are represented by `none`. All other bits have one peer with opposite direction. -/
def peer (v : Fin (2 ^ d)) : Slot d H w → Option (Fin (2 ^ d) × Slot d H w)
  | .inl (dir, j) =>
    if dir = 0 then
      if h : v.val + 1 < 2 ^ d then some (⟨v.val + 1, h⟩, .inl (1, j)) else none
    else
      if h : 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | .inr (s, dir, j) => some (s.partner v, .inr (s, dir.rev, j))

theorem peer_send_end (v : Fin (2 ^ d)) (h : v.val + 1 = 2 ^ d) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (0, j)) = none := by simp [peer, h]

theorem peer_receive_start (v : Fin (2 ^ d)) (h : v.val = 0) (j : Fin (8 * w)) :
    peer (H := H) v (.inl (1, j)) = none := by simp [peer, h]

/-- Direction of an incident bit, in both parts of the layout. -/
def direction : Slot d H w → Fin 2
  | .inl (dir, _) | .inr (_, dir, _) => dir

private theorem peer_pair {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) ∧ direction q = (direction p).rev := by
  rcases p with ⟨dir, j⟩ | ⟨s, dir, j⟩
  · by_cases hd : dir = 0
    · subst dir
      by_cases h : v.val + 1 < 2 ^ d
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact ⟨by simp [peer], rfl⟩
      · simp [peer, h] at hp
    · have hdir : dir = 1 := by
        apply Fin.ext
        have := dir.isLt
        have : dir.val ≠ 0 := fun he ↦ hd (Fin.ext he)
        omega
      subst dir
      by_cases h : 0 < v.val
      · simp [peer, h] at hp
        obtain ⟨rfl, rfl⟩ := hp
        have he : v.val - 1 + 1 = v.val := by omega
        exact ⟨by simp [peer, he, v.isLt], rfl⟩
      · simp [peer, h] at hp
  · cases hp
    exact ⟨by simp [peer], rfl⟩

/-- Each actual connection pairs two ports and can be traced from either end. -/
theorem peer_reverse {v u : Fin (2 ^ d)} {p q : Slot d H w} (hp : peer v p = some (u, q)) :
    peer u q = some (v, p) := (peer_pair hp).1

theorem peer_direction {v u : Fin (2 ^ d)} {p q : Slot d H w}
    (hp : peer v p = some (u, q)) : direction q = (direction p).rev := (peer_pair hp).2

private theorem rev_eq_zero_iff (i : Fin 2) : i.rev = 0 ↔ i ≠ 0 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  change 2 - (i.val + 1) = 0 ↔ i.val ≠ 0
  omega

/-- One incident bit position specified by its site and its local communication slot. -/
abbrev Endpoint (d H w : ℕ) := Fin (2 ^ d) × Slot d H w

/-- Shared assignments carry one bit per existing send. There is no independent
assignment to a clamped field or to the receiving copy of a shared bit. -/
def IsSend (x : Endpoint d H w) : Prop :=
  direction x.2 = 0 ∧ (peer x.1 x.2).isSome

instance (x : Endpoint d H w) : Decidable (IsSend x) := by
  unfold IsSend
  infer_instance

/-- A sending endpoint of an existing link, indexing the one Boolean shared with its matching
receiving endpoint. -/
abbrev SharedBit (d H w : ℕ) := {x : Endpoint d H w // IsSend x}

/-- Locate a port's bit in the array of sends. A missing endpoint is zero. -/
def source (x : Endpoint d H w) : Option (Endpoint d H w) :=
  (peer x.1 x.2).map fun y ↦ if direction x.2 = 0 then x else y

theorem source_shared {x s : Endpoint d H w} (hs : source x = some s) : IsSend s := by
  cases h : peer x.1 x.2 with
  | none => simp [source, h] at hs
  | some y =>
    by_cases hx : direction x.2 = 0
    · simp [source, h, hx] at hs
      subst s
      simp [IsSend, hx, h]
    · simp [source, h, hx] at hs
      subst s
      exact ⟨(peer_direction h).trans ((rev_eq_zero_iff _).2 hx), by simp [peer_reverse h]⟩

theorem source_send (s : SharedBit d H w) : source s.val = some s.val := by
  have hh := s.property.2
  cases h : peer s.val.1 s.val.2 with
  | none => simp [h] at hh
  | some y => simp [source, h, s.property.1]

theorem source_peer {x y : Endpoint d H w} (h : peer x.1 x.2 = some y) :
    source x = source y := by
  have hr := peer_reverse h
  have hd := peer_direction h
  by_cases hx : direction x.2 = 0
  · have hy : direction y.2 ≠ 0 := by simpa [hd, rev_eq_zero_iff] using hx
    simp [source, h, hr, hx, hy]
  · have hy : direction y.2 = 0 := hd.trans ((rev_eq_zero_iff _).2 hx)
    simp [source, h, hr, hx, hy]

/-- Clamps and pairwise equality are exactly the constraints on incident bit values. -/
def Compatible (b : Endpoint d H w → Bool) : Prop :=
  (∀ x, peer x.1 x.2 = none → b x = false) ∧
  (∀ x y, peer x.1 x.2 = some y → b x = b y)

def sentValue (b : SharedBit d H w → Bool) (s : Endpoint d H w) : Bool :=
  if h : IsSend s then b ⟨s, h⟩ else false

/-- Shared assignments and compatible incident assignments have equal multiplicities,
including the one-site case where both successor fields are clamped. -/
def assignmentEquiv (d H w : ℕ) :
    (SharedBit d H w → Bool) ≃ {b : Endpoint d H w → Bool // Compatible b} where
  toFun b := ⟨fun x ↦ ((source x).map (sentValue b)).getD false, by
    constructor
    · intro x hx
      simp [source, hx]
    · intro x y hxy
      exact congrArg (fun z ↦ (z.map (sentValue b)).getD false) (source_peer hxy)⟩
  invFun b := fun s ↦ b.val s.val
  left_inv b := funext fun s ↦ by simp [source_send, sentValue, s.property]
  right_inv b := by
    apply Subtype.ext
    funext x
    cases h : peer x.1 x.2 with
    | none => simp [source, h, b.property.1 x h]
    | some y =>
      by_cases hx : direction x.2 = 0
      · have hs : source x = some x := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs]
      · have hs : source x = some y := by simp [source, h, hx]
        simp [hs, sentValue, source_shared hs, b.property.2 x y h]

end RAMLayout

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSharedFields
section
/-!
# Indexing shared assignments by physical sends

A shared assignment in Lemma 10.1 consists of one successor message for each
of the first `S-1` sites and one sorting send per layer and site. The final
successor send and the initial successor receive are clamped. The following
equivalences retain exactly the bits of those actual messages.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMLayout

instance (d : ℕ) : Fintype (Layer d) :=
  Fintype.ofEquiv (Fin (layerCount d)) (layerEquiv d).symm

instance (d H w : ℕ) : DecidableEq (SharedBit d H w) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

/-- Index of one transmitted bit, either on an internal successor wire or in a specified site’s
outgoing block for a sorting layer. -/
abbrev SendIndex (d H w : ℕ) :=
  (Fin (2 ^ d - 1) × Fin (8 * w)) ⊕ (Layer d × (Fin (2 ^ d) × Fin (blockBits H w)))

variable {d H w : ℕ}

/-- The physical source endpoint of each indexed send. -/
def sendBit : SendIndex d H w → SharedBit d H w
  | .inl (u, j) =>
    let v : Fin (2 ^ d) := ⟨u.val, by have := u.isLt; omega⟩
    ⟨(v, .inl (0, j)), rfl, by
      have hv : v.val + 1 < 2 ^ d := by have := u.isLt; dsimp [v]; omega
      simp [peer, hv]⟩
  | .inr (s, v, j) => ⟨(v, .inr (s, 0, j)), rfl, by simp [peer]⟩

theorem existing_successor {v : Fin (2 ^ d)} {j : Fin (8 * w)}
    (h : (peer (H := H) v (.inl (0, j))).isSome) : v.val < 2 ^ d - 1 := by
  by_contra hn
  have hh : ¬ v.val + 1 < 2 ^ d := by omega
  simp [peer, hh] at h

/-- Recover the array indices of an actual sender from its endpoint. -/
def indexOfSend (x : SharedBit d H w) : SendIndex d H w :=
  match h : x.val.2 with
  | .inl (dir, j) =>
    .inl (⟨x.val.1.val, existing_successor (H := H) (j := j) (by
      have hd := x.property.1
      have hp := x.property.2
      rw [h] at hd hp
      change dir = 0 at hd
      simpa [hd] using hp)⟩, j)
  | .inr (s, _, j) => .inr (s, x.val.1, j)

/-- Bijection between successor-or-sorting array indices and their physical shared sender
endpoints. -/
def sendIndexEquiv (d H w : ℕ) : SendIndex d H w ≃ SharedBit d H w where
  toFun := sendBit
  invFun := indexOfSend
  left_inv i := by
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨⟨v, ⟨dir, j⟩ | ⟨s, dir, j⟩⟩, hd, _⟩ <;>
      change dir = 0 at hd <;> subst dir <;> rfl

/-- One successor vector for each internal boundary and one block vector for
each sorting exchange. Each array entry is the vector sent by the named site. -/
abbrev SendArrays (d H w : ℕ) :=
  (Fin (2 ^ d - 1) → Fin (8 * w) → Bool) ×
    (Layer d → Fin (2 ^ d) → Fin (blockBits H w) → Bool)

/-- Reindex an assignment on shared bits as the array of successor messages and the
layer-by-site array of sorting blocks. -/
def sendArraysEquiv (d H w : ℕ) : (SharedBit d H w → Bool) ≃ SendArrays d H w where
  toFun b := (fun v j ↦ b (sendBit (.inl (v, j))),
    fun s v j ↦ b (sendBit (.inr (s, v, j))))
  invFun a x :=
    match indexOfSend x with
    | .inl (v, j) => a.1 v j
    | .inr (s, v, j) => a.2 s v j
  left_inv b := by
    funext x
    obtain ⟨i, rfl⟩ := (sendIndexEquiv d H w).surjective x
    rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> rfl
  right_inv a := by
    apply Prod.ext
    · funext ⟨v, hv⟩ j
      rfl
    · rfl

/-- Reconstruct compatible incident fields from sender-indexed message arrays. -/
def incidentEquiv (d H w : ℕ) :
    SendArrays d H w ≃ {b : Endpoint d H w → Bool // Compatible b} :=
  (sendArraysEquiv d H w).symm.trans (assignmentEquiv d H w)

/-- Linear local bit address for a site's physical sender arrays. -/
def incidentBits (a : SendArrays d H w) (v : Fin (2 ^ d)) : Fin (width d H w) → Bool :=
  fun i ↦ (incidentEquiv d H w a).val (v, (offset d H w).symm i)

@[simp] theorem incidentBits_offset (a : SendArrays d H w) (v : Fin (2 ^ d)) (p : Slot d H w) :
    incidentBits a v (offset d H w p) = (incidentEquiv d H w a).val (v, p) := by
  simp [incidentBits]

theorem incident_send (a : SendArrays d H w) (i : SendIndex d H w) :
    (incidentEquiv d H w a).val (sendBit i).val =
      match i with
      | .inl (v, j) => a.1 v j
      | .inr (s, v, j) => a.2 s v j := by
  have hinv := (assignmentEquiv d H w).symm_apply_apply ((sendArraysEquiv d H w).symm a)
  have he := congrFun hinv (sendBit i)
  rcases i with ⟨⟨v, hv⟩, j⟩ | ⟨s, v, j⟩ <;> exact he

theorem incident_receive_sort (a : SendArrays d H w) (s : Layer d) (v : Fin (2 ^ d))
    (j : Fin (blockBits H w)) :
    (incidentEquiv d H w a).val (v, .inr (s, 1, j)) = a.2 s (s.partner v) j := by
  have h : peer v (.inr (s, 1, j)) = some (sendBit (.inr (s, s.partner v, j))).val := rfl
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inr (s, s.partner v, j)))

theorem incident_receive_successor (a : SendArrays d H w) (v : Fin (2 ^ d)) (hv : 0 < v.val)
    (j : Fin (8 * w)) :
    (incidentEquiv d H w a).val (v, .inl (1, j)) =
      a.1 ⟨v.val - 1, by have := v.isLt; omega⟩ j := by
  let u : Fin (2 ^ d - 1) := ⟨v.val - 1, by have := v.isLt; omega⟩
  have h : peer (H := H) v (.inl (1, j)) = some (sendBit (.inl (u, j))).val := by
    simp [peer, hv, sendBit, u]
  exact ((incidentEquiv d H w a).property.2 _ _ h).trans (incident_send a (.inl (u, j)))

theorem incident_clamp (a : SendArrays d H w) (x : Endpoint d H w) (h : peer x.1 x.2 = none) :
    (incidentEquiv d H w a).val x = false := (incidentEquiv d H w a).property.1 x h

end RAMLayout

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMTranscript
section
/-!
# Addressing internal transcript bits for the paired-group counter

Section 11 of *VP and VNP differ over every field* chooses each internal
directed-message bit at its sending endpoint. The second pass reads this
bit at either endpoint, while the two absent successor ports return zero.
The scratch location is the sender site and the sender's local input offset.
This address calculation uses only public indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout

variable {d H w : ℕ}

/-- Compute the designated sending endpoint, using only the slot indices. -/
def sourcePort : Endpoint d H w → Option (Endpoint d H w)
  | (v, .inl (dir, j)) =>
    if dir = 0 then
      if v.val + 1 < 2 ^ d then some (v, .inl (0, j)) else none
    else
      if 0 < v.val then some (⟨v.val - 1, by omega⟩, .inl (0, j)) else none
  | (v, .inr (l, dir, j)) =>
    some (if dir = 0 then v else l.partner v, .inr (l, 0, j))

theorem sourcePort_eq_source (x : Endpoint d H w) : sourcePort x = source x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [sourcePort, source, peer, direction, hv]
  · by_cases hv : 0 < v.val <;> simp [sourcePort, source, peer, direction, hv]
  · rfl
  · rfl

/-- The first pass chooses one bit at each actual successor or sorting send. -/
def designated : Endpoint d H w → Bool
  | (v, .inl (dir, _)) => decide (dir = 0 ∧ v.val + 1 < 2 ^ d)
  | (_, .inr (_, dir, _)) => decide (dir = 0)

theorem designated_iff (x : Endpoint d H w) : designated x = true ↔ IsSend x := by
  rcases x with ⟨v, ⟨dir, j⟩ | ⟨l, dir, j⟩⟩ <;> fin_cases dir
  · by_cases hv : v.val + 1 < 2 ^ d <;> simp [designated, IsSend, direction, peer, hv]
  · simp [designated, IsSend, direction]
  · simp [designated, IsSend, direction, peer]
  · simp [designated, IsSend, direction]

/-- The bit-choice domain of the first pass is exactly the primed transcript's
shared-bit domain. -/
def designatedEquiv (d H w : ℕ) : {x : Endpoint d H w // designated x = true} ≃ SharedBit d H w :=
  Equiv.subtypeEquivRight designated_iff

theorem sourcePort_eq_self_iff (x : Endpoint d H w) :
    sourcePort x = some x ↔ designated x = true := by
  rw [sourcePort_eq_source, designated_iff]
  refine ⟨source_shared, ?_⟩
  rintro ⟨hd, hp⟩
  cases h : peer x.1 x.2 with
  | none => simp [h] at hp
  | some y => simp [source, h, hd]

/-- Every lookup that finds a sender terminates there. -/
theorem sourcePort_idempotent {x y : Endpoint d H w} (h : sourcePort x = some y) :
    sourcePort y = some y :=
  (sourcePort_eq_self_iff y).mpr ((designated_iff y).mpr
    (source_shared ((sourcePort_eq_source x).symm.trans h)))

/-- Rectangular scratch coordinates within one of the two groups. -/
abbrev Address (d H w : ℕ) := Fin (2 ^ d) × Fin (width d H w)

/-- Identify a transcript endpoint with its site index and its local bit offset in the
rectangular scratch array. -/
def portAddress (d H w : ℕ) : Endpoint d H w ≃ Address d H w :=
  (Equiv.refl _).prodCongr (offset d H w)

/-- In the first pass only designated cells are assigned a choice bit. -/
def scratchBits (bits : SharedBit d H w → Bool) (a : Address d H w) : Bool :=
  let x := (portAddress d H w).symm a
  if h : designated x = true then bits ((designatedEquiv d H w) ⟨x, h⟩) else false

/-- In the second pass every connected port makes one scratch read.
A missing connection returns zero without reading the scratch array. -/
def readPort (bits : SharedBit d H w → Bool) (x : Endpoint d H w) : Bool :=
  ((sourcePort x).map (fun y ↦ scratchBits bits (portAddress d H w y))).getD false

theorem scratchBits_designated (bits : SharedBit d H w → Bool) (x : SharedBit d H w) :
    scratchBits bits (portAddress d H w x.val) = bits x := by
  simp [scratchBits, (designated_iff x.val).mpr x.property, designatedEquiv]
  rfl

/-- Reading a primed endpoint supplies exactly the bit obtained by identifying
its transcript ports, for every assignment of sends. -/
theorem readPort_eq_assignment (bits : SharedBit d H w → Bool) (x : Endpoint d H w) :
    readPort bits x = ((assignmentEquiv d H w) bits).val x := by
  unfold readPort
  rw [sourcePort_eq_source]
  change _ = ((source x).map _).getD false
  cases h : source x with
  | none => rfl
  | some y =>
    have hy := source_shared h
    exact (scratchBits_designated bits ⟨y, hy⟩).trans (by
      change bits ⟨y, hy⟩ = if h' : IsSend y then bits ⟨y, h'⟩ else false
      rw [dite_eq_left hy])

/-- Correctness at a linear incident-input offset. No message parser
participates in this read. -/
theorem readPort_eq_incident (bits : SharedBit d H w → Bool) (v : Fin (2 ^ d))
    (k : Fin (width d H w)) :
    readPort bits (v, (offset d H w).symm k) =
      incidentBits (sendArraysEquiv d H w bits) v k := by
  rw [readPort_eq_assignment]
  simp [incidentBits, incidentEquiv]

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortNetwork
section
/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- A contiguous block of records in the network. -/
abbrev Wires (b : ℕ) (α : Type*) := Fin (2 ^ b) → α

theorem double_width (b : ℕ) : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Read the first half of a block. -/
def lo {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i, by rw [double_width]; omega⟩

/-- Read the second half of a block. -/
def hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) (i : Fin (2 ^ b)) : α :=
  x ⟨i + 2 ^ b, by rw [double_width]; omega⟩

/-- Write the two halves of a block. -/
def join {b : ℕ} {α : Type*} (x y : Wires b α) (i : Fin (2 ^ (b + 1))) : α :=
  if h : (i : ℕ) < 2 ^ b then x ⟨i, h⟩
  else y ⟨i - 2 ^ b, by have := double_width b; have := i.isLt; omega⟩

@[simp] theorem lo_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    lo (join x y) = x := by funext i; simp [lo, join, i.isLt]

@[simp] theorem hi_join {b : ℕ} {α : Type*} (x y : Wires b α) :
    hi (join x y) = y := by funext i; simp [hi, join]

@[simp] theorem join_lo_hi {b : ℕ} {α : Type*} (x : Wires (b + 1) α) :
    join (lo x) (hi x) = x := by
  funext i
  simp only [join, lo, hi]
  split <;> congr 1
  apply Fin.ext
  change i.val - 2 ^ b + 2 ^ b = i.val
  omega

/-- Equality of blocks can be checked separately on each half. -/
theorem eq_of_halves {b : ℕ} {α : Type*} {x y : Wires (b + 1) α}
    (h₀ : lo x = lo y) (h₁ : hi x = hi y) : x = y := by
  rw [← join_lo_hi x, ← join_lo_hi y, h₀, h₁]

variable {α : Type*} [LinearOrder α]

/-- Value written at the smaller index of a comparator. -/
def lower (up : Bool) (x y : α) : α := if up then min x y else max x y

/-- Value written at the larger index of a comparator. -/
def upper (up : Bool) (x y : α) : α := if up then max x y else min x y

/-- One merge phase. The two recursive calls are parallel disjoint blocks. -/
def merge : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x =>
    join (merge b up (fun i ↦ lower up (lo x i) (hi x i)))
      (merge b up (fun i ↦ upper up (lo x i) (hi x i)))

/-- Sort a block, with ascending order requested by `true`. -/
def sort : (b : ℕ) → Bool → Wires b α → Wires b α
  | 0, _, x => x
  | b + 1, up, x => merge (b + 1) up (join (sort b true (lo x)) (sort b false (hi x)))

section Map

variable {β : Type*} [LinearOrder β]

omit [LinearOrder α] [LinearOrder β] in
private theorem map_join {b : ℕ} (f : α → β) (x y : Wires b α) :
    f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  simp only [Function.comp_apply, join]
  split <;> rfl

/-- Thresholding commutes with every comparator, and hence with a full merge. -/
theorem merge_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ merge b up x = merge b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [merge, map_join, ih]
    congr 1 <;> congr 1 <;> funext i <;>
      cases up <;> simp [lower, upper, lo, hi, hf.map_min, hf.map_max]

/-- A monotone map can be pushed from the output to the input of the network. -/
theorem sort_map (f : α → β) (hf : Monotone f) (b : ℕ) (up : Bool) (x : Wires b α) :
    f ∘ sort b up x = sort b up (f ∘ x) := by
  induction b generalizing up with
  | zero => rfl
  | succ b ih =>
    simp only [sort, merge_map f hf, map_join, ih]
    rfl

end Map

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortLayers
section
/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Read an aligned block of `2^k` records from the global array. -/
def block (k site : ℕ) (x : ℕ → α) : Wires k α := fun i ↦ x (site * 2 ^ k + i)

private theorem leftBase (k site : ℕ) : (2 * site) * 2 ^ k = site * 2 ^ (k + 1) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem rightBase (k site : ℕ) :
    (2 * site + 1) * 2 ^ k = site * 2 ^ (k + 1) + 2 ^ k := by
  rw [Nat.add_mul, Nat.one_mul, leftBase]

@[simp] theorem lo_block (k site : ℕ) (x : ℕ → α) :
    lo (block (k + 1) site x) = block k (2 * site) x := by
  funext i
  simp [lo, block, leftBase]

@[simp] theorem hi_block (k site : ℕ) (x : ℕ → α) :
    hi (block (k + 1) site x) = block k (2 * site + 1) x := by
  funext i
  simp only [hi, block, rightBase]
  congr 1
  omega

variable [LinearOrder α]

/-- A layer with stride `2^j`. The direction function is shared by the
positions of each block being merged. -/
def comparatorLayer (j : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (i : ℕ) : α :=
  let p := partner j i
  if i < p then lower (direction i) (x i) (x p) else upper (direction i) (x p) (x i)

/-- Strides in a phase are applied from `2^(k-1)` down to one. -/
def runStrides : ℕ → (ℕ → Bool) → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | k + 1, direction, x => runStrides k direction (comparatorLayer k direction x)

private theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

private theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Even-numbered blocks in phase `a` are ascending. -/
def phaseDirection (a i : ℕ) : Bool := decide ((i / 2 ^ a) % 2 = 0)

@[simp] theorem phaseDirection_block (a site : ℕ) {i : ℕ} (hi : i < 2 ^ a) :
    phaseDirection a (site * 2 ^ a + i) = decide (site % 2 = 0) := by
  simp [phaseDirection, Nat.mul_comm site, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt hi]

/-- Execute phases one through `a`, choosing the comparator directions
from the global block numbers. -/
def runPhases : ℕ → (ℕ → α) → (ℕ → α)
  | 0, x => x
  | a + 1, x => runStrides (a + 1) (phaseDirection (a + 1)) (runPhases a x)

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

/-- Run the network on a specified array width, with the requested direction
for its final merge. Earlier phases use their ordinary alternating directions. -/
def runSort : ℕ → Bool → (ℕ → α) → (ℕ → α)
  | 0, _, x => x
  | a + 1, up, x => runStrides (a + 1) (fun _ ↦ up) (runPhases a x)

/-- Restricting the globally addressed execution to the first finite block
recovers Batcher's network in either requested direction. -/
theorem block_runSort (a : ℕ) (up : Bool) (x : ℕ → α) :
    block a 0 (runSort a up x) = sort a up (block a 0 x) := by
  cases a with
  | zero => rfl
  | succ a =>
    rw [runSort, block_runStrides _ _ _ _ _ (fun _ _ ↦ rfl), sort]
    congr 1
    apply eq_of_halves <;> simp [block_runPhases]

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortPerm
section
/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- In wire order, joining two contiguous blocks concatenates their record lists. -/
theorem ofFn_join {b : ℕ} (x y : Wires b α) :
    List.ofFn (join x y) = List.ofFn x ++ List.ofFn y := by
  apply List.ext_getElem
  · rw [List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
      Nat.pow_succ, Nat.mul_two]
  intro i hi hj
  rw [List.getElem_append]
  simp [List.getElem_ofFn, join]

private theorem ofFn_halves {b : ℕ} (x : Wires (b + 1) α) :
    List.ofFn (lo x) ++ List.ofFn (hi x) = List.ofFn x := by
  rw [← ofFn_join, join_lo_hi]

variable [LinearOrder α]

/-- A single parallel comparison layer preserves all input records. -/
theorem compare_perm {n : ℕ} (up : Bool) (x y : Fin n → α) :
    (List.ofFn (fun i ↦ lower up (x i) (y i)) ++ List.ofFn (fun i ↦ upper up (x i) (y i))).Perm
      (List.ofFn x ++ List.ofFn y) := by
  apply List.perm_iff_count.mpr
  intro a
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [List.count_append] at ih
    simp only [List.count_append, List.ofFn_succ, List.count_cons]
    let wt (z : α) : ℕ := if z == a then 1 else 0
    have heads : wt (lower up (x 0) (y 0)) + wt (upper up (x 0) (y 0)) = wt (x 0) + wt (y 0) := by
      rcases le_total (x 0) (y 0) with h | h
      · cases up <;> simp [lower, upper, min_eq_left h, max_eq_right h, Nat.add_comm]
      · cases up <;> simp [lower, upper, min_eq_right h, max_eq_left h, Nat.add_comm]
    dsimp [wt] at heads
    omega

/-- A merge phase preserves the multiset of records of the input block. -/
theorem merge_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (merge b up x)).Perm (List.ofFn x) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [merge, ofFn_join, ← ofFn_halves x]
    exact ((ih _).append (ih _)).trans (compare_perm up (lo x) (hi x))

/-- The full network preserves every record and its multiplicity. -/
theorem sort_perm (b : ℕ) (up : Bool) (x : Wires b α) :
    (List.ofFn (sort b up x)).Perm (List.ofFn x) := by
  induction b generalizing up with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    rw [sort]
    refine (merge_perm _ _ _).trans ?_
    rw [ofFn_join, ← ofFn_halves x]
    exact (ih true _).append (ih false _)

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortReplay
section
/-!
# Local replay of the distributed sorting layers

A site keeps its current records and reads the matching site's send field
only at a cross-site stride. The local check at every such layer compares
its outgoing field with its own pre-comparison block. For a fixed input all
send fields are uniquely determined by these checks, and the final records
at each site agree with the globally addressed bitonic network.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- One comparator layer in an array with `2^b` positions. -/
@[ext] structure Stage (b : ℕ) where
  /-- Bitonic merge phase exponent, whose bit in the global wire index selects the comparison
  direction. -/
  phase : ℕ
  /-- Bit position toggled in the wire index to find its comparator partner in this layer. -/
  stride : ℕ
  stride_lt : stride < phase
  phase_le : phase ≤ b
  deriving DecidableEq

/-- The last `k` layers of phase `a`, in the order of execution. -/
def strides (b a : ℕ) (ha : a ≤ b) : (k : ℕ) → k ≤ a → List (Stage b)
  | 0, _ => []
  | k + 1, hk => ⟨a, k, hk, ha⟩ :: strides b a ha k (Nat.le_of_succ_le hk)

/-- All layers in phases one through `a` of a fixed-width array. -/
def phases (b : ℕ) : (a : ℕ) → a ≤ b → List (Stage b)
  | 0, _ => []
  | a + 1, ha => phases b a (Nat.le_of_succ_le ha) ++ strides b (a+1) ha (a+1) le_rfl

variable {α : Type*}

private def evaluate [LinearOrder α] {b : ℕ} (layers : List (Stage b)) (x : ℕ → α) : ℕ → α :=
  layers.foldl (fun state s ↦ comparatorLayer s.stride (phaseDirection s.phase) state) x

private theorem evaluate_strides [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (k : ℕ) (hk : k ≤ a)
    (x : ℕ → α) :
    evaluate (strides b a ha k hk) x = runStrides k (phaseDirection a) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    change evaluate (strides b a ha k _) (comparatorLayer k (phaseDirection a) x) = _
    rw [ih, runStrides]

private theorem evaluate_phases [LinearOrder α] (b a : ℕ) (ha : a ≤ b) (x : ℕ → α) :
    evaluate (phases b a ha) x = runPhases a x := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [phases, evaluate, List.foldl_append]
    change evaluate (strides b (a+1) ha _ _) (evaluate (phases b a _) x) = _
    rw [ih, evaluate_strides, runPhases]

variable {h d : ℕ}

/-- Exactly one block is sent by each site on a cross-site layer. A local
layer has a unique empty field since its domain `h ≤ s.stride` is empty. -/
abbrev Sends (h d : ℕ) (s : Stage (h+d)) (α : Type*) :=
  h ≤ s.stride → Fin (2 ^ d) → Wires h α

/-- Chronologically arranged outgoing fields. Each receive is addressed to
the corresponding field of its partner site. -/
def Fields (h d : ℕ) (α : Type*) : List (Stage (h+d)) → Type _
  | [] => PUnit
  | s :: ss => Sends h d s α × Fields h d α ss

/-- Arithmetic address of the unique sender supplying this entire block. -/
def sourceSite (s : Stage (h+d)) (hc : h ≤ s.stride) (v : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨partner (s.stride - h) v, partner_lt v.isLt (by have := s.stride_lt; have := s.phase_le; omega)⟩

variable [LinearOrder α]

/-- Update one site's block. Internal strides read both records locally.
Cross-site strides read the partner's outgoing block at the same offset. -/
def localLayer (s : Stage (h+d)) (send : Sends h d s α) (v : Fin (2 ^ d))
    (current : Wires h α) (i : Fin (2 ^ h)) : α :=
  let g := v.val * 2 ^ h + i.val
  let other := if hc : h ≤ s.stride then send hc (sourceSite s hc v) i
    else current ⟨partner s.stride i, partner_lt i.isLt (Nat.lt_of_not_ge hc)⟩
  if g < partner s.stride g then lower (phaseDirection s.phase g) (current i) other
  else upper (phaseDirection s.phase g) other (current i)

/-- Sending the actual pre-comparison records produces the same local block
as the XOR comparator layer. -/
theorem localLayer_block (s : Stage (h+d)) (x : ℕ → α) (v : Fin (2 ^ d)) :
    localLayer s (fun _ u ↦ block h u.val x) v (block h v.val x) =
      block h v.val (comparatorLayer s.stride (phaseDirection s.phase) x) := by
  funext i
  by_cases hc : h ≤ s.stride
  · simp only [localLayer, hc, dite_true, block, comparatorLayer, sourceSite,
      partner_cross v.val i.isLt hc]
  · simp only [localLayer, hc, dite_false, block, comparatorLayer,
      partner_local v.val i.isLt (Nat.lt_of_not_ge hc)]

/-- All outgoing fields agree with this site's computed records. -/
def checks (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Prop
  | [], _, _ => True
  | s :: ss, fields, current =>
    (∀ hc, fields.1 hc v = current) ∧ checks v ss fields.2 (localLayer s fields.1 v current)

/-- The site's final records, computed only from its local input and the
cross-site receive fields. -/
def replay (v : Fin (2 ^ d)) :
    (ss : List (Stage (h+d))) → Fields h d α ss → Wires h α → Wires h α
  | [], _, current => current
  | s :: ss, fields, current => replay v ss fields.2 (localLayer s fields.1 v current)

/-- The actual pre-comparison blocks sent throughout a sequence of layers. -/
def actual : (ss : List (Stage (h+d))) → (ℕ → α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, x => (fun _ v ↦ block h v.val x,
      actual ss (comparatorLayer s.stride (phaseDirection s.phase) x))

theorem checks_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    checks v ss (actual ss x) (block h v.val x) := by
  induction ss generalizing x with
  | nil => trivial
  | cons s ss ih =>
    simp only [checks, actual, localLayer_block]
    exact ⟨fun _ ↦ trivial, ih _⟩

/-- The local send checks determine the entire exchange transcript uniquely. -/
theorem fields_eq_actual (ss : List (Stage (h+d))) (fields : Fields h d α ss) (x : ℕ → α)
    (hc : ∀ v, checks v ss fields (block h v.val x)) : fields = actual ss x := by
  induction ss generalizing x with
  | nil => cases fields; rfl
  | cons s ss ih =>
    rcases fields with ⟨f, fs⟩
    have hhead : f = fun _ v ↦ block h v.val x := funext fun h ↦ funext fun v ↦ (hc v).1 h
    subst f
    simp only [checks, localLayer_block] at hc
    exact Prod.ext rfl (ih fs _ (fun v ↦ (hc v).2))

private theorem replay_actual (ss : List (Stage (h+d))) (x : ℕ → α) (v : Fin (2 ^ d)) :
    replay v ss (actual ss x) (block h v.val x) = block h v.val (evaluate ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [replay, actual, localLayer_block]
    exact ih _

/-- A locally accepted exchange reconstructs the correct globally sorted
records at every site. -/
theorem replay_phases (fields : Fields h d α (phases (h+d) (h+d) le_rfl)) (x : ℕ → α)
    (hc : ∀ v, checks v _ fields (block h v.val x)) (v : Fin (2 ^ d)) :
    replay v _ fields (block h v.val x) = block h v.val (runPhases (h+d) x) := by
  rw [fields_eq_actual _ _ x hc, replay_actual, evaluate_phases]

/-- For fixed records there is exactly one assignment of cross-site send fields. -/
theorem existsUnique_fields (ss : List (Stage (h+d))) (x : ℕ → α) :
    ∃! fields : Fields h d α ss, ∀ v, checks v ss fields (block h v.val x) :=
  ⟨actual ss x, checks_actual ss x, fun fields hc ↦ fields_eq_actual ss fields x hc⟩

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortFieldIndex
section
/-!
# Sorting stages and the physical exchange fields

In Lemma 10.1 of *VP and VNP differ over every field*, the stride exponent
determines whether a comparison needs an exchange. Every such stage has its
own field at each site, and its addressed record partner is precisely the
site partner designated by that field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

/-- The physical fields index exactly the stages with stride at least the
site block width. Physical steps increase as the stride decreases. -/
def crossStageEquiv (h d : ℕ) : RAMLayout.Layer d ≃ {s : Stage (h + d) // h ≤ s.stride} where
  toFun s :=
    ⟨⟨h + s.phase + 1, h + s.siteBit, by
        unfold RAMLayout.Layer.siteBit
        omega, by have := s.phase_lt; omega⟩, Nat.le_add_right ..⟩
  invFun s :=
    ⟨s.val.phase - h - 1, s.val.phase - s.val.stride - 1,
      by have := s.val.phase_le; have := s.val.stride_lt; have := s.property; omega,
      by have := s.val.stride_lt; have := s.property; omega⟩
  left_inv s := by
    apply RAMLayout.Layer.ext
    · dsimp
      omega
    · dsimp [RAMLayout.Layer.siteBit]
      have := s.step_le
      omega
  right_inv s := by
    rcases s with ⟨⟨a, j, hja, hab⟩, hj⟩
    change h ≤ j at hj
    apply Subtype.ext
    apply Stage.ext <;> dsimp [RAMLayout.Layer.siteBit] <;> omega

/-- The record address in a nonlocal comparator, decoded from its field,
has the same offset at the designated peer site. -/
theorem crossStage_partner {h d : ℕ} (s : {s : Stage (h + d) // h ≤ s.stride})
    (v : Fin (2 ^ d)) (i : Fin (2 ^ h)) :
    partner s.val.stride (v.val * 2 ^ h + i.val) =
      (((crossStageEquiv h d).symm s).partner v).val * 2 ^ h + i.val := by
  obtain ⟨l, rfl⟩ := (crossStageEquiv h d).surjective s
  simp only [Equiv.symm_apply_apply]
  exact l.record_partner v i

/-- The sender read during local replay is the peer specified by the physical field. -/
theorem sourceSite_eq_physical {h d : ℕ} (s : Stage (h + d)) (hc : h ≤ s.stride)
    (v : Fin (2 ^ d)) :
    sourceSite s hc v = ((crossStageEquiv h d).symm ⟨s, hc⟩).partner v := by
  have hs := (crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩
  have hj := congrArg (fun t ↦ t.val.stride) hs
  let l := (crossStageEquiv h d).symm ⟨s, hc⟩
  change h + l.siteBit = s.stride at hj
  apply Fin.ext
  change partner (s.stride - h) v.val = partner l.siteBit v.val
  rw [← hj, Nat.add_sub_cancel_left]

@[simp] theorem mem_strides {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) (s : Stage b) :
    s ∈ strides b a ha k hk ↔ s.phase = a ∧ s.stride < k := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hphase, hstride⟩)
      · exact ⟨rfl, Nat.lt_succ_self k⟩
      · exact ⟨hphase, Nat.lt_succ_of_lt hstride⟩
    · rintro ⟨hphase, hstride⟩
      by_cases h : s.stride = k
      · exact Or.inl (Stage.ext hphase h)
      · exact Or.inr ⟨hphase, by omega⟩

@[simp] theorem mem_phases {b a : ℕ} (ha : a ≤ b) (s : Stage b) :
    s ∈ phases b a ha ↔ s.phase ≤ a := by
  induction a with
  | zero => simp [phases]; have := s.stride_lt; omega
  | succ a ih =>
    rw [phases, List.mem_append, ih, mem_strides]
    have := s.stride_lt
    omega

theorem strides_nodup {b a k : ℕ} (ha : a ≤ b) (hk : k ≤ a) :
    (strides b a ha k hk).Nodup := by
  induction k with
  | zero => simp [strides]
  | succ k ih =>
    rw [strides, List.nodup_cons]
    exact ⟨by simp, ih _⟩

/-- Phases one through `a` visit each of their stages exactly once. -/
theorem phases_nodup {b a : ℕ} (ha : a ≤ b) : (phases b a ha).Nodup := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases, List.nodup_append]
    refine ⟨ih _, strides_nodup _ _, ?_⟩
    intro s hs t ht he
    subst t
    have hprev := (mem_phases _ s).mp hs
    have hnext := ((mem_strides _ _ s).mp ht).1
    omega

/-- The full physical schedule includes every allowed `(phase, stride)`. -/
theorem mem_fullPhases {b : ℕ} (s : Stage b) : s ∈ phases b b le_rfl :=
  (mem_phases _ _).mpr s.phase_le

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMRecordIndex
section
/-!
# Row-major indices for grouped transcript records

The initial record array of Lemma 10.1 has one fixed-width block per group.
Flattening those blocks reads the global array in increasing address order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Reading consecutive aligned blocks enumerates exactly the entries of the large block. -/
theorem flatten_ofFn_blocks (h d : ℕ) (x : ℕ → α) :
    (List.ofFn fun v : Fin (2 ^ d) ↦ List.ofFn (block h v.val x)).flatten =
      List.ofFn (block (h + d) 0 x) := by
  have hs : 2 ^ (h + d) = 2 ^ d * 2 ^ h := by rw [Nat.add_comm, Nat.pow_add]
  rw [List.ofFn_congr hs, List.ofFn_mul]
  simp only [block, Nat.zero_mul, Nat.zero_add]
  rfl

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortFieldEquiv
section
/-!
# Identifying distributed sort transcripts with physical send fields

The chronological list of layer checks uses a dependent product of field
assignments. This product indexes exactly the sorting send fields allocated
by the physical layout, once at each cross-site layer and site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {h d : ℕ} {α : Type*}

def bundle : (ss : List (Stage (h+d))) →
    (∀ s ∈ ss, Sends h d s α) → Fields h d α ss
  | [], _ => PUnit.unit
  | s :: ss, f => (f s (List.mem_cons_self ..),
      bundle ss (fun t ht ↦ f t (List.mem_cons_of_mem _ ht)))

def lookup : (ss : List (Stage (h+d))) → Fields h d α ss →
    (∀ s ∈ ss, Sends h d s α)
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | s :: ss, fields, t, ht =>
    if he : s = t then he ▸ fields.1
    else lookup ss fields.2 t ((List.mem_cons.mp ht).resolve_left (Ne.symm he))

theorem lookup_bundle (ss : List (Stage (h+d)))
    (f : ∀ s ∈ ss, Sends h d s α) : lookup ss (bundle ss f) = f := by
  induction ss with
  | nil => funext s hs; exact False.elim (List.not_mem_nil hs)
  | cons s ss ih =>
    funext t ht
    by_cases he : s = t
    · subst t; simp [lookup, bundle]
    · simp only [lookup, bundle, dite_eq_right he]
      rw [ih]

theorem bundle_lookup (ss : List (Stage (h+d))) (hn : ss.Nodup)
    (fields : Fields h d α ss) : bundle ss (lookup ss fields) = fields := by
  induction ss with
  | nil => cases fields; rfl
  | cons s ss ih =>
    have hs := List.nodup_cons.mp hn
    rcases fields with ⟨f, fs⟩
    apply Prod.ext
    · simp [bundle, lookup]
    · change bundle ss (fun t ht ↦ lookup (s :: ss) (f, fs) t _) = fs
      have he : (fun t ht ↦ lookup (s :: ss) (f, fs) t (List.mem_cons_of_mem s ht)) =
          lookup ss fs := by
        funext t ht
        have hne : s ≠ t := fun e ↦ hs.1 (e ▸ ht)
        simp [lookup, hne]
      rw [he, ih hs.2]

/-- A duplicate-free schedule stores its indexed fields once each. -/
def fieldsOfStages (ss : List (Stage (h+d))) (hn : ss.Nodup) :
    (∀ s ∈ ss, Sends h d s α) ≃ Fields h d α ss where
  toFun := bundle ss
  invFun := lookup ss
  left_inv := lookup_bundle ss
  right_inv := bundle_lookup ss hn

/-- Reindex the sorting fields by their physical layer and source site. -/
def physicalIndex (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃ (∀ s : Stage (h+d), Sends h d s α) where
  toFun fields s hc := fields ((crossStageEquiv h d).symm ⟨s, hc⟩)
  invFun fields l := fields ((crossStageEquiv h d) l).val ((crossStageEquiv h d) l).property
  left_inv fields := by funext l; simp
  right_inv fields := by
    funext s hc
    exact congrArg (fun z : {s : Stage (h+d) // h ≤ s.stride} ↦ fields z.val z.property)
      ((crossStageEquiv h d).apply_symm_apply ⟨s, hc⟩)

def restrictIndex (ss : List (Stage (h+d))) (hall : ∀ s, s ∈ ss) :
    (∀ s : Stage (h+d), Sends h d s α) ≃ (∀ s ∈ ss, Sends h d s α) where
  toFun f s _ := f s
  invFun f s := f s (hall s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection with the send blocks allocated in the paper's equation (10.1). -/
def physicalFieldsEquiv (h d : ℕ) (α : Type*) :
    (RAMLayout.Layer d → Fin (2 ^ d) → Wires h α) ≃
      Fields h d α (phases (h+d) (h+d) le_rfl) :=
  (physicalIndex h d α).trans ((restrictIndex _ mem_fullPhases).trans
    (fieldsOfStages _ (phases_nodup le_rfl)))

/-- Every physical sorting send slot is constrained by the local validator.
For any initial record array exactly one physical send assignment passes. -/
theorem existsUnique_physicalFields [LinearOrder α] (h d : ℕ) (x : ℕ → α) :
    ∃! send : RAMLayout.Layer d → Fin (2 ^ d) → Wires h α, ∀ v,
      checks v _ (physicalFieldsEquiv h d α send) (block h v.val x) := by
  let e := physicalFieldsEquiv h d α
  let ss := phases (h+d) (h+d) le_rfl
  refine ⟨e.symm (actual ss x), ?_, ?_⟩
  · change ∀ v, checks v ss (e (e.symm (actual ss x))) (block h v.val x)
    rw [e.apply_symm_apply]
    exact checks_actual ss x
  · intro send hc
    apply e.injective
    rw [e.apply_symm_apply]
    exact fields_eq_actual ss _ x hc

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCostLayout
section
/-!
# Loop bounds and word addresses for replaying a sorting stage

The validator enumerates the public phase and stride counters. It computes
each partner by a shift and xor, and computes the start of an incident
record field using a triangular layer number and a linear bit offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

@[simp] theorem length_strides {b a : ℕ} (ha : a ≤ b) (k : ℕ) (hk : k ≤ a) :
    (strides b a ha k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [strides, ih]

/-- Exactly this many comparator layers are visited, regardless of the data. -/
@[simp] theorem length_phases {b : ℕ} (a : ℕ) (ha : a ≤ b) :
    (phases b a ha).length = (a + 1).choose 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.length_append, ih, length_strides,
      Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right, Nat.add_comm]

/-- A straight-line calculation of addresses and routing flags. Input
registers and public constants are available before this calculation. -/
inductive IndexExpr
  | arg (x : ℕ)
  | add (a b : IndexExpr)
  | sub (a b : IndexExpr)
  | mul (a b : IndexExpr)
  | div (a b : IndexExpr)
  | mod (a b : IndexExpr)
  | xor (a b : IndexExpr)
  | shl (a b : IndexExpr)
  | shr (a b : IndexExpr)

/-- Evaluate a sorting address or routing expression using natural-number arithmetic, shifts,
and exclusive-or. -/
def IndexExpr.eval : IndexExpr → ℕ
  | .arg x => x
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .div a b => a.eval / b.eval
  | .mod a b => a.eval % b.eval
  | .xor a b => a.eval ^^^ b.eval
  | .shl a b => a.eval <<< b.eval
  | .shr a b => a.eval >>> b.eval

/-- Count one operation for every binary node of the routing expression, treating its given
arguments as available registers. -/
def IndexExpr.work : IndexExpr → ℕ
  | .arg _ => 0
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .xor a b | .shl a b | .shr a b =>
      a.work + b.work + 1

/-- Arithmetic expressions for the current index, its comparator partner,
and the direction bit of the phase. -/
def wireIndex (h site off : ℕ) : IndexExpr := .add (.shl (.arg site) (.arg h)) (.arg off)
/-- Comparator partner index obtained by toggling bit j of the global wire index formed from
the site and offset. -/
def wirePartner (h site off j : ℕ) : IndexExpr := .xor (wireIndex h site off) (.shl (.arg 1) (.arg j))
/-- Extract bit a of the global wire index to determine ascending or descending order in phase
a. -/
def directionBit (h site off a : ℕ) : IndexExpr :=
  .mod (.shr (wireIndex h site off) (.arg a)) (.arg 2)

@[simp] theorem wireIndex_eval (h site off : ℕ) :
    (wireIndex h site off).eval = site * 2 ^ h + off := by
  simp [wireIndex, IndexExpr.eval, Nat.shiftLeft_eq]

@[simp] theorem wirePartner_eval (h site off j : ℕ) :
    (wirePartner h site off j).eval = partner j (site * 2 ^ h + off) := by
  simp [wirePartner, IndexExpr.eval, Nat.shiftLeft_eq, partner]

@[simp] theorem directionBit_eval (h site off a : ℕ) :
    decide ((directionBit h site off a).eval = 0) = phaseDirection a (site * 2 ^ h + off) := by
  simp [directionBit, IndexExpr.eval, Nat.shiftRight_eq_div_pow, phaseDirection]

/-- Linear bit address of the first bit of a single five-word record. The
two direction fields at each cross layer immediately follow the two
eight-word successor fields. -/
def fieldStart (h w a j dir off : ℕ) : IndexExpr :=
  let p := IndexExpr.sub (.sub (.arg a) (.arg h)) (.arg 1)
  let step := IndexExpr.sub (.sub (.arg a) (.arg j)) (.arg 1)
  let ord := IndexExpr.add (.div (.mul p (.add p (.arg 1))) (.arg 2)) step
  let width := IndexExpr.mul (.mul (.shl (.arg 1) (.arg h)) (.arg 5)) (.arg w)
  .add (.add (.mul (.arg 16) (.arg w)) (.mul (.add (.mul ord (.arg 2)) (.arg dir)) width))
    (.mul (.mul (.arg off) (.arg 5)) (.arg w))

theorem fieldStart_eval (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).eval =
      16 * w + ((((a-h-1) * ((a-h-1)+1) / 2 + (a-j-1)) * 2 + dir) *
        (2 ^ h * 5 * w)) + off * 5 * w := by
  simp [fieldStart, IndexExpr.eval, Nat.shiftLeft_eq]

/-- The straight-line address is the address in the allocation of equation
(10.1), including the offset of an individual bit inside its record. -/
theorem fieldStart_physical {h d H w : ℕ} (hw : 2 ^ h = 4 * H)
    (s : Stage (h+d)) (hc : h ≤ s.stride) (dir : Fin 2) (off : Fin (2 ^ h))
    (bit : Fin (5 * w)) :
    (fieldStart h w s.phase s.stride dir.val off.val).eval + bit.val =
      (RAMLayout.offset d H w (.inr (((crossStageEquiv h d).symm ⟨s, hc⟩), dir,
        ⟨off.val * 5 * w + bit.val, by
          have hoff : (off.val + 1) ≤ 4 * H := hw ▸ off.isLt
          have hb := Nat.mul_le_mul_right (5 * w) hoff
          have hbit := bit.isLt
          simp only [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc] at hb
          unfold RAMLayout.blockBits
          omega⟩))).val := by
  rw [fieldStart_eval, RAMLayout.offset_sort]
  simp only [crossStageEquiv, Equiv.coe_fn_symm_mk, RAMLayout.Layer.ordinal, RAMLayout.layerCount,
    Nat.choose_two_right, Nat.add_sub_cancel, RAMLayout.blockBits, hw]
  rw [Nat.mul_comm (s.phase - h - 1 + 1) (s.phase - h - 1)]
  ring

/-- Two address comparisons after computing all three expressions, even
when the current index is recomputed for each use. -/
theorem wireAddress_work (h site off j a : ℕ) :
    (wireIndex h site off).work + (wirePartner h site off j).work +
      (directionBit h site off a).work + 2 = 12 := rfl

@[simp] theorem fieldStart_work (h w a j dir off : ℕ) :
    (fieldStart h w a j dir off).work = 21 := rfl

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.PrimedInputRAMAddresses
section
/-!
# Computing the scratch read from a raw incident bit position

The pair counter in Section 11 enumerates input bits by position. A local
offset in the sorting region determines an exchange number and a direction.
At most `d` triangular-prefix comparisons recover the site's XOR mask.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PrimedInputRAM

open RAMLayout RAMSort

def triangular (k : ℕ) : IndexExpr :=
  .div (.mul (.arg k) (.add (.arg k) (.arg 1))) (.arg 2)

private theorem triangular_eq (k : ℕ) : (triangular k).eval = layerCount k := by
  simp only [triangular, IndexExpr.eval, layerCount, Nat.choose_two_right]
  rw [Nat.add_sub_cancel, Nat.mul_comm k]

/-- Look for the phase containing the given exchange ordinal. Each iteration
evaluates a triangular prefix and compares it with the ordinal. In the
identified phase two subtractions give the XOR bit. -/
def layerBitLoop : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k + 1, i =>
    let prefixSize := triangular k
    if i < prefixSize.eval then
      let r := layerBitLoop k i
      (r.1, r.2 + prefixSize.work + 1)
    else (k - (i - prefixSize.eval), prefixSize.work + 3)

theorem layerBitLoop_spec {d : ℕ} (i : Fin (layerCount d)) :
    (layerBitLoop d i.val).1 = (layerAt d i).siteBit := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    by_cases h : i.val < layerCount d
    · simpa [layerBitLoop, triangular_eq, layerAt, h, Layer.siteBit] using ih ⟨i.val, h⟩
    · simp [layerBitLoop, triangular_eq, layerAt, h, Layer.siteBit]

theorem layerBitLoop_ordinal {d : ℕ} (l : Layer d) :
    (layerBitLoop d l.ordinal.val).1 = l.siteBit := by
  rw [layerBitLoop_spec]
  exact congrArg Layer.siteBit ((layerEquiv d).left_inv l)

theorem layerBitLoop_work (d i : ℕ) : (layerBitLoop d i).2 ≤ 6 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [layerBitLoop]
    split <;> simp only [triangular, IndexExpr.work] <;> omega

def sortWidth (H w : ℕ) : IndexExpr :=
  .mul (.mul (.mul (.arg 4) (.arg H)) (.arg 5)) (.arg w)

def chunkIndex (H w k : ℕ) : IndexExpr :=
  .div (.sub (.arg k) (.mul (.arg 16) (.arg w))) (sortWidth H w)

/-- Compute a source row and offset from the public site and local position.
The work counter charges arithmetic and comparisons. The final read, when
there is one, is a separate single external probe. -/
def rawSource (d H w v k : ℕ) : Option (ℕ × ℕ) × ℕ :=
  let first := IndexExpr.mul (.arg 8) (.arg w)
  let base := IndexExpr.mul (.arg 16) (.arg w)
  let sites := IndexExpr.shl (.arg 1) (.arg d)
  if k < first.eval then
    (if v + 1 < sites.eval then some (v, k) else none, first.work + sites.work + 3)
  else if k < base.eval then
    (if 0 < v then some (v - 1, k - first.eval) else none, first.work + base.work + 5)
  else
    let q := chunkIndex H w k
    let side := IndexExpr.mod q (.arg 2)
    let comparisons := first.work + base.work + side.work + 3
    if side.eval = 0 then (some (v, k), comparisons)
    else
      let ordinal := IndexExpr.div q (.arg 2)
      let bit := layerBitLoop d ordinal.eval
      let sender := IndexExpr.xor (.arg v) (.shl (.arg 1) (.arg bit.1))
      let sendOffset := IndexExpr.sub (.arg k) (sortWidth H w)
      (some (sender.eval, sendOffset.eval), comparisons + ordinal.work + bit.2 + sender.work + sendOffset.work)

private theorem sortWidth_eval (H w : ℕ) : (sortWidth H w).eval = blockBits H w := rfl

private theorem chunkIndex_offset {d H w : ℕ} (l : Layer d) (dir : Fin 2) (j : Fin (blockBits H w)) :
    (chunkIndex H w (offset d H w (.inr (l, dir, j))).val).eval = 2 * l.ordinal.val + dir.val := by
  have hp : 0 < blockBits H w := Nat.zero_lt_of_lt j.isLt
  rw [offset_sort]
  simp only [chunkIndex, IndexExpr.eval, sortWidth_eval]
  have h : 16 * w + l.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val - 16 * w =
      blockBits H w * (2 * l.ordinal.val + dir.val) + j.val := by
    rw [show 16 * w + l.ordinal.val * (2 * blockBits H w) + dir.val * blockBits H w + j.val =
      16 * w + (blockBits H w * (2 * l.ordinal.val + dir.val) + j.val) by ring, Nat.add_sub_cancel_left]
  rw [h, Nat.mul_add_div hp, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- At every actual incident port the linear-address algorithm gives the
same source as the typed endpoint calculation, including both end clamps. -/
theorem rawSource_offset {d H w : ℕ} (v : Fin (2 ^ d)) (p : Slot d H w) :
    (rawSource d H w v.val (offset d H w p).val).1 =
      (sourcePort (v, p)).map (fun y ↦ (y.1.val, (offset d H w y.2).val)) := by
  rcases p with ⟨dir, j⟩ | ⟨l, dir, j⟩
  · fin_cases dir
    · have hj := j.isLt
      by_cases hv : v.val + 1 < 2 ^ d <;>
        simp [rawSource, offset_successor, IndexExpr.eval, Nat.shiftLeft_eq, sourcePort, hj, hv]
    · have hj := j.isLt
      have h₁ : ¬ 8 * w + j.val < 8 * w := by omega
      have h₂ : 8 * w + j.val < 16 * w := by omega
      by_cases hv : 0 < v.val <;>
        simp [rawSource, offset_successor, IndexExpr.eval, h₁, h₂, sourcePort, hv]
  · let k := (offset d H w (.inr (l, dir, j))).val
    have hk := offset_sort l dir j (d := d)
    change k = _ at hk
    have h₁ : ¬ k < 8 * w := by omega
    have h₂ : ¬ k < 16 * w := by omega
    have hq : (chunkIndex H w k).eval = 2 * l.ordinal.val + dir.val := chunkIndex_offset l dir j
    change (rawSource d H w v.val k).1 = _
    by_cases hd : dir = 0
    · subst dir
      change (chunkIndex H w k).eval = 2 * l.ordinal.val + 0 at hq
      simp [rawSource, IndexExpr.eval, h₁, h₂, hq, sourcePort]
      rfl
    · have hdir : dir = 1 := by
        apply Fin.ext
        have hn : dir.val ≠ 0 := fun h ↦ hd (Fin.ext h)
        have := dir.isLt
        change dir.val = 1
        omega
      subst dir
      change (chunkIndex H w k).eval = 2 * l.ordinal.val + 1 at hq
      have hdiv : (2 * l.ordinal.val + 1) / 2 = l.ordinal.val := by omega
      have hmod : (2 * l.ordinal.val + 1) % 2 = 1 := by omega
      have hsend : k - blockBits H w = (offset d H w (.inr (l, 0, j))).val := by
        rw [offset_sort]
        simp at hk ⊢
        omega
      simp [rawSource, IndexExpr.eval, h₁, h₂, hq, hmod, hdiv, layerBitLoop_ordinal,
        Nat.shiftLeft_eq, sortWidth_eval, sourcePort, hsend, Layer.partner, partner]

/-- Correctness for an enumerated linear input position, without an input
slot supplied by the caller. -/
theorem rawSource_at {d H w : ℕ} (v : Fin (2 ^ d)) (k : Fin (width d H w)) :
    (rawSource d H w v.val k.val).1 =
      (sourcePort (v, (offset d H w).symm k)).map (fun y ↦ (y.1.val, (offset d H w y.2).val)) := by
  simpa only [Equiv.apply_symm_apply] using rawSource_offset v ((offset d H w).symm k)

/-- The enumerator makes a binary choice precisely when this source lookup
returns the input position itself. -/
theorem rawSource_eq_self_iff {d H w : ℕ} (v : Fin (2 ^ d)) (k : Fin (width d H w)) :
    (rawSource d H w v.val k.val).1 = some (v.val, k.val) ↔
      designated (v, (offset d H w).symm k) = true := by
  let x : Endpoint d H w := (v, (offset d H w).symm k)
  rw [rawSource_at, ← sourcePort_eq_self_iff]
  change (sourcePort x).map _ = some _ ↔ sourcePort x = some x
  cases hs : sourcePort x with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro he
      apply Prod.ext
      · exact Fin.ext (congrArg Prod.fst he)
      · apply (offset d H w).injective
        change offset d H w y.2 = offset d H w ((offset d H w).symm k)
        rw [Equiv.apply_symm_apply]
        exact Fin.ext (congrArg Prod.snd he)
    · rintro rfl
      simp [x]

/-- A raw offset lookup uses at most a linear number of word operations in
the site-address width, irrespective of any scratch or message value. -/
theorem rawSource_work (d H w v k : ℕ) : (rawSource d H w v k).2 ≤ 6 * d + 32 := by
  have hb := layerBitLoop_work d ((chunkIndex H w k).eval / 2)
  by_cases h₁ : k < 8 * w
  · simp only [rawSource, IndexExpr.eval, h₁, ite_true, IndexExpr.work]
    omega
  by_cases h₂ : k < 16 * w
  · simp only [rawSource, IndexExpr.eval, h₁, ite_false, h₂, ite_true, IndexExpr.work]
    omega
  by_cases h₃ : (chunkIndex H w k).eval % 2 = 0
  · simp only [rawSource, IndexExpr.eval, h₁, h₂, ite_false, h₃, ite_true]
    change 12 ≤ _
    omega
  · simp only [rawSource, IndexExpr.eval, h₁, h₂, h₃, ite_false]
    change 12 + 7 + (layerBitLoop d ((chunkIndex H w k).eval / 2)).2 + 2 + 4 ≤ _
    omega

end PrimedInputRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.QueryProgram
section


/-!
# Finite control for a binary query program

A read addresses one of the fixed payload bits and branches to another
control state. The clock counts payload queries. Halting consumes no query.
-/

namespace OAI
namespace Computability
namespace VPVNP

/-- One binary query action, either a Boolean halt or a payload-bit read with low and high
successor states. -/
inductive QueryStep (k : Nat) (Q : Type*) where
  | halt (accept : Bool)
  | read (i : Fin k) (low high : Q)

/-- A binary query program on `k` payload bits, specified by its initial state and the action
at each state. -/
structure QueryProgram (k : Nat) (Q : Type*) where
  /-- State from which execution of the query program begins. -/
  start : Q
  /-- Action prescribed at each query state, including the addressed bit and the two successors
  for a read. -/
  step : Q → QueryStep k Q

/-- Evaluate from a given state, spending one unit of fuel per bit read and rejecting a read
attempted at zero fuel. -/
def QueryProgram.eval {k : Nat} {Q : Type*} (p : QueryProgram k Q) (x : Fin k → Bool) :
    Nat → Q → Bool
  | 0, q =>
    match p.step q with
    | .halt b => b
    | .read _ _ _ => false
  | fuel + 1, q =>
    match p.step q with
    | .halt b => b
    | .read i low high => p.eval x fuel (if x i then high else low)

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMExecution
section


/-!
# Bounded executions of burst RAM calls

The genuine interpreter follows a supplied sequence of binary choices and
answers external reads from memory. A processor in Lemma 10.1 instead guesses
each answer. The two executions agree exactly when all reads in its local
transcript have their prescribed values. Binary choices are retained even when
their two continuations coincide.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

/-- A width-`w` RAM word, represented by a natural number strictly below `2^w`. -/
abbrev Word (w : ℕ) := Fin (2 ^ w)
/-- External RAM storing a width-`w` word at each natural-number address. -/
abbrev Memory (w : ℕ) := ℕ → Word w

/-- A small step in a call. `finish none` accepts and `finish (some s)`
returns the persistent state for the next call. -/
inductive CallAction (w : ℕ) (C : Type*)
  | localStep (next : C)
  | branch (next : Bool → C)
  | read (address : Word w) (next : Word w → C)
  | write (address value : Word w) (next : C)
  | finish (result : Option (Word w))
  | reject

/-- A burst-RAM call program with a private configuration type, an initializer from the
persistent word and a one-step instruction function. -/
structure Program (w : ℕ) (C : Type*) where
  /-- Private state is recreated from the persistent word on every call. -/
  start : Word w → C
  /-- Select the next call action from the current private configuration. -/
  step : C → CallAction w C

/-- A recorded private tick, binary branch choice, external read or external write. Both kinds
of probe carry the address and word value. -/
inductive Event (w : ℕ)
  | tick
  | choice (bit : Bool)
  | read (address value : Word w)
  | write (address value : Word w)
  deriving DecidableEq

/-- A single call's ordered event trace and its optional persistent word for the next call. -/
structure Report (w : ℕ) where
  /-- Chronological sequence of private ticks, branch choices and external probes during the
  call. -/
  events : List (Event w)
  /-- Persistent word returned to start another call, or `none` when the machine accepts and
  stops. -/
  result : Option (Word w)
  deriving DecidableEq

variable {w : ℕ} {C : Type*}

/-- Add an earlier event to the front of a call report. -/
def Report.prepend (e : Event w) (r : Report w) : Report w := ⟨e :: r.events, r.result⟩

/-- Set the addressed external word to the supplied value and preserve all other addresses. -/
def writeMemory (m : Memory w) (a v : Word w) : Memory w :=
  fun i => if i = a.val then v else m i

/-- Apply one event to external memory, storing the supplied value on a write and preserving
memory for every other event. -/
def update (m : Memory w) : Event w → Memory w
  | .write a v => writeMemory m a v
  | _ => m

/-- External memory after applying the writes in a chronological list of events. -/
def after (m : Memory w) (events : List (Event w)) : Memory w := events.foldl update m

/-- Every reported read equals the external word at its address after all preceding writes in
the trace. -/
def Correct (m : Memory w) (events : List (Event w)) : Prop :=
  match events with
  | [] => True
  | .read a v :: es => v = m a.val ∧ Correct m es
  | e :: es => Correct (update m e) es

/-- Extract the binary branch outcomes in order from a call's event trace. -/
def choiceBits : List (Event w) → List Bool
  | [] => []
  | .choice b :: es => b :: choiceBits es
  | _ :: es => choiceBits es

/-- Native execution. Unused choice bits, a rejecting halt, and exhausted
instruction fuel all reject. The exact-use convention gives a unique encoding
of each branch path. -/
def execute (P : Program w C) : ℕ → C → Memory w → List Bool → Option (Report w)
  | 0, _, _, _ => none
  | f + 1, c, m, bits =>
    match P.step c with
    | .localStep c' => (execute P f c' m bits).map (Report.prepend .tick)
    | .branch next =>
      match bits with
      | [] => none
      | b :: bs => (execute P f (next b) m bs).map (Report.prepend (.choice b))
    | .read a next =>
      (execute P f (next (m a.val)) m bits).map (Report.prepend (.read a (m a.val)))
    | .write a v c' =>
      (execute P f c' (writeMemory m a v) bits).map (Report.prepend (.write a v))
    | .finish r => if bits = [] then some ⟨[], r⟩ else none
    | .reject => none

/-- Local call execution. Each external read guesses an arbitrary word. -/
inductive Guessed (P : Program w C) : ℕ → C → List (Event w) → Option (Word w) → Prop
  | done {f c r} (h : P.step c = .finish r) : Guessed P (f + 1) c [] r
  | step {f c c' es r} (h : P.step c = .localStep c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.tick :: es) r
  | branch {f c next b es r} (h : P.step c = .branch next) (tail : Guessed P f (next b) es r) :
      Guessed P (f + 1) c (.choice b :: es) r
  | read {f c a next v es r} (h : P.step c = .read a next) (tail : Guessed P f (next v) es r) :
      Guessed P (f + 1) c (.read a v :: es) r
  | write {f c a v c' es r} (h : P.step c = .write a v c') (tail : Guessed P f c' es r) :
      Guessed P (f + 1) c (.write a v :: es) r

theorem Guessed.to_execute {P : Program w C} {f c es r} (h : Guessed P f c es r)
    {m : Memory w} (hm : Correct m es) :
    execute P f c m (choiceBits es) = some ⟨es, r⟩ := by
  induction h generalizing m with
  | done h => simp [execute, h, choiceBits]
  | step h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | branch h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩
  | read h _ ih =>
    obtain ⟨rfl, hc⟩ := hm
    simp [execute, h, choiceBits, ih hc, Report.prepend]
  | write h _ ih =>
    simp only [execute, h, choiceBits, Option.map_eq_some_iff]
    exact ⟨_, ih hm, rfl⟩

theorem execute_spec {P : Program w C} {f c m bits} {r : Report w}
    (h : execute P f c m bits = some r) :
    Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  induction f generalizing c m bits r with
  | zero => simp [execute] at h
  | succ f ih =>
    cases hs : P.step c with
    | reject => simp [execute, hs] at h
    | finish result =>
      by_cases hb : bits = []
      · subst bits
        simp [execute, hs] at h
        subst r
        exact ⟨.done hs, trivial, rfl⟩
      · simp [execute, hs, hb] at h
    | localStep next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.step hs hg, hm, hb⟩
    | branch next =>
      cases bits with
      | nil => simp [execute, hs] at h
      | cons b bits =>
        simp only [execute, hs, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨hg, hm, hb⟩ := ih ht
        exact ⟨.branch hs hg, hm, congrArg (b :: ·) hb⟩
    | read a next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.read hs hg, ⟨rfl, hm⟩, hb⟩
    | write a v next =>
      simp only [execute, hs, Option.map_eq_some_iff] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨hg, hm, hb⟩ := ih ht
      exact ⟨.write hs hg, hm, hb⟩

/-- Correct read guesses leave one transcript per path of binary choices. -/
theorem execute_iff {P : Program w C} {f c m bits} {r : Report w} :
    execute P f c m bits = some r ↔
      Guessed P f c r.events r.result ∧ Correct m r.events ∧ choiceBits r.events = bits := by
  refine ⟨execute_spec, ?_⟩
  rintro ⟨hg, hm, rfl⟩
  exact hg.to_execute hm

theorem Guessed.length_lt {P : Program w C} {f c es r} (h : Guessed P f c es r) :
    es.length < f := by
  induction h <;> simp_all

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.UniversalMachine
section


/-!
# The coefficient machine of “VP and VNP differ over every field”, §1.1

We fix two two-way tapes over the alphabet blank, zero, one (codes 0, 1, 2). States 0 and 1
halt with rejection and acceptance. The running states start at 2. Every transition writes
one symbol on each tape, moves each head by at most one cell and enters its target state.

The prefix is the table's bit length in unary (`1^k 0`) followed by exactly `k` bits. Inside
that table each natural-number field is also unary. The empty table has no running states and
starts in the accepting state. Otherwise the first field is the number of running states minus
one. The remaining fields give all nine rows for each running state, ordered by state, first
head and second head. Each row is a branch count (0, 1 or 2) followed by that many records.
A record lists target, first symbol, first move, second symbol, second move. Moves 0, 1 and 2
mean stay, left and right. All fields are literal. Both tapes start with the head at cell 0,
and the first tape carries the complete input, including the program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

/-- The tape alphabet encodes blank, binary zero and binary one as 0, 1 and 2. -/
abbrev Symbol := Fin 3
/-- A finite binary input, including its literal program prefix. -/
abbrev Word := List Bool

/-- `target = 0` rejects, `target = 1` accepts, and `target = 2 + i` enters running state `i`. -/
structure Instruction (extra : ℕ) where
  /-- The state entered after the writes and head movements. -/
  target : Fin (extra + 2)
  /-- Symbol written under the first head. -/
  firstSymbol : Symbol
  /-- First-head movement, in the order stay, left, right. -/
  firstMove : Fin 3
  /-- Symbol written under the second head. -/
  secondSymbol : Symbol
  /-- Second-head movement, in the order stay, left, right. -/
  secondMove : Fin 3

/-- Each branch occupies its own slot, even if two transitions are identical. -/
inductive Branches (extra : ℕ)
  | stop
  | one (a : Instruction extra)
  | two (a b : Instruction extra)

/-- A finite nondeterministic table with a row for each running state and symbol pair. -/
structure Program where
  /-- Number of states besides the two halting states. -/
  extra : ℕ
  /-- Transition lists ordered by state, first-head symbol, then second-head symbol. -/
  rows : List (Branches extra)
  rows_length : rows.length = extra * 9

/-- The state and both head-centered tapes at one instant of a computation. -/
structure Config (extra : ℕ) where
  /-- The current running or halting state. -/
  state : Fin (extra + 2)
  /-- The tape that initially holds the input word. -/
  firstTape : Turing.Tape Symbol
  /-- The initially blank work tape. -/
  secondTape : Turing.Tape Symbol

/-- The empty table is the machine that starts already halted in acceptance. -/
def emptyProgram : Program := ⟨0, [], rfl⟩

/-- Start at the first running state with the complete input on the first tape.
The empty table starts in the accepting state. -/
def initial (p : Program) (input : Word) : Config p.extra where
  state := if h : p.extra = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩
  firstTape := Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1)
  secondTape := Turing.Tape.mk₁ []

/-- Look up the transition slots for the current running state and the two scanned symbols. -/
def branches (p : Program) (c : Config p.extra) : Branches p.extra :=
  p.rows[(c.state.val - 2) * 9 + c.firstTape.head.val * 3 + c.secondTape.head.val]?.getD .stop

/-- Write at the head and then carry out its specified movement. -/
def updateTape (t : Turing.Tape Symbol) (write : Symbol) (move : Fin 3) :=
  let t' := t.write write
  match move.val with
  | 0 => t'
  | 1 => t'.move .left
  | _ => t'.move .right

/-- Apply one chosen transition to both tapes and enter its target state. -/
def advance {extra : ℕ} (c : Config extra) (a : Instruction extra) : Config extra where
  state := a.target
  firstTape := updateTape c.firstTape a.firstSymbol a.firstMove
  secondTape := updateTape c.secondTape a.secondSymbol a.secondMove

/-- Accepting leaves within `fuel` transitions of the encoded machine, including time zero. -/
def paths (p : Program) : ℕ → Config p.extra → ℕ
  | 0, c => if c.state.val = 1 then 1 else 0
  | fuel + 1, c =>
    if c.state.val = 1 then 1 else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p fuel (advance c a)
      | .two a b => paths p fuel (advance c a) + paths p fuel (advance c b)

theorem paths_accept (p : Program) (c : Config p.extra) (hc : c.state.val = 1) (fuel : ℕ) :
    paths p fuel c = 1 := by cases fuel <;> simp [paths, hc]

theorem paths_reject (p : Program) (c : Config p.extra) (hc : c.state.val = 0) (fuel : ℕ) :
    paths p fuel c = 0 := by cases fuel <;> simp [paths, hc]

/-- The unary field for a number, including the terminating zero. -/
def unary (k : ℕ) : Word := List.replicate k true ++ [false]

def readUnary : Word → Option (ℕ × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (fun (k, rest) => (k + 1, rest)) <$> readUnary xs

private theorem readUnary_append (k : ℕ) (xs : Word) :
    readUnary (unary k ++ xs) = some (k, xs) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fun (j, rest) => (j + 1, rest)) <$> readUnary (unary k ++ xs) = _
    rw [ih]
    rfl

/-- Read all unary fields in the table. A last field with no terminator fails. -/
def readFields : Word → Option (List ℕ)
  | [] => some []
  | false :: xs => (0 :: ·) <$> readFields xs
  | true :: xs => do
    let k :: rest ← readFields xs | none
    return (k + 1) :: rest

def checkFin (m k : ℕ) : Option (Fin m) :=
  if h : k < m then some ⟨k, h⟩ else none

def readInstruction (extra : ℕ) : List ℕ → Option (Instruction extra × List ℕ)
  | q :: x :: u :: y :: v :: rest => do
    let target ← checkFin (extra + 2) q
    let firstSymbol ← checkFin 3 x
    let firstMove ← checkFin 3 u
    let secondSymbol ← checkFin 3 y
    let secondMove ← checkFin 3 v
    return (⟨target, firstSymbol, firstMove, secondSymbol, secondMove⟩, rest)
  | _ => none

def readBranch (extra : ℕ) : List ℕ → Option (Branches extra × List ℕ)
  | 0 :: xs => some (.stop, xs)
  | 1 :: xs => do
    let (a, rest) ← readInstruction extra xs
    return (.one a, rest)
  | 2 :: xs => do
    let (a, rest) ← readInstruction extra xs
    let (b, tail) ← readInstruction extra rest
    return (.two a b, tail)
  | _ => none

def readRows (extra : ℕ) : ℕ → List ℕ → Option (List (Branches extra) × List ℕ)
  | 0, xs => some ([], xs)
  | count + 1, xs => do
    let (b, rest) ← readBranch extra xs
    let (bs, tail) ← readRows extra count rest
    return (b :: bs, tail)

def decodeTable (table : Word) : Option Program := do
  match ← readFields table with
  | [] => return emptyProgram
  | k :: xs =>
    let extra := k + 1
    let (rows, []) ← readRows extra (extra * 9) xs | none
    if h : rows.length = extra * 9 then return ⟨extra, rows, h⟩ else none

/-- Decode just the program prefix. The payload is unrestricted. -/
def decode (input : Word) : Option Program := do
  let (len, rest) ← readUnary input
  if len ≤ rest.length then decodeTable (rest.take len) else none

/-- The five integer fields that encode a single instruction. -/
def instructionFields {extra : ℕ} (a : Instruction extra) : List ℕ :=
  [a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove]

/-- Encode the number of branches followed by their instructions in slot order. -/
def branchFields {extra : ℕ} : Branches extra → List ℕ
  | .stop => [0]
  | .one a => 1 :: instructionFields a
  | .two a b => 2 :: (instructionFields a ++ instructionFields b)

/-- Serialize the table with no implicit rows or unbounded instructions. -/
def tableBits (p : Program) : Word :=
  if p.extra = 0 then [] else ((p.extra - 1) :: p.rows.flatMap branchFields).flatMap unary

/-- A literal prefix, independent of the subsequent payload. -/
def programPrefix (p : Program) : Word := unary (tableBits p).length ++ tableBits p

private theorem readFields_unary (k : ℕ) (xs : Word) :
    readFields (unary k ++ xs) = (k :: ·) <$> readFields xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (do
      let j :: rest ← readFields (unary k ++ xs) | none
      return (j + 1) :: rest) = _
    rw [ih]
    cases readFields xs <;> rfl

private theorem readFields_encode (xs : List ℕ) : readFields (xs.flatMap unary) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, readFields_unary, ih]

private theorem readInstruction_encode {extra : ℕ} (a : Instruction extra) (xs : List ℕ) :
    readInstruction extra (instructionFields a ++ xs) = some (a, xs) := by
  cases a
  simp [instructionFields, readInstruction, checkFin]

private theorem readBranch_encode {extra : ℕ} (b : Branches extra) (xs : List ℕ) :
    readBranch extra (branchFields b ++ xs) = some (b, xs) := by
  cases b <;> simp [branchFields, readBranch, List.append_assoc, readInstruction_encode]

private theorem readRows_encode {extra : ℕ} (bs : List (Branches extra)) (xs : List ℕ) :
    readRows extra bs.length (bs.flatMap branchFields ++ xs) = some (bs, xs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatMap_cons, List.append_assoc, readRows, readBranch_encode, ih]

private theorem decodeTable_encode (p : Program) : decodeTable (tableBits p) = some p := by
  rcases p with ⟨extra, rows, hrows⟩
  cases extra with
  | zero =>
    have : rows = [] := List.length_eq_zero_iff.mp (by simpa using hrows)
    subst rows
    rfl
  | succ k =>
    have h := readRows_encode rows []
    simp only [List.append_nil, hrows] at h
    simp [tableBits, decodeTable, readFields_unary, readFields_encode, h, hrows]

/-- Decoding the self-delimiting prefix recovers the exact machine, on every payload. -/
theorem decode_programPrefix (p : Program) (payload : Word) :
    decode (programPrefix p ++ payload) = some p := by
  simp [decode, programPrefix, List.append_assoc, readUnary_append, decodeTable_encode]

theorem decode_false_cons (payload : Word) : decode (false :: payload) = some emptyProgram := by
  simp [decode, readUnary, decodeTable, readFields]

end UniversalMachine

section

open UniversalMachine

/-- The exponent `K_*` from §1.1. -/
def clockExponent : ℕ := 10 ^ 9

/-- The integer coefficient `U_n(x)` of equation (1.1), prior to casting to a field. -/
def acceptingCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  let input := List.ofFn x
  match decode input with
  | none => 0
  | some p => paths p (n ^ clockExponent) (initial p input)

theorem acceptingCount_of_malformed {n : ℕ} (x : Fin n → Bool) (h : decode (List.ofFn x) = none) :
    acceptingCount x = 0 := by simp [acceptingCount, h]

theorem acceptingCount_allFalse {n : ℕ} (hn : 0 < n) :
    acceptingCount (fun _ : Fin n => false) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [acceptingCount, List.ofFn_succ, decode_false_cons]
  apply paths_accept
  rfl

end

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0019x3
section


-- SOURCE OAI.Computability.VPVNP.Normalization
section
/-!
# Additivity under subparty normalization

The direct-sum expansion on a subset of parties in Lemma 2.3 of *VP and VNP
differ over every field* has `m + 1` binomial groups. Bounding each group by
the whole expansion and the whole expansion by the sum of group values
suffices to recover exact additivity after normalizing by the diagonal
exponent.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The number of binomial groups has exponential growth rate one. -/
private theorem tendsto_binomialGroupCount_root :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have lim := (tendsto_rpow_div_mul_add 1 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (1 : ℝ) tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, one_mul, add_neg_cancel_right, one_div] using lim

/-- A factor `m + 1` in a comparison of all powers disappears in the growth rate. -/
private theorem le_of_binomialGroupCount_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, 0 < m → x ^ m ≤ ((m : ℝ) + 1) * y ^ m) : x ≤ y := by
  have lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (n : ℝ)⁻¹ * y) atTop (𝓝 y) := by
    simpa only [one_mul] using tendsto_binomialGroupCount_root.mul_const y
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have := Real.rpow_le_rpow (pow_nonneg hx m) (h m hm) (show 0 ≤ (m : ℝ)⁻¹ by positivity)
  simpa only [Real.mul_rpow (show 0 ≤ (m : ℝ) + 1 by positivity) (pow_nonneg hy m),
    Real.pow_rpow_inv_natCast hx hm.ne', Real.pow_rpow_inv_natCast hy hm.ne'] using this

/-- Lemma 2.3's binomial-group bounds imply additivity of the normalized
value. `h` is the positive exponent of the embedded local diagonal, `a` and
`b` are the normalized values of two tensors, and `z` is the normalized
value of their direct sum. -/
theorem normalizedAdditivity_of_binomialBounds {a b z h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (hh : 0 < h)
    (group_le : ∀ m j : ℕ, 0 < m → j ≤ m →
      (a ^ j * b ^ (m - j) * m.choose j) ^ h ≤ (z ^ m) ^ h)
    (expansion_le : ∀ m : ℕ, 0 < m → (z ^ m) ^ h ≤
      ∑ j ∈ Finset.range (m + 1), (a ^ j * b ^ (m - j) * m.choose j) ^ h) :
    z = a + b := by
  let A (m j : ℕ) := a ^ j * b ^ (m - j) * m.choose j
  have hA (m j : ℕ) : 0 ≤ A m j := by dsimp [A]; positivity
  have sumA (m : ℕ) : ∑ j ∈ Finset.range (m + 1), A m j = (a + b)^m := (add_pow a b m).symm
  have constSum (m : ℕ) (c : ℝ) :
      ∑ _j ∈ Finset.range (m + 1), c = ((m : ℝ) + 1) * c := by simp
  apply le_antisymm
  · apply (Real.rpow_le_rpow_iff hz (add_nonneg ha hb) hh).mp
    apply le_of_binomialGroupCount_pow_le (Real.rpow_nonneg hz _)
      (Real.rpow_nonneg (add_nonneg ha hb) _)
    intro m hm
    calc
      (z ^ h) ^ m = (z ^ m) ^ h := by
        rw [← Real.rpow_natCast_mul hz, mul_comm (m : ℝ), Real.rpow_mul_natCast hz]
      _ ≤ ∑ j ∈ Finset.range (m + 1), A m j ^ h := expansion_le m hm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ((a + b)^m) ^ h := by
        apply Finset.sum_le_sum
        intro j hj
        apply Real.rpow_le_rpow (hA m j) _ hh.le
        rw [← sumA m]
        exact Finset.single_le_sum (fun k _ ↦ hA m k) hj
      _ = ((m : ℝ) + 1) * ((a + b) ^ h) ^ m := by
        rw [constSum, ← Real.rpow_natCast_mul (add_nonneg ha hb), mul_comm (m : ℝ),
          Real.rpow_mul_natCast (add_nonneg ha hb)]
  · apply le_of_binomialGroupCount_pow_le (add_nonneg ha hb) hz
    intro m hm
    rw [← sumA, ← constSum]
    apply Finset.sum_le_sum
    intro j hj
    exact (Real.rpow_le_rpow_iff (hA m j) (pow_nonneg hz _) hh).mp
      (group_le m j hm (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem subadditive_sum_le {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {ι : Type*} (s : Finset ι) (t : ι → S) :
    f (∑ i ∈ s, t i) ≤ ∑ i ∈ s, f (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The numerical bounds of Lemma 2.3 follow from the semiring binomial
expansion. The embedded tensor value is multiplicative, subadditive on
direct sums, and monotone under projection onto either direct summand. -/
theorem normalized_multiplicative_value_add {S : Type*} [CommSemiring S] (f : S →*₀ ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsummand : ∀ x y, f x ≤ f (x + y))
    (hadd : ∀ x y, f (x + y) ≤ f x + f y) {h : ℝ} (hh : 0 < h)
    (hdiag : ∀ n : ℕ, f n = (n : ℝ) ^ h) (x y : S) :
    f (x + y) ^ h⁻¹ = f x ^ h⁻¹ + f y ^ h⁻¹ := by
  let term (m j : ℕ) := x ^ j * y ^ (m - j) * m.choose j
  have hx := hf x
  have hy := hf y
  have groupValue (m j : ℕ) :
      ((f x ^ h⁻¹) ^ j * (f y ^ h⁻¹) ^ (m - j) * m.choose j) ^ h = f (term m j) := by
    dsimp only [term]
    rw [map_mul, map_mul, map_pow, map_pow, hdiag]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _),
      ← Real.rpow_mul (hf x), ← Real.rpow_mul (hf y)]
    have cancel (n : ℕ) : h⁻¹ * ((n : ℝ) * h) = n := by field_simp
    rw [cancel, cancel, Real.rpow_natCast, Real.rpow_natCast]
  have totalValue (m : ℕ) : ((f (x + y) ^ h⁻¹) ^ m) ^ h = f ((x + y) ^ m) := by
    rw [map_pow, ← Real.rpow_natCast_mul (Real.rpow_nonneg (hf _) _), ← Real.rpow_mul (hf _),
      show h⁻¹ * ((m : ℝ) * h) = m by field_simp, Real.rpow_natCast]
  apply normalizedAdditivity_of_binomialBounds (Real.rpow_nonneg (hf x) _)
    (Real.rpow_nonneg (hf y) _) (Real.rpow_nonneg (hf _) _) hh
  · intro m j _ hj
    rw [groupValue, totalValue, add_pow]
    change f (term m j) ≤ f (∑ i ∈ Finset.range (m + 1), term m i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
    exact hsummand _ _
  · intro m _
    simp only [groupValue, totalValue, add_pow]
    exact subadditive_sum_le f hadd _ _

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExtensionAmplification
section
/-!
# Finite amplification for exact spectral extension

In Theorem 2.4 of *VP and VNP differ over every field*, a uniform multiplicative
discrepancy on a finite list of generators is amplified by doubling or removing
one exponent of a balanced product. Positive integer coefficients make the
resulting variants dominate the balanced product at every competing spectral
point, while their total target value is less than half its scaled target.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

/-- Either double or remove one exponent of the balanced product. -/
def amplificationExponent {ι : Type*} [DecidableEq ι] (e : ℕ) (j : ι × Bool) (i : ι) : ℕ :=
  if i = j.1 then (if j.2 then 2 * e else 0) else e

private noncomputable def variantFactor {ι : Type*} (e : ℕ) (j : ι × Bool) (f : ι → ℝ) : ℝ :=
  if j.2 then f j.1 ^ e else (f j.1 ^ e)⁻¹

private theorem variantFactor_pos {ι : Type*} (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : 0 < variantFactor e j f := by
  dsimp [variantFactor]
  split
  · exact pow_pos (hf _) _
  · exact inv_pos.mpr (pow_pos (hf _) _)

private theorem variantProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ℕ) (j : ι × Bool)
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    (∏ i, f i ^ amplificationExponent e j i) = (∏ i, f i ^ e) * variantFactor e j f := by
  calc
    _ = ∏ i, f i ^ e * (if i = j.1 then variantFactor e j f else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j.1
      · subst i
        cases hj : j.2 <;> simp [amplificationExponent, variantFactor, hj, two_mul, pow_add,
          (hf j.1).ne']
      · simp [amplificationExponent, hi]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

private theorem variantFactor_gap {ι : Type*} (f v : ι → ℝ)
    (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) (e : ℕ) (B : ℝ) (he : B < (1 + δ) ^ e)
    (i : ι) (hi : 1 + δ ≤ v i / f i ∨ 1 + δ ≤ f i / v i) :
    ∃ j : ι × Bool, B * variantFactor e j f < variantFactor e j v := by
  rcases hi with hi | hi
  · refine ⟨(i, true), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos (hf i) e)).mp h
  · refine ⟨(i, false), ?_⟩
    have h := he.trans_le (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + δ) hi e)
    rw [div_pow] at h
    change B * (f i ^ e)⁻¹ < (v i ^ e)⁻¹
    rw [← div_eq_mul_inv, div_lt_iff₀ (pow_pos (hf i) e), inv_mul_eq_div]
    exact h

/-- Integer amplification multiplicities with a common scale for finitely many positive weights. -/
theorem amplificationWeights {J : Type*} [Fintype J] (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (t : ℝ) (ht : 0 < t) :
    ∃ L : ℕ, ∃ c : J → ℕ, 0 < L ∧ (∀ j, 0 < c j) ∧
      ∀ j, (L : ℝ) * t < (c j : ℝ) * a j ∧ (c j : ℝ) * a j < (L : ℝ) * (2 * t) := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ j, a j) / t)
  have hsum : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => (ha j).le
  have hLpos : 0 < (L : ℝ) := (div_nonneg hsum ht.le).trans_lt hL
  have hscale : ∑ j, a j < (L : ℝ) * t := (div_lt_iff₀ ht).mp hL
  refine ⟨L, fun j => ⌊(L : ℝ) * t / a j⌋₊ + 1, by exact_mod_cast hLpos,
    fun j => Nat.succ_pos _, fun j => ?_⟩
  push_cast
  have hj : a j < (L : ℝ) * t :=
    (Finset.single_le_sum (fun k _ => (ha k).le) (Finset.mem_univ j)).trans_lt hscale
  constructor
  · exact (div_lt_iff₀ (ha j)).mp (Nat.lt_floor_add_one _)
  · have hfloor := Nat.floor_le (div_nonneg (mul_nonneg hLpos.le ht.le) (ha j).le)
    have hprod := (le_div_iff₀ (ha j)).mp hfloor
    linarith

/-- A single balanced monomial and positive integer multiples of its variants
separate the target profile from every profile with a uniform multiplicative gap. -/
theorem finiteProfileAmplification {ι H : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (f : ι → ℝ) (v : H → ι → ℝ) (hf : ∀ i, 0 < f i) (hv : ∀ h i, 0 < v h i)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ h, ∃ i, 1 + δ ≤ v h i / f i ∨ 1 + δ ≤ f i / v h i) :
    ∃ e L : ℕ, ∃ c : ι × Bool → ℕ, 0 < e ∧ 0 < L ∧ (∀ j, 0 < c j) ∧
      (∀ h, ∃ j, (L : ℝ) * (∏ i, v h i ^ e) <
        (c j : ℝ) * (∏ i, v h i ^ amplificationExponent e j i)) ∧
      (∑ j, (c j : ℝ) * (∏ i, f i ^ amplificationExponent e j i)) <
        (L : ℝ) * (∏ i, f i ^ e) / 2 := by
  let B : ℝ := 8 * Fintype.card ι
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hs : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hBpos : 0 < B := by linarith
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (by linarith : 1 < 1 + δ)
  have hep : 0 < e := Nat.pos_of_ne_zero fun h => by
    subst e
    exact (not_lt_of_ge hB) (by simpa using he)
  obtain ⟨L, c, hL, hc, hscale⟩ := amplificationWeights (fun j : ι × Bool => variantFactor e j f)
    (fun j => variantFactor_pos e j f hf) B⁻¹ (inv_pos.mpr hBpos)
  refine ⟨e, L, c, hep, hL, hc, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hgap h
    obtain ⟨j, hj⟩ := variantFactor_gap f (v h) hf δ hδ e B he i hi
    refine ⟨j, ?_⟩
    have hcj : (0 : ℝ) < c j := by exact_mod_cast hc j
    have hfactor : (L : ℝ) < (c j : ℝ) * variantFactor e j (v h) :=
      calc
        (L : ℝ) = ((L : ℝ) * B⁻¹) * B := by simp [hBpos.ne']
        _ < ((c j : ℝ) * variantFactor e j f) * B := mul_lt_mul_of_pos_right (hscale j).1 hBpos
        _ = (c j : ℝ) * (B * variantFactor e j f) := by ring
        _ < _ := mul_lt_mul_of_pos_left hj hcj
    rw [variantProduct e j (v h) (hv h), mul_left_comm (c j : ℝ)]
    simpa only [mul_comm (L : ℝ)] using
      mul_lt_mul_of_pos_left hfactor (Finset.prod_pos fun i _ => pow_pos (hv h i) e)
  · have hsum : (∑ j, (c j : ℝ) * variantFactor e j f) < (L : ℝ) / 2 := calc
      _ < ∑ _j : ι × Bool, (L : ℝ) * (2 * B⁻¹) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => (hscale j).2
      _ = (L : ℝ) / 2 := by
        simp [Fintype.card_prod, B, nsmul_eq_mul]
        field_simp
        norm_num
    calc
      _ = (∑ j, (c j : ℝ) * variantFactor e j f) * (∏ i, f i ^ e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [variantProduct e j f hf]
        ring
      _ < ((L : ℝ) / 2) * (∏ i, f i ^ e) :=
        mul_lt_mul_of_pos_right hsum (Finset.prod_pos fun i _ => pow_pos (hf i) e)
      _ = _ := by ring

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.StarGrowth
section
/-!
# Growth of contractions of a powered star

Section 2.3 of *VP and VNP differ over every field* computes the exponential
rate of the supremum of the values of contractions at a new party. A tensor
with local widths indexed by `h` fits into `u*m` copies of the width profile
exactly `u*m/h` times, using natural-number division.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Spectral

open Filter Topology

/-- The fraction of the power occupied by copies of a fixed witness has the
limit used in the star construction. -/
private theorem packedCopyRatio_tendsto (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ ((u * m / h : ℕ) : ℝ) / m) atTop (𝓝 ((u : ℝ) / h)) := by
  have lim := (tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ (u : ℝ) / h by positivity)).comp tendsto_natCast_atTop_atTop
  apply lim.congr
  intro m
  change (⌊(u : ℝ) / h * m⌋₊ : ℝ) / m = _
  rw [div_mul_eq_mul_div, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- Taking roots in the value of a single packed witness. -/
private theorem packedStarRoot_tendsto {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u h : ℕ) :
    Tendsto (fun m : ℕ ↦ (a ^ m * b ^ (u*m/h)) ^ (m⁻¹ : ℝ)) atTop
      (𝓝 (a * b ^ ((u : ℝ) / h))) := by
  have lim := ((Real.continuousAt_const_rpow hb.ne').tendsto.comp
    (packedCopyRatio_tendsto u h)).const_mul a
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  change a * b ^ (((u * m / h : ℕ) : ℝ) / m) = _
  rw [Real.mul_rpow (pow_nonneg ha m) (pow_nonneg hb.le _),
    Real.pow_rpow_inv_natCast ha hm.ne', ← Real.rpow_natCast b (u*m/h),
    ← Real.rpow_mul hb.le, div_eq_mul_inv]

/-- In the star case of Theorem 2.4, `I` indexes the pairs of a positive
width parameter and a nonzero old tensor of that width. `g` is the supremum
of their normalized log values, `a` is the old factor's value, and `C m` is
the supremum of the contracted values of the monomial's `m`-th power.
The packing and contraction inequalities imply the claimed root limit, even
for zero star multiplicity. -/
theorem starContractionRoot_tendsto {I : Type*} [Nonempty I] (height : I → ℕ)
    (value : I → ℝ) (u : ℕ) {a g : ℝ} (C : ℕ → ℝ)
    (ha : 0 ≤ a) (hv : ∀ i, 0 < value i)
    (hg : IsLUB (Set.range (fun i ↦ Real.logb 2 (value i) / height i)) g)
    (pack : ∀ i m, 0 < m → a ^ m * value i ^ (u * m / height i) ≤ C m)
    (bound : ∀ m, 0 < m → C m ≤ (a * (2 : ℝ) ^ ((u : ℝ) * g)) ^ m) :
    Tendsto (fun m : ℕ ↦ C m ^ (m⁻¹ : ℝ)) atTop (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) := by
  obtain ⟨r, _, _, hr, hmem⟩ := hg.exists_seq_monotone_tendsto (Set.range_nonempty _)
  have htarget : Tendsto (fun n : ℕ ↦ a * (2 : ℝ) ^ ((u : ℝ) * r n)) atTop
      (𝓝 (a * (2 : ℝ) ^ ((u : ℝ) * g))) :=
    ((Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp
      (hr.const_mul (u : ℝ))).const_mul a
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨n, hn⟩ := (htarget.eventually (lt_mem_nhds hx)).exists
    obtain ⟨i, hi⟩ := hmem n
    change x < a * (2 : ℝ) ^ ((u : ℝ) * r n) at hn
    rw [← hi, show (u : ℝ) * (Real.logb 2 (value i) / height i) =
      Real.logb 2 (value i) * ((u : ℝ) / height i) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (hv i)] at hn
    filter_upwards [(packedStarRoot_tendsto ha (hv i) u (height i)).eventually (lt_mem_nhds hn),
      eventually_gt_atTop (0 : ℕ)] with m hx hm
    exact hx.trans_le (Real.rpow_le_rpow (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _))
      (pack i m hm) (by positivity))
  · intro x hx
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have i := Classical.choice ‹Nonempty I›
    have hc : 0 ≤ C m := (mul_nonneg (pow_nonneg ha _) (pow_nonneg (hv i).le _)).trans
      (pack i m hm)
    have h := Real.rpow_le_rpow hc (bound m hm) (show 0 ≤ (m⁻¹ : ℝ) by positivity)
    rw [Real.pow_rpow_inv_natCast (mul_nonneg ha (by positivity)) hm.ne'] at h
    exact h.trans_lt hx

/-- A positive contraction supremum admits a contraction strictly above half its value. -/
theorem exists_gt_half_of_isLUB {S : Set ℝ} {c : ℝ} (h : IsLUB S c) (hc : 0 < c) :
    ∃ d ∈ S, c / 2 < d ∧ d ≤ c :=
  h.exists_between (by linarith)

/-- Any fixed multiplicative loss disappears after taking the `m`-th root. It is
sufficient for the power estimate to hold on an unbounded set of integers. -/
theorem limit_le_of_half_power_bound {C : ℕ → ℝ} {L B K f : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 < K)
    (hC : ∀ᶠ m in atTop, 0 ≤ C m)
    (hlim : Tendsto (fun m : ℕ ↦ C m ^ (m : ℝ)⁻¹) atTop (𝓝 f))
    (hbound : ∃ᶠ m in atTop, L ^ m * (C m / 2) ≤ K * B ^ m) : L * f ≤ B := by
  have hrec : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2K : 0 < 2 * K := by positivity
  have hscale : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using tendsto_const_nhds.rpow hrec (Or.inl h2K.ne')
  have hright : Tendsto (fun m : ℕ ↦ (2 * K) ^ (m : ℝ)⁻¹ * B) atTop (𝓝 B) := by
    simpa only [one_mul] using hscale.mul_const B
  apply le_of_tendsto_of_tendsto_of_frequently (hlim.const_mul L) hright
  apply (hbound.and_eventually (hC.and (eventually_gt_atTop (0 : ℕ)))).mono
  rintro m ⟨hm, hCm, hpos⟩
  have hprod : L ^ m * C m ≤ (2 * K) * B ^ m := by linarith
  have hroot := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hL m) hCm) hprod
    (inv_nonneg.mpr (Nat.cast_nonneg m : 0 ≤ (m : ℝ)))
  simpa only [Real.mul_rpow (pow_nonneg hL m) hCm,
    Real.mul_rpow h2K.le (pow_nonneg hB m), Real.pow_rpow_inv_natCast hL hpos.ne',
    Real.pow_rpow_inv_natCast hB hpos.ne'] using hroot

end Spectral

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifGrid
section
/-!
# Rational width grids for a fixed wire motif

In Theorem 6.1 of *VP and VNP differ over every field*, the spectral distances
on the demand and supply edges obey a weighted quadratic inequality. The
width grids below work simultaneously for every distance pattern satisfying
that inequality. All entries have one common denominator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifGrid

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Width norm for edges with positive masses `p`. -/
noncomputable def widthNorm (p x : I → ℝ) : ℝ := √(∑ i, x i ^ 2 / p i)

/-- Squared distance in the dual weighted norm. -/
noncomputable def distanceEnergy (p d : I → ℝ) : ℝ := ∑ i, p i * d i ^ 2

/-- Logarithmic spectral value of a collection of wires. -/
noncomputable def wireValue (x d : I → ℝ) : ℝ := ∑ i, x i * d i

/-- Weighted Cauchy–Schwarz for the primal width norm and dual distance norm. -/
theorem wireValue_le (p x d : I → ℝ) (hp : ∀ i, 0 < p i) :
    wireValue x d ≤ widthNorm p x * √(distanceEnergy p d) := by
  have hroot (i : I) : 0 < √(p i) := Real.sqrt_pos.mpr (hp i)
  have cross (i : I) : x i / √(p i) * (√(p i) * d i) = x i * d i := by
    field_simp [(hroot i).ne']
  have left (i : I) : (x i / √(p i)) ^ 2 = x i ^ 2 / p i := by
    rw [div_pow, Real.sq_sqrt (hp i).le]
  have right (i : I) : (√(p i) * d i) ^ 2 = p i * d i ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  simpa only [wireValue, widthNorm, distanceEnergy, cross, left, right] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ x i / √(p i)) (fun i ↦ √(p i) * d i)

/-- Squaring the width norm recovers its weighted energy. -/
theorem norm_sq (p x : I → ℝ) (hp : ∀ i, 0 < p i) :
    widthNorm p x ^ 2 = ∑ i, x i ^ 2 / p i :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hp i).le)

/-- A single edge contributes at most the full width norm. -/
theorem coordinate_le (p x : I → ℝ) (hp : ∀ i, 0 < p i) (i : I) :
    x i ≤ √(p i) * widthNorm p x := by
  have h := Finset.single_le_sum (f := fun j ↦ x j ^ 2 / p j)
    (fun j _ ↦ div_nonneg (sq_nonneg _) (hp j).le) (Finset.mem_univ i)
  rw [← norm_sq _ _ hp] at h
  have hle := (div_le_iff₀ (hp i)).mp h
  have hsq : (√(p i) * widthNorm p x) ^ 2 = p i * widthNorm p x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hp i).le]
  by_contra! hlt
  have hpos : 0 ≤ √(p i) * widthNorm p x := mul_nonneg (Real.sqrt_nonneg (p i)) (Real.sqrt_nonneg _)
  nlinarith only [hsq, hle, mul_self_lt_mul_self hpos hlt]

private theorem wireValue_mono (x y d : I → ℝ) (hxy : ∀ i, x i ≤ y i)
    (hd : ∀ i, 0 ≤ d i) : wireValue x d ≤ wireValue y d :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hxy i) (hd i)

/-- The width norm is monotone on nonnegative widths. -/
theorem norm_mono (p x y : I → ℝ) (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : widthNorm p x ≤ widthNorm p y :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (hx i) (hxy i) _) (hp i).le)

private theorem add_error_value (x d : I → ℝ) (ε : ℝ) :
    wireValue (fun i ↦ x i + ε) d = wireValue x d + ε * wireValue (fun _ ↦ 1) d := by
  simp [wireValue, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

/-- Coordinatewise upward rounding by at most `ε` increases the norm by at most
`ε` times the width norm of the all-ones vector. -/
theorem widthNorm_round_le (p x z : I → ℝ) (hp : ∀ i, 0 < p i) {ε : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ i, 0 ≤ z i) (hxz : ∀ i, z i ≤ x i + ε) :
    widthNorm p z ≤ widthNorm p x + ε * widthNorm p (fun _ ↦ 1) := by
  let d := fun i ↦ z i / p i
  have hd i : 0 ≤ d i := div_nonneg (hz i) (hp i).le
  have henergy : √(distanceEnergy p d) = widthNorm p z := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    field_simp [(hp i).ne']
  have hval : wireValue z d = widthNorm p z ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d]
    ring
  have hr := wireValue_mono z (fun i ↦ x i + ε) d hxz hd
  rw [hval, add_error_value] at hr
  have hx := wireValue_le p x d hp
  have h1 := wireValue_le p (fun _ ↦ 1) d hp
  rw [henergy] at hx h1
  by_cases hzero : widthNorm p z = 0
  · rw [hzero]
    exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _))
  · have hpos : 0 < widthNorm p z := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
    apply (le_of_mul_le_mul_right _ hpos)
    nlinarith only [hr, hx, mul_le_mul_of_nonneg_left h1 hε]

/-- One finite box of vectors on a common rational mesh. -/
private noncomputable def boxGrid (B : ℕ) (K : I → ℝ) : Finset (I → ℚ) := by
  classical
  exact Finset.univ.image (fun f : (i : I) → Fin (⌈(B : ℝ) * K i⌉₊ + 1) ↦
    fun i ↦ (f i).val / (B : ℚ))

private theorem zero_mem_boxGrid (B : ℕ) (K : I → ℝ) : (fun _ ↦ 0) ∈ boxGrid B K := by
  classical
  refine Finset.mem_image.mpr ⟨fun _ ↦ 0, Finset.mem_univ _, ?_⟩
  ext i
  simp

private theorem boxGrid_nonneg {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∀ i, 0 ≤ r i := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  intro i
  dsimp
  positivity

private theorem boxGrid_integral {B : ℕ} {K : I → ℝ} {r : I → ℚ} (hr : r ∈ boxGrid B K) :
    ∃ k : I → ℕ, ∀ i, r i = (k i : ℚ) / B := by
  classical
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨fun i ↦ (f i).val, fun _ ↦ rfl⟩

private theorem round_box {B : ℕ} (hB : (0 : ℝ) < B) (K x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hK : ∀ i, x i ≤ K i) :
    ∃ u ∈ boxGrid B K, ∃ l ∈ boxGrid B K, ∀ i,
      (x i ≤ (u i : ℝ) ∧ (u i : ℝ) ≤ x i + 1 / B) ∧
      ((l i : ℝ) ≤ x i ∧ x i ≤ (l i : ℝ) + 1 / B) := by
  classical
  let k := fun i ↦ (B : ℝ) * x i
  have hcap i : ⌈k i⌉₊ ≤ ⌈(B : ℝ) * K i⌉₊ := Nat.ceil_mono (mul_le_mul_of_nonneg_left (hK i) hB.le)
  let u := fun i ↦ (⟨⌈k i⌉₊, Nat.lt_succ_of_le (hcap i)⟩ : Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  let l := fun i ↦ (⟨⌊k i⌋₊, Nat.lt_succ_of_le ((Nat.floor_le_ceil _).trans (hcap i))⟩ :
    Fin (⌈(B : ℝ) * K i⌉₊ + 1))
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ u),
    _, Finset.mem_image_of_mem _ (Finset.mem_univ l), ?_⟩
  intro i
  have hk : 0 ≤ k i := mul_nonneg hB.le (hx i)
  simp only [u, l, Rat.cast_div, Rat.cast_natCast, ← add_div]
  constructor
  · constructor
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.le_ceil (k i))
    · apply (div_le_iff₀ hB).mpr
      have := Nat.ceil_lt_add_one hk
      dsimp [k] at this ⊢
      rw [add_mul, div_mul_cancel₀ _ hB.ne']
      linarith
  · constructor
    · exact (div_le_iff₀ hB).mpr (by simpa [k, mul_comm] using Nat.floor_le hk)
    · exact (le_div_iff₀ hB).mpr (by simpa [k, mul_comm] using (Nat.lt_floor_add_one (k i)).le)

/-- Optimal supply widths at dual distances `d`. -/
private noncomputable def maximizer (q d : I → ℝ) (R : ℝ) : I → ℝ :=
  fun i ↦ (R / √(distanceEnergy q d)) * (q i * d i)

private theorem maximizer_value (q d : I → ℝ) (R : ℝ) (hE : 0 < distanceEnergy q d) :
    wireValue (maximizer q d R) d = R * √(distanceEnergy q d) := by
  have he := Real.sq_sqrt hE.le
  have hs := (Real.sqrt_pos.mpr hE).ne'
  calc
    _ = R / √(distanceEnergy q d) * distanceEnergy q d := by
      unfold wireValue maximizer distanceEnergy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = R / √(distanceEnergy q d) * (√(distanceEnergy q d)) ^ 2 := by rw [he]
    _ = _ := by field_simp [hs]

private theorem maximizer_norm (q d : I → ℝ) (hq : ∀ i, 0 < q i) {R : ℝ} (hR : 0 ≤ R)
    (hE : 0 < distanceEnergy q d) : widthNorm q (maximizer q d R) = R := by
  have hsq : widthNorm q (maximizer q d R) ^ 2 = R ^ 2 := by
    rw [norm_sq _ _ hq]
    calc
      _ = (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d := by
        rw [show (R / √(distanceEnergy q d)) ^ 2 * distanceEnergy q d =
          ∑ i, (R / √(distanceEnergy q d)) ^ 2 * (q i * d i ^ 2) by
            unfold distanceEnergy; rw [Finset.mul_sum]]
        apply Finset.sum_congr rfl
        intro i _
        unfold maximizer
        rw [mul_pow, mul_pow]
        field_simp [(hq i).ne']
      _ = _ := by rw [div_pow, Real.sq_sqrt hE.le, div_mul_cancel₀ _ hE.ne']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
  · exact heq
  · have hnorm : 0 ≤ widthNorm q (maximizer q d R) := Real.sqrt_nonneg _
    linarith

/-- Cast a rational width vector into the real weighted space. -/
def realWidths (z : I → ℚ) : I → ℝ := fun i ↦ z i

private theorem zero_norm (m : I → ℝ) : widthNorm m (realWidths (fun _ ↦ 0)) = 0 :=
  by simp [realWidths, widthNorm]

variable {D S : Type*} [Fintype D] [Fintype S]

/-- The two finite grids, their common denominator, and their approximation and
comparison properties. The supply witness may depend on the spectral point. -/
structure StrictGrids (p : D → ℝ) (q : S → ℝ) (H R : ℝ) where
  /-- Positive integer giving the common mesh size through its reciprocal on both rational
  grids. -/
  denominator : ℕ
  denominator_pos : 0 < denominator
  /-- Finite rational demand-width vectors that cover every nonnegative demand of weighted norm
  at most one by coordinatewise rounding up. -/
  demands : Finset (D → ℚ)
  /-- Finite rational supply-width vectors of weighted norm at most the supply radius, among
  which strict domination is witnessed. -/
  supplies : Finset (S → ℚ)
  zero_mem_demands : (fun _ ↦ 0) ∈ demands
  zero_mem_supplies : (fun _ ↦ 0) ∈ supplies
  demand_integral : ∀ z ∈ demands, ∃ k : D → ℕ, ∀ i, z i = (k i : ℚ) / denominator
  supply_integral : ∀ w ∈ supplies, ∃ k : S → ℕ, ∀ i, w i = (k i : ℚ) / denominator
  slack : (1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)) * √H +
    (1 / denominator : ℝ) * widthNorm q (fun _ ↦ 1) < R
  demand_norm : ∀ z ∈ demands, widthNorm p (realWidths z) ≤
    1 + (1 / denominator : ℝ) * widthNorm p (fun _ ↦ 1)
  supply_norm : ∀ w ∈ supplies, widthNorm q (realWidths w) ≤ R
  cover : ∀ x : D → ℝ, (∀ i, 0 ≤ x i) → widthNorm p x ≤ 1 →
    ∃ z ∈ demands, ∀ i, x i ≤ z i ∧ (z i : ℝ) ≤ x i + 1 / denominator
  strict : ∀ z ∈ demands, ∀ (d : D → ℝ) (e : S → ℝ), (∀ i, 0 ≤ e i) →
    0 < distanceEnergy q e → distanceEnergy p d ≤ H * distanceEnergy q e →
    ∃ w ∈ supplies, wireValue (realWidths z) d < wireValue (realWidths w) e

/-- Uniform finite rational approximation in the first part of Theorem 6.1.
The grid is independent of the demand widths and of the spectral point. -/
theorem exists_strict_grids (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {H R : ℝ} (hH : 0 ≤ H) (hR : √H < R) : Nonempty (StrictGrids p q H R) := by
  classical
  let P := widthNorm p (fun _ ↦ 1)
  let Q := widthNorm q (fun _ ↦ 1)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hgap : 0 < R - √H := sub_pos.mpr hR
  obtain ⟨B, hB⟩ := exists_nat_gt ((√H * P + Q) / (R - √H))
  have hpos : (0 : ℝ) < B := (div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hP) hQ)
    hgap.le).trans_lt hB
  let ε : ℝ := 1 / B
  have hε : 0 ≤ ε := div_nonneg zero_le_one hpos.le
  have hslack : (1 + ε * P) * √H + ε * Q < R := by
    have ht : (√H * P + Q) / B < R - √H := (div_lt_iff₀ hpos).mpr (by
      linarith only [(div_lt_iff₀ hgap).mp hB])
    dsimp [ε]
    rw [show (1 + 1 / (B : ℝ) * P) * √H + 1 / B * Q = √H + (√H * P + Q) / B by ring]
    linarith
  let Z := (boxGrid B (fun i ↦ √(p i))).filter fun z ↦ widthNorm p (realWidths z) ≤ 1 + ε * P
  let W := (boxGrid B (fun i ↦ √(q i) * R)).filter fun w ↦ widthNorm q (realWidths w) ≤ R
  refine ⟨⟨B, Nat.cast_pos.mp hpos, Z, W,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _, (zero_norm _).trans_le
      (add_nonneg zero_le_one (mul_nonneg hε hP))⟩,
    Finset.mem_filter.mpr ⟨zero_mem_boxGrid _ _,
      (zero_norm _).trans_le ((Real.sqrt_nonneg H).trans hR.le)⟩,
    fun _ hz ↦ boxGrid_integral (Finset.mem_filter.mp hz).1,
    fun _ hw ↦ boxGrid_integral (Finset.mem_filter.mp hw).1, hslack,
    fun _ hz ↦ (Finset.mem_filter.mp hz).2, fun _ hw ↦ (Finset.mem_filter.mp hw).2, ?_, ?_⟩⟩
  · intro x hx hnorm
    have hcap i : x i ≤ √(p i) := (coordinate_le p x hp i).trans <| by
      simpa using mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (p i))
    obtain ⟨z, hz, _, _, happrox⟩ := round_box hpos _ x hx hcap
    refine ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, fun i ↦ (happrox i).1⟩
    have hz0 i : 0 ≤ realWidths z i := Rat.cast_nonneg.mpr (boxGrid_nonneg hz i)
    exact (widthNorm_round_le p x _ hp hε hz0 (fun i ↦ (happrox i).1.2)).trans
      (add_le_add_left hnorm _)
  · intro z hz d e he hE hcomp
    let wstar := maximizer q e R
    have hR0 := (Real.sqrt_nonneg H).trans hR.le
    have hw i : 0 ≤ wstar i := mul_nonneg (div_nonneg hR0 (Real.sqrt_nonneg _))
      (mul_nonneg (hq i).le (he i))
    have hnorm : widthNorm q wstar = R := maximizer_norm q e hq hR0 hE
    have hcap i : wstar i ≤ √(q i) * R := by simpa [hnorm] using coordinate_le q wstar hq i
    obtain ⟨_, _, w, hwmem, happrox⟩ := round_box hpos _ wstar hw hcap
    have hw0 i : 0 ≤ realWidths w i := Rat.cast_nonneg.mpr (boxGrid_nonneg hwmem i)
    refine ⟨w, Finset.mem_filter.mpr ⟨hwmem, (norm_mono q _ _ hq hw0
      (fun i ↦ (happrox i).2.1)).trans hnorm.le⟩, ?_⟩
    let L := √(distanceEnergy q e)
    have hL : 0 < L := Real.sqrt_pos.mpr hE
    have hdual : √(distanceEnergy p d) ≤ √H * L := by
      rw [← Real.sqrt_mul hH]; exact Real.sqrt_le_sqrt hcomp
    have hzbound : widthNorm p (realWidths z) ≤ 1 + ε * P := (Finset.mem_filter.mp hz).2
    have hzvalue : wireValue (realWidths z) d ≤ (1 + ε * P) * (√H * L) :=
      (wireValue_le _ _ _ hp).trans (mul_le_mul hzbound hdual (Real.sqrt_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg hε hP)))
    have hwvalue := wireValue_mono wstar (fun i ↦ realWidths w i + ε) e
      (fun i ↦ (happrox i).2.2) he
    rw [add_error_value, show wireValue wstar e = R * L from maximizer_value q e R hE] at hwvalue
    have hones := wireValue_le q (fun _ ↦ 1) e hq
    change wireValue (fun _ ↦ 1) e ≤ Q * L at hones
    nlinarith only [hzvalue, hwvalue, mul_le_mul_of_nonneg_left hones hε,
      mul_lt_mul_of_pos_right hslack hL]

/-- Scaling all widths by a nonnegative factor scales their norm by that factor. -/
theorem widthNorm_scale (p x : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    widthNorm p (fun i ↦ a * x i) = a * widthNorm p x := by
  unfold widthNorm
  simp_rw [mul_pow, mul_div_assoc]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Scaling all widths scales the logarithmic wire value. -/
theorem wireValue_scale (x d : I → ℝ) (a : ℝ) :
    wireValue (fun i ↦ a * x i) d = a * wireValue x d := by
  simp [wireValue, Finset.mul_sum, mul_assoc]

namespace StrictGrids

variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ} (G : StrictGrids p q H R)

/-- Demand bit widths when the base scale is `t * G.denominator`. -/
noncomputable def demandWidths (t : ℕ) (z : G.demands) (i : D) : ℕ :=
  t * (G.demand_integral _ z.property).choose i

/-- Supply bit widths on the same base scale. -/
noncomputable def supplyWidths (t : ℕ) (w : G.supplies) (i : S) : ℕ :=
  t * (G.supply_integral _ w.property).choose i

@[simp] theorem cast_demandWidths (t : ℕ) (z : G.demands) (i : D) :
    (G.demandWidths t z i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (z.val i : ℝ) := by
  rw [(G.demand_integral _ z.property).choose_spec i]
  unfold demandWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

@[simp] theorem cast_supplyWidths (t : ℕ) (w : G.supplies) (i : S) :
    (G.supplyWidths t w i : ℝ) = ((t * G.denominator : ℕ) : ℝ) * (w.val i : ℝ) := by
  rw [(G.supply_integral _ w.property).choose_spec i]
  unfold supplyWidths
  push_cast
  field_simp [show (G.denominator : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr G.denominator_pos.ne']

/-- The finite supply list has the required integral norm bound at every multiple. -/
theorem supplyWidths_norm_le (t : ℕ) (w : G.supplies) :
    widthNorm q (fun i ↦ (G.supplyWidths t w i : ℝ)) ≤ (t * G.denominator : ℕ) * R := by
  simp_rw [cast_supplyWidths]
  rw [widthNorm_scale _ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (G.supply_norm _ w.property) (by positivity)

/-- At any positive multiple of the mesh denominator the integer widths retain
strict comparison. The supply index is chosen after the two distance patterns. -/
theorem integer_strict {t : ℕ} (ht : 0 < t) (z : G.demands) (d : D → ℝ) (e : S → ℝ)
    (he : ∀ i, 0 ≤ e i) (hE : 0 < distanceEnergy q e)
    (hcomp : distanceEnergy p d ≤ H * distanceEnergy q e) :
    ∃ w : G.supplies, wireValue (fun i ↦ (G.demandWidths t z i : ℝ)) d <
      wireValue (fun i ↦ (G.supplyWidths t w i : ℝ)) e := by
  obtain ⟨w, hw, hval⟩ := G.strict z z.property d e he hE hcomp
  refine ⟨⟨w, hw⟩, ?_⟩
  simp_rw [cast_demandWidths, cast_supplyWidths, wireValue_scale]
  exact mul_lt_mul_of_pos_left hval (Nat.cast_pos.mpr (Nat.mul_pos ht G.denominator_pos))

/-- Multiples of the common denominator can exceed any prescribed base size. -/
theorem exists_large_scale (b : ℕ) : ∃ t : ℕ, 0 < t ∧ b < t * G.denominator := by
  refine ⟨b + 1, Nat.succ_pos _, (Nat.lt_succ_self _).trans_le ?_⟩
  simpa using Nat.mul_le_mul_left (b + 1) G.denominator_pos

end StrictGrids

end MotifGrid

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.MotifWidths
section
/-!
# Selector and payload widths in a fixed motif

Theorem 6.1 of *VP and VNP differ over every field* first fixes a denominator
multiple and then a power of the base identity. This order matters because the
number of direct-sum copies can depend on the chosen multiple. Every subsequent
input uses repetitions of that single base block. Its selector overhead can
be made arbitrarily small, and its padding costs a constant in squared width.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace MotifWidths

open MotifGrid

/-- The least number of bits for a base selector, indexing a direct-sum
copy and the `h` independent choices of supply grid point. -/
def selectorBits (K n h : ℕ) : ℕ := Nat.clog 2 (K * n ^ h)

theorem selector_capacity (K n h : ℕ) : K * n ^ h ≤ 2 ^ selectorBits K n h :=
  Nat.le_pow_clog (by decide) _

private theorem selectorBits_le (K n h : ℕ) :
    selectorBits K n h ≤ Nat.clog 2 K + h * Nat.clog 2 n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, Nat.mul_comm h, pow_mul]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

/-- Arbitrarily small selector fraction, with an arbitrary dependence of the
number `K t` of direct-sum copies on the denominator multiple `t`. -/
theorem exists_selector_block (den n : ℕ) (hd : 0 < den) (K : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t h : ℕ, 0 < t ∧ 0 < h ∧
      (selectorBits (K t) n h : ℝ) / (h * (t * den) : ℝ) < δ := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (Nat.clog 2 n : ℝ) / δ)
  have ht0 : 0 < t := Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 n : ℝ) / δ).trans_lt ht)
  obtain ⟨h, hh⟩ := exists_nat_gt (2 * (Nat.clog 2 (K t) : ℝ) / δ)
  have hh0 : 0 < h :=
    Nat.cast_pos.mp ((by positivity : 0 ≤ 2 * (Nat.clog 2 (K t) : ℝ) / δ).trans_lt hh)
  let B : ℝ := t * den
  have htB : (t : ℝ) ≤ B := by
    change (t : ℝ) ≤ t * den
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hd)
  have hB1 : 1 ≤ B := (show (1 : ℝ) ≤ t by exact_mod_cast ht0).trans htB
  have hn : 2 * (Nat.clog 2 n : ℝ) < B * δ :=
    ((div_lt_iff₀ hδ).mp ht).trans_le (mul_le_mul_of_nonneg_right htB hδ.le)
  have hK := (div_lt_iff₀ hδ).mp hh
  have hs : (selectorBits (K t) n h : ℝ) ≤ (Nat.clog 2 (K t) : ℝ) + h * (Nat.clog 2 n : ℝ) :=
    by exact_mod_cast selectorBits_le (K t) n h
  have hhB : 0 < (h : ℝ) * B := mul_pos (Nat.cast_pos.mpr hh0) (zero_lt_one.trans_le hB1)
  refine ⟨t, h, ht0, hh0, (div_lt_iff₀ hhB).mpr ?_⟩
  have hK' := hK.trans_le (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg h) hδ.le) hB1)
  nlinarith only [hs, hK', mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hh0)]

/-- A single strictly positive tolerance leaves room for the selector bits
inside the prescribed squared energy coefficient. -/
theorem exists_selector_tolerance (R Q H' : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hR' : R < √H') : ∃ δ > 0, ∀ x : ℝ, 0 ≤ x → x < δ → (R + x * Q) ^ 2 < H' := by
  have hq1 : 0 < Q + 1 := by linarith only [hQ]
  refine ⟨(√H' - R) / (Q + 1), div_pos (sub_pos.mpr hR') hq1, fun x hx hxt => ?_⟩
  have hlt := (lt_div_iff₀ hq1).mp hxt
  have hsq := (sq_lt_sq₀ (add_nonneg hR (mul_nonneg hx hQ)) (Real.sqrt_nonneg H')).mpr
    (show R + x * Q < √H' by linarith only [hx, hlt])
  rwa [Real.sq_sqrt (Real.sqrt_pos.mp (hR.trans_lt hR')).le] at hsq

variable {I : Type*} [Fintype I]

/-- Triangle inequality for the aggregate payload over any finite selector list. -/
theorem widthNorm_sum_le {T : Type*} [Fintype T] (p : I → ℝ) (hp : ∀ i, 0 < p i)
    (x : T → I → ℝ) :
    widthNorm p (fun i => ∑ t, x t i) ≤ ∑ t, widthNorm p (x t) := by
  let y := fun i => ∑ t, x t i
  let d := fun i => y i / p i
  have he : √(distanceEnergy p d) = widthNorm p y := by
    unfold distanceEnergy widthNorm
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    field_simp [(hp i).ne']
  have hy : wireValue y d = widthNorm p y ^ 2 := by
    rw [norm_sq _ _ hp]
    unfold wireValue
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d]
    ring
  have hval : wireValue y d = ∑ t, wireValue (x t) d := by
    unfold wireValue y
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hn := Finset.sum_le_sum (s := Finset.univ) (fun t _ => wireValue_le p (x t) d hp)
  rw [he, ← Finset.sum_mul, ← hval, hy, sq] at hn
  rcases (Real.sqrt_nonneg (∑ i, y i ^ 2 / p i)).eq_or_lt with h0 | hpos
  · change widthNorm p y ≤ _
    rw [show widthNorm p y = 0 from h0.symm]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · exact le_of_mul_le_mul_right hn hpos

/-- Number of repetitions of a block of width scale `L`. -/
noncomputable def copies (t : ℝ) (L : ℕ) : ℕ := ⌈t / L⌉₊

theorem copies_spec {t : ℝ} (ht : 0 ≤ t) {L : ℕ} (hL : 0 < L) :
    t ≤ (copies t L : ℝ) * L ∧ (copies t L : ℝ) * L ≤ t + L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  constructor
  · exact (div_le_iff₀ hL').mp (Nat.le_ceil _)
  · have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht hL'.le)).le hL'.le
    rwa [add_mul, div_mul_cancel₀ _ hL'.ne', one_mul] at h

/-- The surplus demand bits can be fixed at both endpoints. -/
theorem copies_dominate (p : I → ℝ) (b base : I → ℕ) {L : ℕ} (hL : 0 < L)
    (z : I → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hcover : ∀ i, (b i : ℝ) ≤ widthNorm p (fun j => b j) * z i)
    (hbase : ∀ i, (base i : ℝ) = L * z i) :
    ∀ i, b i ≤ copies (widthNorm p (fun j => b j)) L * base i := by
  intro i
  have hn : 0 ≤ widthNorm p (fun j => b j) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_right (copies_spec hn hL).1 (hz i)
  exact_mod_cast (show (b i : ℝ) ≤ (copies (widthNorm p (fun j => b j)) L : ℝ) * base i by
    rw [hbase, ← mul_assoc]; exact (hcover i).trans h)

/-- Given any admitted total payload vector, add the selector bits on every
supply edge. The linear term from rounding the number of blocks is absorbed
by the strict margin in the quadratic coefficient. -/
theorem padded_energy_le (q : I → ℝ) (hq : ∀ i, 0 < q i) {L s : ℕ} (hL : 0 < L)
    {R H' : ℝ} (hR : 0 ≤ R)
    (hgap : (R + s / (L : ℝ) * widthNorm q (fun _ => 1)) ^ 2 < H') :
    ∃ C : ℝ, ∀ (t : ℝ) (v : I → ℕ), 0 ≤ t →
      widthNorm q (fun i => v i) ≤ (copies t L : ℝ) * L * R →
      widthNorm q (fun i => (v i + copies t L * s : ℕ)) ^ 2 ≤ H' * t ^ 2 + C := by
  let A := R + s / (L : ℝ) * widthNorm q (fun _ => 1)
  have hA : 0 ≤ A := add_nonneg hR (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hg : 0 < H' - A ^ 2 := sub_pos.mpr hgap
  refine ⟨H' * A ^ 2 * L ^ 2 / (H' - A ^ 2), fun t v ht hv => ?_⟩
  let u := copies t L
  let c := fun i => ((v i + u * s : ℕ) : ℝ)
  have hnorm : widthNorm q c ≤
      widthNorm q (fun i => v i) + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
    widthNorm_round_le q _ c hq (by positivity) (fun i => Nat.cast_nonneg _) (fun i => by simp [c])
  have hpad : widthNorm q c ≤ (t + L) * A := by
    calc
      _ ≤ (u : ℝ) * L * R + (u * s : ℝ) * widthNorm q (fun _ => 1) :=
        hnorm.trans (add_le_add hv le_rfl)
      _ = ((u : ℝ) * L) * A := by unfold A; field_simp [Nat.cast_ne_zero.mpr hL.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (copies_spec ht hL).2 hA
  have hpadded : 0 ≤ (t + L) * A := mul_nonneg (add_nonneg ht (Nat.cast_nonneg L)) hA
  apply ((sq_le_sq₀ (Real.sqrt_nonneg _) hpadded).mpr hpad).trans
  rw [← sub_le_iff_le_add']
  apply (le_div_iff₀ hg).mpr
  nlinarith only [sq_nonneg ((H' - A ^ 2) * t - A ^ 2 * L)]

variable {D S : Type*} [Fintype D] [Fintype S]
variable {p : D → ℝ} {q : S → ℝ} {H R : ℝ}

/-- Choosing the upper demand grid point makes the repeated integer base
widths large enough at every edge, including when all demand widths vanish. -/
theorem exists_padded_grid (G : StrictGrids p q H R) (hp : ∀ i, 0 < p i)
    (t h : ℕ) (ht : 0 < t) (hh : 0 < h) (b : D → ℕ) :
    ∃ z : G.demands, ∀ i,
      b i ≤ copies (widthNorm p (fun j => b j)) (h * (t * G.denominator)) *
        (h * G.demandWidths t z i) := by
  let N := widthNorm p (fun j => (b j : ℝ))
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  let x := fun i => N⁻¹ * (b i : ℝ)
  have hx i : 0 ≤ x i := mul_nonneg (inv_nonneg.mpr hn) (Nat.cast_nonneg _)
  have hnorm : widthNorm p x ≤ 1 := by
    rw [show x = (fun i => N⁻¹ * (b i : ℝ)) from rfl, widthNorm_scale _ _ (inv_nonneg.mpr hn)]
    change N⁻¹ * N ≤ 1
    rcases eq_or_ne N 0 with he | he <;> simp [he]
  obtain ⟨z, hz, hcover⟩ := G.cover x hx hnorm
  refine ⟨⟨z, hz⟩, copies_dominate p b _ (Nat.mul_pos hh (Nat.mul_pos ht G.denominator_pos))
    (realWidths z) (fun i => (hx i).trans (hcover i).1) ?_ ?_⟩
  · intro i
    rcases hn.eq_or_lt with hn0 | hn0
    · have h := coordinate_le p (fun j => (b j : ℝ)) hp i
      change (b i : ℝ) ≤ √(p i) * N at h
      change (b i : ℝ) ≤ N * _
      simpa [← hn0] using h
    · have h := mul_le_mul_of_nonneg_left (hcover i).1 hn
      dsimp only [x] at h
      rwa [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul] at h
  · intro i
    simp [realWidths, mul_assoc]

/-- Adding the `h` supply grid points for a base selector costs at most `hBR`. -/
theorem base_payload_bound (G : StrictGrids p q H R) (hq : ∀ i, 0 < q i)
    (t h : ℕ) (w : Fin h → G.supplies) :
    widthNorm q (fun i => ((∑ j, G.supplyWidths t (w j) i : ℕ) : ℝ)) ≤
      (h * (t * G.denominator) : ℕ) * R := by
  push_cast
  calc
    _ ≤ ∑ j, widthNorm q (fun i => (G.supplyWidths t (w j) i : ℝ)) := widthNorm_sum_le _ hq _
    _ ≤ ∑ _j : Fin h, ((t * G.denominator : ℕ) : ℝ) * R :=
      Finset.sum_le_sum fun j _ => G.supplyWidths_norm_le t (w j)
    _ = _ := by simp [mul_assoc]

/-- The number of base copies and every coordinate of every admitted outer
payload are bounded linearly in the largest input width. -/
theorem outer_indices_linear (p : D → ℝ) (q : S → ℝ) (hp : ∀ i, 0 < p i)
    (hq : ∀ i, 0 < q i) {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ (M : ℕ) (b : D → ℕ) (v : S → ℕ), (∀ i, b i ≤ M) →
      widthNorm q (fun i => v i) ≤ (copies (widthNorm p (fun i => b i)) L : ℝ) * L * R →
      (copies (widthNorm p (fun i => b i)) L : ℝ) ≤ C * (M + 1) ∧
      ∀ i, (v i : ℝ) ≤ C * (M + 1) := by
  let P := widthNorm p (fun _ => 1)
  let Q := ∑ i, √(q i)
  let C := max (P + L) (Q * R * (P + L))
  refine ⟨C, fun M b v hb hv => ?_⟩
  let N := widthNorm p (fun i => (b i : ℝ))
  let u := copies N L
  have hN : N ≤ M * P := by
    calc
      N ≤ widthNorm p (fun _ => (M : ℝ) * 1) := norm_mono p _ _ hp
        (fun i => Nat.cast_nonneg _) (fun i => by simpa using hb i)
      _ = M * P := widthNorm_scale _ _ (Nat.cast_nonneg _)
  have hp0 : 0 ≤ P := Real.sqrt_nonneg _
  have hu : (u : ℝ) * L ≤ (P + L) * (M + 1) := by
    have h := (copies_spec (show 0 ≤ N from Real.sqrt_nonneg _) hL).2
    change (u : ℝ) * L ≤ N + L at h
    nlinarith only [h, hN, hp0, mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) (Nat.cast_nonneg L)]
  constructor
  · have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact (le_mul_of_one_le_right (Nat.cast_nonneg u) h1).trans
      (hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · intro i
    have hi : √(q i) ≤ Q := Finset.single_le_sum (fun j _ => Real.sqrt_nonneg (q j))
      (Finset.mem_univ i)
    have hq0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    calc
      (v i : ℝ) ≤ √(q i) * widthNorm q (fun j => v j) := coordinate_le q (fun j => (v j : ℝ)) hq i
      _ ≤ Q * ((u : ℝ) * L * R) := mul_le_mul hi hv (Real.sqrt_nonneg _) hq0
      _ = Q * R * ((u : ℝ) * L) := by ring
      _ ≤ Q * R * ((P + L) * (M + 1)) := mul_le_mul_of_nonneg_left hu (mul_nonneg hq0 hR)
      _ ≤ C * (M + 1) := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

end MotifWidths

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.FlatteningBlockRank
section
/-!
# Rank of a block diagonal flattening

The linear map of a block diagonal matrix acts independently on the two
coordinate blocks, so its range is isomorphic to the product of their ranges.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

/-- Ranks add under direct sums of rectangular matrices over any field. -/
theorem rank_fromBlocks_zero {k m n i j : Type*} [Field k]
    [Fintype n] [Fintype j] (A : Matrix m n k) (B : Matrix i j k) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f := (Matrix.fromBlocks A 0 0 B).mulVecLin
  let g := A.mulVecLin.prodMap B.mulVecLin
  let e := LinearEquiv.sumArrowLequivProdArrow m i k k
  let d := LinearEquiv.sumArrowLequivProdArrow n j k k
  have h : e.toLinearMap.comp f = g.comp d.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inl y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
    · funext y
      change ((Matrix.fromBlocks A 0 0 B).mulVec x) (.inr y) = _
      simp [Matrix.fromBlocks_mulVec, g, d]
      rfl
  have he : f.range.map e.toLinearMap = g.range := by
    rw [← LinearMap.range_comp, h, d.range_comp]
  calc
    _ = Module.finrank k g.range := (e.ofSubmodules f.range g.range he).finrank_eq
    _ = Module.finrank k (A.mulVecLin.range × B.mulVecLin.range) := by
      rw [show g.range = A.mulVecLin.range.prod B.mulVecLin.range from LinearMap.range_prodMap _ _]
      exact (Submodule.prodEquiv _ _).finrank_eq
    _ = _ := Module.finrank_prod

end WireTensor

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.HardnessCNF
section


/-!
# Compiling a CNF test into a finite query program

The payload assigns one bit to each Boolean variable. Each occurrence of a literal
becomes one read state. A matching literal skips the rest of its clause, and an
exhausted clause goes directly to the rejecting halt.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

/-- The bit must equal the indicated polarity for this literal to hold. -/
abbrev Literal (k : ℕ) := Fin k × Bool

/-- A list of clauses over `k` Boolean variables. Each clause is a disjunction of signed
literals. -/
abbrev CNF (k : ℕ) := List (List (Literal k))

/-- Number of literal occurrences, counting repetitions within or across clauses. -/
def literalCount {k : ℕ} (φ : CNF k) : ℕ := (φ.map List.length).sum

/-- An assignment satisfies the formula when every clause contains a literal whose required bit
matches the assignment. -/
def Satisfies {k : ℕ} (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ clause ∈ φ, ∃ l ∈ clause, x l.1 = l.2

variable {k n : ℕ}

/-- The compiler reserves two halting states, then adds one state per literal. -/
def stateCount : CNF k → ℕ
  | [] => 2
  | clause :: φ => stateCount φ + clause.length

/-- The query evaluator has one control state per literal occurrence, in addition to its two
terminal states. -/
abbrev State (φ : CNF k) := Fin (stateCount φ)

theorem card_state (φ : CNF k) : Fintype.card (State φ) = 2 + literalCount φ := by
  rw [Fintype.card_fin]
  induction φ with
  | nil => rfl
  | cons c φ ih => simp [stateCount, literalCount] at ih ⊢; omega

/-- During assembly of a clause, the first matching literal jumps to `pass`
(the start of the remaining clauses), and exhaustion jumps to `reject`. -/
structure Block (k n : ℕ) extends QueryProgram k (Fin n) where
  pass : Fin n
  reject : Fin n

def liftStep : QueryStep k (Fin n) → QueryStep k (Fin (n + 1))
  | .halt b => .halt b
  | .read i lo hi => .read i lo.succ hi.succ

def push (l : Literal k) (b : Block k n) : Block k (n + 1) where
  start := 0
  pass := b.pass.succ
  reject := b.reject.succ
  step := Fin.cases
    (.read l.1 (if l.2 then b.start.succ else b.pass.succ)
      (if l.2 then b.pass.succ else b.start.succ))
    (fun q => liftStep (b.step q))

/-- Existing states keep their behavior when a new literal is prepended. -/
private theorem eval_push_succ (l : Literal k) (b : Block k n) (x : Fin k → Bool)
    (f : ℕ) (q : Fin n) :
    (push l b).eval x f q.succ = b.eval x f q := by
  induction f generalizing q with
  | zero => cases h : b.step q <;> simp [QueryProgram.eval, push, h, liftStep]
  | succ f ih =>
    cases h : b.step q with
    | halt v => simp [QueryProgram.eval, push, h, liftStep]
    | read i lo hi =>
      cases hv : x i <;> simpa [QueryProgram.eval, push, h, liftStep, hv] using
        ih (if x i then hi else lo)

def compileClause (b : Block k n) : (c : List (Literal k)) → Block k (n + c.length)
  | [] => { b with start := b.reject, pass := b.start }
  | l :: c => push l (compileClause b c)

def compile : (φ : CNF k) → Block k (stateCount φ)
  | [] => (⟨⟨1, fun q => .halt (q == 1)⟩, 1, 0⟩ : Block k 2)
  | c :: φ => compileClause (compile φ) c

/-- A query program deciding whether the payload satisfies a CNF. -/
def query (φ : CNF k) : QueryProgram k (State φ) := (compile φ).toQueryProgram

private structure Correct (b : Block k n) (x : Fin k → Bool) (budget : ℕ)
    (pass start : Bool) : Prop where
  reject_ok : ∀ f, budget ≤ f → b.eval x f b.reject = false
  pass_ok : ∀ f, budget ≤ f → b.eval x f b.pass = pass
  start_ok : ∀ f, budget ≤ f → b.eval x f b.start = start

private theorem correct_push {b : Block k n} {x : Fin k → Bool} {budget : ℕ}
    {pass start : Bool} (h : Correct b x budget pass start) (l : Literal k) :
    Correct (push l b) x (budget + 1) pass (if x l.1 = l.2 then pass else start) := by
  constructor
  · intro f hf
    exact (eval_push_succ l b x f b.reject).trans (h.reject_ok f (by omega))
  · intro f hf
    exact (eval_push_succ l b x f b.pass).trans (h.pass_ok f (by omega))
  · intro f hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
    change (push l b).eval x (f + 1) 0 = _
    rw [QueryProgram.eval]
    have hp := (eval_push_succ l b x f b.pass).trans (h.pass_ok f (by omega))
    have hs := (eval_push_succ l b x f b.start).trans (h.start_ok f (by omega))
    cases h₁ : x l.1 <;> cases h₂ : l.2 <;> simp [push, h₁, h₂] at hp hs ⊢ <;> assumption

private def clauseValue (x : Fin k → Bool) (c : List (Literal k)) : Bool :=
  c.any (fun l => x l.1 == l.2)

private theorem eval_step_congr {Q : Type*} (p p' : QueryProgram k Q)
    (h : p.step = p'.step) (x : Fin k → Bool) (f : ℕ) (q : Q) :
    p.eval x f q = p'.eval x f q := by
  induction f generalizing q with
  | zero => simp only [QueryProgram.eval, h]
  | succ f ih =>
    simp only [QueryProgram.eval, h]
    cases p'.step q with
    | halt v => rfl
    | read i lo hi => exact ih _

private theorem correct_clause {b : Block k n} {x : Fin k → Bool} {budget : ℕ}
    {oldPass next : Bool} (h : Correct b x budget oldPass next) (c : List (Literal k)) :
    Correct (compileClause b c) x (budget + c.length) next (clauseValue x c && next) := by
  induction c with
  | nil =>
    have he (f : ℕ) (q : Fin n) :=
      eval_step_congr (compileClause b []).toQueryProgram b.toQueryProgram rfl x f q
    exact ⟨fun f hf => (he f b.reject).trans (h.reject_ok f hf),
      fun f hf => (he f b.start).trans (h.start_ok f hf),
      fun f hf => (he f b.reject).trans (h.reject_ok f hf)⟩
  | cons l c ih =>
    have h' := correct_push ih l
    change Correct (push l (compileClause b c)) x (budget + c.length + 1) next _
    convert h' using 1
    cases hb : x l.1 <;> cases hl : l.2 <;> simp [clauseValue, hb, hl]

private theorem correct_compile (φ : CNF k) (x : Fin k → Bool) :
    ∃ pass, Correct (compile φ) x (literalCount φ) pass (φ.all (clauseValue x)) := by
  induction φ with
  | nil =>
    refine ⟨true, ?_⟩
    constructor <;> intro f _ <;> cases f <;> rfl
  | cons c φ ih =>
    obtain ⟨pass, h⟩ := ih
    refine ⟨φ.all (clauseValue x), ?_⟩
    have hc := correct_clause h c
    simpa [compile, stateCount, literalCount, Nat.add_comm] using hc

/-- At most one query per literal is sufficient, including for formulas with
empty clauses and the empty conjunction. -/
theorem query_eval_iff (φ : CNF k) (x : Fin k → Bool) {fuel : ℕ}
    (hf : literalCount φ ≤ fuel) :
    (query φ).eval x fuel (query φ).start = true ↔ Satisfies φ x := by
  obtain ⟨_, h⟩ := correct_compile φ x
  rw [show (query φ).eval x fuel (query φ).start = φ.all (clauseValue x) from h.start_ok _ hf]
  simp [List.all_eq_true, clauseValue, Satisfies]

end HardnessCNF

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMRecords
section


/-!
# Chronological probe records of a burst RAM execution

In Lemma 10.1 each external read or write emits a five-word record, carrying
its call's starting cost and its ordinal among the probes of that call.
Internal steps and binary choices produce no records. These timestamps are
strictly increasing, and the record-level memory checks recover the read
semantics of the original events.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- The number of external word probes made by the events. -/
def countProbes : List (Event w) → ℕ
  | [] => 0
  | .read _ _ :: es | .write _ _ :: es => 1 + countProbes es
  | _ :: es => countProbes es

/-- Number of external read and write events in this call report. -/
def Report.probes (r : Report w) : ℕ := countProbes r.events

/-- Probe ordinals start at zero and advance only at external reads and writes. -/
def eventRecords (start : ℕ) : ℕ → List (Event w) → List (Record (Word w))
  | _, [] => []
  | j, .read a v :: es => ⟨.read, a.val, v, start, j⟩ :: eventRecords start (j + 1) es
  | j, .write a v :: es => ⟨.write, a.val, v, start, j⟩ :: eventRecords start (j + 1) es
  | j, _ :: es => eventRecords start j es

/-- All non-initialization records emitted by the sequence of calls. -/
def probeRecords : ℕ → List (Report w) → List (Record (Word w))
  | _, [] => []
  | start, r :: rs => eventRecords start 0 r.events ++
    probeRecords (start + (1 + r.probes)) rs

theorem length_eventRecords (start j : ℕ) (es : List (Event w)) :
    (eventRecords start j es).length = countProbes es := by
  induction es generalizing j with
  | nil => rfl
  | cons e es ih => cases e <;> simp [eventRecords, countProbes, ih, Nat.add_comm]

theorem length_probeRecords (start : ℕ) (rs : List (Report w)) :
    (probeRecords start rs).length = RAMBuckets.probeCount Report.probes rs := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    simp [probeRecords, RAMBuckets.probeCount, length_eventRecords, ih, Report.probes]

theorem probeRecords_append (start : ℕ) (rs ts : List (Report w)) :
    probeRecords start (rs ++ ts) = probeRecords start rs ++
      probeRecords (start + RAMBuckets.cost Report.probes rs) ts := by
  induction rs generalizing start with
  | nil => simp [probeRecords, RAMBuckets.cost]
  | cons r rs ih => simp [probeRecords, RAMBuckets.cost, ih, List.append_assoc, Nat.add_assoc]

theorem mem_eventRecords {start j : ℕ} {es : List (Event w)} {r : Record (Word w)}
    (h : r ∈ eventRecords start j es) :
    r.kind ≠ .init ∧ r.startCost = start ∧ j ≤ r.ordinal := by
  induction es generalizing j with
  | nil => simp [eventRecords] at h
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih h
    | read a v | write a v =>
      rcases List.mem_cons.mp h with rfl | ht
      · simp
      · obtain ⟨hk, hc, hj⟩ := ih ht
        exact ⟨hk, hc, by omega⟩

theorem mem_probeRecords {start : ℕ} {rs : List (Report w)} {r : Record (Word w)}
    (h : r ∈ probeRecords start rs) :
    r.kind ≠ .init ∧ start ≤ r.startCost := by
  induction rs generalizing start with
  | nil => simp [probeRecords] at h
  | cons s rs ih =>
    rcases List.mem_append.mp h with hs | ht
    · obtain ⟨hk, he, _⟩ := mem_eventRecords hs
      exact ⟨hk, he.ge⟩
    · obtain ⟨hk, hle⟩ := ih ht
      exact ⟨hk, by omega⟩

theorem chronological_eventRecords (start j : ℕ) (es : List (Event w)) :
    Chronological (eventRecords start j es) := by
  induction es generalizing j with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih j
    | read a v | write a v =>
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (j + 1)⟩
      intro r hr
      obtain ⟨hk, hc, hj⟩ := mem_eventRecords hr
      simpa [Record.timestamp, Prod.Lex.toLex_lt_toLex, hk, hc] using (show j < r.ordinal from hj)

theorem chronological_probeRecords (start : ℕ) (rs : List (Report w)) :
    Chronological (probeRecords start rs) := by
  induction rs generalizing start with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    apply List.pairwise_append.mpr
    refine ⟨chronological_eventRecords .., ih _, ?_⟩
    intro a ha b hb
    obtain ⟨hka, hca, _⟩ := mem_eventRecords ha
    obtain ⟨hkb, hcb⟩ := mem_probeRecords hb
    have hlt : a.startCost < b.startCost := by omega
    simp [Record.timestamp, Prod.Lex.toLex_lt_toLex, hka, hkb, hlt]

private theorem eventRecords_reads_append (start j : ℕ) (es tail : List (Event w))
    (records : List (Record (Word w))) (m : Memory w)
    (h : ∀ m, ReadsCorrect m records ↔ Correct m tail) :
    ReadsCorrect m (eventRecords start j es ++ records) ↔ Correct m (es ++ tail) := by
  induction es generalizing m j with
  | nil => exact h m
  | cons e es ih =>
    cases e with
    | tick | choice => exact ih j m
    | read a v =>
      have hu : afterRecord m ⟨.read, a.val, v, start, j⟩ = m := by
        funext i
        simp [afterRecord]
      simp [eventRecords, ReadsCorrect, Correct, hu, ih]
    | write a v =>
      have hu : afterRecord m ⟨.write, a.val, v, start, j⟩ = writeMemory m a v := by
        funext i
        simp [afterRecord, writeMemory, Function.update_apply]
      simp [eventRecords, ReadsCorrect, Correct, update, hu, ih]

/-- Checking all read records chronologically is equivalent to checking the
actual events, starting from any prescribed external memory. -/
theorem readsCorrect_probeRecords (start : ℕ) (rs : List (Report w)) (m : Memory w) :
    ReadsCorrect m (probeRecords start rs) ↔ Correct m (rs.map Report.events).flatten := by
  induction rs generalizing m start with
  | nil => rfl
  | cons r rs ih => exact eventRecords_reads_append _ _ _ _ _ _ (ih _)

/-- The sorted-record check in Lemma 10.1 tests precisely the read answers of
the original call reports, including the first read at an initialized address. -/
theorem padded_read_check {S : ℕ} {header : ℕ → Word w} {rs : List (Report w)}
    {raw sorted : List (Option (Record (Word w)))}
    (hrecords : (initialRecords S header ++ probeRecords 0 rs).Perm (raw.filterMap id))
    (hperm : raw.Perm sorted) (hsorted : sorted.Pairwise fun x y => paddedKey x ≤ paddedKey y) :
    PredecessorCheck none (sorted.filterMap id) ↔
      Correct (initialMemory S header) (rs.map Report.events).flatten :=
  (padded_predecessorCheck_iff hrecords hperm hsorted (chronological_probeRecords ..)
    fun _ hr => (mem_probeRecords hr).1).trans (readsCorrect_probeRecords ..)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMTape
section


/-!
# Writable nondeterministic controls for the coefficient machine

A named finite control can inspect both head symbols, write and move both tapes,
and make a binary choice. The compiler emits the nine literal rows for each state.
Each occupied branch slot contributes its own path count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine

/-- Halting or two-head transition with a named successor state. -/
inductive Command (Q : Type*) where
  | halt (accept : Bool)
  | next (state : Q) (firstSymbol firstMove secondSymbol secondMove : Fin 3)

/-- The occupied nondeterministic branch slots of one table row. -/
inductive Choices (Q : Type*) where
  | stop
  | one (a : Command Q)
  | two (a b : Command Q)

/-- The commands available at each state and pair of scanned symbols. -/
abbrev Control (Q : Type*) := Q → Symbol → Symbol → Choices Q

variable {Q : Type*} [Fintype Q]

theorem card_pos (start : Q) : 0 < Fintype.card Q :=
  Fintype.card_pos_iff.mpr ⟨start⟩

noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q) :=
  (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q start) ⟨0, card_pos start⟩)

noncomputable def target (start q : Q) : Fin (Fintype.card Q + 2) :=
  ⟨(number start q).val + 2, by have := (number start q).isLt; omega⟩

/-- Encode one named command as a universal-machine instruction. -/
noncomputable def instruction (start : Q) : Command Q → Instruction (Fintype.card Q)
  | .halt b => ⟨⟨if b then 1 else 0, by split <;> omega⟩, 0, 0, 0, 0⟩
  | .next q a d b e => ⟨target start q, a, d, b, e⟩

/-- Encode the occupied branch slots, preserving their multiplicities. -/
noncomputable def records (start : Q) : Choices Q → Branches (Fintype.card Q)
  | .stop => .stop
  | .one a => .one (instruction start a)
  | .two a b => .two (instruction start a) (instruction start b)

noncomputable def row (start : Q) (code : Control Q)
    (i : Fin (Fintype.card Q * 9)) : Branches (Fintype.card Q) :=
  records start (code ((number start).symm ⟨i.val / 9, by omega⟩)
    ⟨i.val % 9 / 3, by omega⟩ ⟨i.val % 3, by omega⟩)

/-- The physical table for a fixed finite control. -/
noncomputable abbrev compile (start : Q) (code : Control Q) : UniversalMachine.Program :=
  ⟨Fintype.card Q, List.ofFn (row start code), List.length_ofFn⟩

/-- Physical configuration of a named nonhalting state and its two tapes. -/
noncomputable def running (start q : Q) (t u : Turing.Tape Symbol) : Config (Fintype.card Q) :=
  ⟨target start q, t, u⟩

/-- The two halting states precede every encoded control state. -/
theorem running_state_ge_two (start q : Q) (t u : Turing.Tape Symbol) :
    2 ≤ (running start q t u).state.val := by
  change 2 ≤ (number start q).val + 2
  omega

theorem initial_eq_running (start : Q) (code : Control Q) (input : Word) :
    initial (compile start code) input =
      running start start (Turing.Tape.mk₁ (input.map fun b => if b then 2 else 1))
        (Turing.Tape.mk₁ []) := by
  unfold initial running
  congr 1
  apply Fin.ext
  simp [compile, (card_pos start).ne', target, number]

theorem lookup (start : Q) (code : Control Q) (q : Q) (t u : Turing.Tape Symbol) :
    branches (compile start code) (running start q t u) = records start (code q t.head u.head) := by
  let j := (number start q).val * 9 + t.head.val * 3 + u.head.val
  have hq := (number start q).isLt
  have ha := t.head.isLt
  have hb := u.head.isLt
  have hj : j < Fintype.card Q * 9 := by dsimp [j]; omega
  unfold branches compile running target
  simp only [Nat.add_sub_cancel]
  change (List.ofFn (row start code))[j]?.getD .stop = _
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp only [Option.getD_some, List.getElem_ofFn, row]
  have h₁ : (⟨j / 9, by omega⟩ : Fin (Fintype.card Q)) = number start q :=
    Fin.ext (by dsimp [j]; omega)
  have h₂ : (⟨j % 9 / 3, by omega⟩ : Symbol) = t.head := Fin.ext (by dsimp [j]; omega)
  have h₃ : (⟨j % 3, by omega⟩ : Symbol) = u.head := Fin.ext (by dsimp [j]; omega)
  simp [h₁, h₂, h₃]

/-- Accepting paths from the given named configuration within the tape clock. -/
noncomputable abbrev count (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) := paths (compile start code) ticks (running start q t u)

/-- The contribution of one executed command to the remaining accepting path count. -/
noncomputable def after (start : Q) (code : Control Q) (ticks : ℕ) (t u : Turing.Tape Symbol) :
    Command Q → ℕ
  | .halt b => b.toNat
  | .next q a d b e => count start code ticks q (updateTape t a d) (updateTape u b e)

private theorem paths_advance (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) (a : Command Q) :
    paths (compile start code) ticks (advance (running start q t u) (instruction start a)) =
      after start code ticks t u a := by
  cases a with
  | halt b => cases b <;> first | exact paths_reject _ _ rfl _ | exact paths_accept _ _ rfl _
  | next => rfl

/-- A literal binary row adds two counts, including when its targets agree. -/
theorem paths_step (start : Q) (code : Control Q) (ticks : ℕ) (q : Q)
    (t u : Turing.Tape Symbol) :
    count start code (ticks + 1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code ticks t u a
      | .two a b => after start code ticks t u a + after start code ticks t u b := by
  have h₁ : (running start q t u).state.val ≠ 1 := by change (number start q).val + 2 ≠ 1; omega
  have h₀ : (running start q t u).state.val ≠ 0 := by change (number start q).val + 2 ≠ 0; omega
  rw [count, paths]
  simp only [ite_eq_right h₁, ite_eq_right h₀, lookup]
  cases code q t.head u.head <;> simp only [records, paths_advance]

end RAMTape

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.VPVNP.RAMRecordBlocks
section


/-!
# Padded record blocks for the RAM transcript

Each site in Lemma 10.1 contributes one initialization record, the probes of the
calls whose starting costs belong to that site, and enough empty slots to fill
a block of size `4H`. Filtering the physical array to its occupied slots gives
exactly the initialization and probe records, up to permutation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory

variable {w : ℕ}

/-- Fill the slots in a single site. The cost of its first call is supplied
by the predecessor, so probe timestamps are global across sites. -/
def siteRecordBlock (header : ℕ → Word w) (H site start : ℕ) (rs : List (Report w)) :
    List (Option (Record (Word w))) :=
  let records := initRecord header site :: probeRecords start rs
  records.map some ++ List.replicate (4 * H - records.length) none

theorem siteRecordBlock_occupied (header : ℕ → Word w) (H site start : ℕ)
    (rs : List (Report w)) :
    (siteRecordBlock header H site start rs).filterMap id =
      initRecord header site :: probeRecords start rs := by
  simp [siteRecordBlock, List.filterMap_map]

theorem length_siteRecordBlock (header : ℕ → Word w) (H site start : ℕ) (rs : List (Report w))
    (hfit : 1 + RAMBuckets.probeCount Report.probes rs ≤ 4 * H) :
    (siteRecordBlock header H site start rs).length = 4 * H := by
  simp only [siteRecordBlock, List.length_append, List.length_map, List.length_cons,
    List.length_replicate, length_probeRecords]
  omega

/-- Encode consecutive sites starting at `site`, maintaining the actual
cumulative cost across the entire chain, including the sites after halt. -/
def recordBlocks (header : ℕ → Word w) (H : ℕ) :
    ℕ → ℕ → List (List (Report w)) → List (List (Option (Record (Word w))))
  | _, _, [] => []
  | site, start, front :: rest =>
    siteRecordBlock header H site start front ::
      recordBlocks header H (site + 1) (start + RAMBuckets.cost Report.probes front) rest

theorem length_recordBlocks (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) :
    (recordBlocks header H site start blocks).length = blocks.length := by
  induction blocks generalizing site start with
  | nil => rfl
  | cons front rest ih => simp [recordBlocks, ih]

theorem recordBlocks_width (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w)))
    (hfit : ∀ rs ∈ blocks, 1 + RAMBuckets.probeCount Report.probes rs ≤ 4 * H) :
    ∀ block ∈ recordBlocks header H site start blocks, block.length = 4 * H := by
  induction blocks generalizing site start with
  | nil => simp [recordBlocks]
  | cons front rest ih =>
    intro block hblock
    rcases List.mem_cons.mp hblock with rfl | hmem
    · exact length_siteRecordBlock header H site start front (hfit front (List.mem_cons_self ..))
    · exact ih _ _ (fun rs hrs => hfit rs (List.mem_cons_of_mem _ hrs)) block hmem

/-- The cost supplied to a site's encoder is the sum of the charges at
all preceding sites. Empty buckets contribute no charge. -/
theorem getElem_recordBlocks (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) (i : ℕ) (hi : i < blocks.length) :
    (recordBlocks header H site start blocks)[i]'(by simpa [length_recordBlocks] using hi) =
      siteRecordBlock header H (site + i)
        (start + RAMBuckets.cost Report.probes (blocks.take i).flatten) blocks[i] := by
  induction blocks generalizing site start i with
  | nil => simp at hi
  | cons front rest ih =>
    cases i with
    | zero => simp [recordBlocks, RAMBuckets.cost]
    | succ i =>
      have hrest : i < rest.length := by simpa using hi
      simpa [recordBlocks, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (site + 1) (start + RAMBuckets.cost Report.probes front) i hrest

/-- Gather the initialization records in address order and the probes in time
order. Their interleaving within the physical array preserves their multiset. -/
theorem recordBlocks_perm (header : ℕ → Word w) (H site start : ℕ)
    (blocks : List (List (Report w))) :
    ((List.range' site blocks.length).map (initRecord header) ++
      probeRecords start blocks.flatten).Perm
      ((recordBlocks header H site start blocks).flatten.filterMap id) := by
  induction blocks generalizing site start with
  | nil => simp [recordBlocks, probeRecords]
  | cons front rest ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.flatten_cons,
      probeRecords_append, List.cons_append, recordBlocks, List.filterMap_append,
      siteRecordBlock_occupied]
    apply List.Perm.cons
    exact (List.perm_append_comm_assoc _ _ _).trans ((ih _ _).append_left _)

/-- The input blocks for the global sort, obtained from the unique grouping
by starting costs. Even sites with no calls contribute their header record. -/
def canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ) (rs : List (Report w)) :
    List (List (Option (Record (Word w)))) :=
  recordBlocks header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)

theorem length_canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ) (rs : List (Report w)) :
    (canonicalRecordBlocks header S H rs).length = S := by
  simp [canonicalRecordBlocks, length_recordBlocks]

/-- Read the physical row at site `v` directly from its canonical bucket,
using the total cost of the preceding buckets as its start. -/
theorem getElem_canonicalRecordBlocks (header : ℕ → Word w) (S H : ℕ)
    (rs : List (Report w)) (v : Fin S) :
    let buckets := RAMBuckets.partition Report.probes H 0 S 0 rs
    (canonicalRecordBlocks header S H rs)[v.val]'(by simp [length_canonicalRecordBlocks]) = siteRecordBlock header H v.val
      (RAMBuckets.cost Report.probes (buckets.take v.val).flatten)
      (buckets[v.val]'(by simp [buckets])) := by
  simpa [canonicalRecordBlocks] using
    getElem_recordBlocks header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)
      v.val (by simp)

theorem canonicalRecordBlocks_width (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ H) :
    ∀ block ∈ canonicalRecordBlocks header S H rs, block.length = 4 * H :=
  recordBlocks_width header H 0 0 _ fun ys hys =>
    (RAMBuckets.partition_block_bounds hH hcap hc ys hys).2

theorem length_flatten_canonicalRecordBlocks (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hH : 0 < H) (hcap : RAMBuckets.cost Report.probes rs ≤ S * H)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ H) :
    (canonicalRecordBlocks header S H rs).flatten.length = S * (4 * H) := by
  let blocks := canonicalRecordBlocks header S H rs
  have hlen : blocks.map List.length = List.replicate blocks.length (4 * H) :=
    List.map_eq_replicate_iff.mpr (canonicalRecordBlocks_width header hH hcap hc)
  change blocks.flatten.length = S * (4 * H)
  rw [List.length_flatten, hlen, List.sum_replicate_nat, length_canonicalRecordBlocks]

theorem canonicalRecordBlocks_perm (header : ℕ → Word w) {S H : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ S * H) :
    (initialRecords S header ++ probeRecords 0 rs).Perm
      ((canonicalRecordBlocks header S H rs).flatten.filterMap id) := by
  have h := RAMBuckets.partition_spec (v := 0) (start := 0) (sites := S)
    (xs := rs) (fun _ => by simp) (by simpa using hcap)
  simpa only [canonicalRecordBlocks, RAMBuckets.length_partition, h.1, initialRecords,
    List.range_eq_range'] using
      recordBlocks_perm header H 0 0 (RAMBuckets.partition Report.probes H 0 S 0 rs)

end BurstRAM

end VPVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0007x4
section


-- SOURCE OAI.Computability.VPVNP.VerifierMachineRowCount
section
/-!
# Counting literal machine rows

Each instruction chooses a target state and four ternary fields. A transition
row contains zero, one, or two ordered instructions, and a repeated instruction
in a two-branch row is allowed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

def instructionEquiv (extra : ℕ) :
    Instruction extra ≃ Fin (extra + 2) × Fin 3 × Fin 3 × Fin 3 × Fin 3 where
  toFun a := (a.target, a.firstSymbol, a.firstMove, a.secondSymbol, a.secondMove)
  invFun := fun (q, x, u, y, v) => ⟨q, x, u, y, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (extra : ℕ) : Fintype (Instruction extra) :=
  Fintype.ofEquiv _ (instructionEquiv extra).symm

@[simp] theorem card_instruction (extra : ℕ) :
    Fintype.card (Instruction extra) = (extra + 2) * 81 := by
  rw [Fintype.card_congr (instructionEquiv extra)]
  simp

def branchesEquiv (extra : ℕ) :
    Branches extra ≃ Unit ⊕ Instruction extra ⊕ Instruction extra × Instruction extra where
  toFun
    | .stop => .inl ()
    | .one a => .inr (.inl a)
    | .two a b => .inr (.inr (a, b))
  invFun
    | .inl () => .stop
    | .inr (.inl a) => .one a
    | .inr (.inr (a, b)) => .two a b
  left_inv b := by cases b <;> rfl
  right_inv b := by rcases b with ⟨⟩ | a | ⟨a, c⟩ <;> rfl

instance (extra : ℕ) : Fintype (Branches extra) :=
  Fintype.ofEquiv _ (branchesEquiv extra).symm

@[simp] theorem card_branches (extra : ℕ) :
    Fintype.card (Branches extra) = 1 + (extra + 2) * 81 + ((extra + 2) * 81) ^ 2 := by
  rw [Fintype.card_congr (branchesEquiv extra)]
  simp [pow_two, Nat.add_assoc]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.QueryTape
section
/-!
# Scanning the input tape of the universal coefficient machine

Moving the head preserves the input. After scanning the program prefix, the cell
at offset `i` contains the symbol encoding the `i`th payload bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace QueryTape

open Turing

/-- Input tape with its head at cell `pos`, counting from the first input bit. -/
def atPosition (input : List Bool) (pos : ℕ) : Tape (Fin 3) :=
  (Tape.move Dir.right)^[pos] (Tape.mk₁ (input.map fun b => if b then 2 else 1))

theorem atPosition_zero (input : List Bool) :
    atPosition input 0 = Tape.mk₁ (input.map fun b => if b then 2 else 1) := rfl

theorem move_right_atPosition (input : List Bool) (pos : ℕ) :
    (atPosition input pos).move .right = atPosition input (pos + 1) :=
  (Function.iterate_succ_apply' _ _ _).symm

theorem move_left_atPosition_succ (input : List Bool) (pos : ℕ) :
    (atPosition input (pos + 1)).move .left = atPosition input pos := by
  rw [← move_right_atPosition, Tape.move_right_left]

private theorem head_atPosition (input : List Bool) (pos : ℕ) :
    (atPosition input pos).head = (input.map fun b => if b then 2 else 1).getI pos := by
  simp only [atPosition, Tape.move_right_n_head, Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat,
    ListBlank.nth_mk]

theorem head_atPosition_of_lt (input : List Bool) (pos : ℕ) (hp : pos < input.length) :
    (atPosition input pos).head = if input[pos] then 2 else 1 := by
  rw [head_atPosition, List.getI_eq_getElem _ (by simpa using hp), List.getElem_map]

theorem head_atPosition_length (input : List Bool) :
    (atPosition input input.length).head = 0 := by
  rw [head_atPosition, List.getI_eq_default _ (by simp)]
  rfl

theorem head_atPosition_suffix {k : ℕ} (pre : List Bool) (x : Fin k → Bool) (i : Fin k) :
    (atPosition (pre ++ List.ofFn x) (pre.length + i.val)).head = if x i then 2 else 1 := by
  rw [head_atPosition_of_lt _ _ (by simp),
    List.getElem_append_right (by omega)]
  simp

end QueryTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.QueryClock
section
/-!
# Clock and length bounds for compiled payload queries

Each query can scan the full input and then move at most the length of the
payload to reach the addressed bit. The literal table contributes enough
prefix bits for a cubic bound on the total number of steps.
-/

namespace OAI
namespace Computability
namespace VPVNP

open UniversalMachine

/-- The unary state-count header alone has one bit for each running state. -/
theorem queryPrefix_lower {p : UniversalMachine.Program} {t : ℕ} (ht : t + 1 ≤ p.extra) :
    t + 2 ≤ (programPrefix p).length := by
  have hpos : p.extra ≠ 0 := by omega
  have htable : p.extra ≤ (tableBits p).length := by
    simp [tableBits, hpos, unary]
    omega
  simp [programPrefix, unary]
  omega

/-- The fixed clock of §1.1 allows a full scan and a payload traversal for
each query, plus the halting instruction. -/
theorem querySteps_le_clock {t k ℓ n : ℕ} (hn : n = ℓ + k) (ht : t + 2 ≤ ℓ) :
    t * (n + k + 1) + 1 ≤ n ^ clockExponent := by
  have hn2 : 2 ≤ n := by omega
  calc
    t * (n + k + 1) + 1 ≤ (t + 1) * (n + k + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ n * (2 * n) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn2)
    _ = n ^ 3 := by simp [pow_succ, Nat.mul_assoc]
    _ ≤ n ^ clockExponent := Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ clockExponent)

/-- A quadratic table encoding preserves polynomial bounds on the number of
queries, the number of query-program states, and the payload length. -/
theorem queryInputLength_le {t q k ℓ A B : ℕ}
    (hprefix : ℓ ≤ A * ((t + 1) * q * (k + 1) + 1) ^ 2)
    (ht : t + 1 ≤ B) (hq : q ≤ B) (hk : k + 1 ≤ B) :
    ℓ + k ≤ (4 * A + 1) * B ^ 6 := by
  have hpos : 0 < B := by omega
  have hcontrols : (t + 1) * q * (k + 1) ≤ B ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul ht hq) hk
  have hplus : (t + 1) * q * (k + 1) + 1 ≤ 2 * B ^ 3 := by
    have := Nat.pow_pos hpos (n := 3)
    omega
  have hsq := Nat.pow_le_pow_left hplus 2
  have hk6 : k ≤ B ^ 6 := calc
    k ≤ B ^ 1 := by simpa using (show k ≤ B by omega)
    _ ≤ B ^ 6 := Nat.pow_le_pow_right hpos (by decide)
  calc
    ℓ + k ≤ A * (2 * B ^ 3) ^ 2 + B ^ 6 :=
      Nat.add_le_add (hprefix.trans (Nat.mul_le_mul_left _ hsq)) hk6
    _ = (4 * A + 1) * B ^ 6 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm A]

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ProgramLength
section
/-!
# Length of a literal coefficient-machine program

There are nine table rows per running state, each with at most two transition
records. A unary target takes at most one bit per state including the halting
states. This gives a quadratic bound for the self-delimiting program prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace UniversalMachine

private theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by simp [unary]

private theorem instructionBits_length_le {extra : ℕ} (a : Instruction extra) :
    ((instructionFields a).flatMap unary).length ≤ extra + 14 := by
  simp only [instructionFields, List.flatMap_cons, List.flatMap_nil, List.length_append,
    unary_length, List.length_nil]
  have := a.target.isLt
  have := a.firstSymbol.isLt
  have := a.secondSymbol.isLt
  have := a.firstMove.isLt
  have := a.secondMove.isLt
  omega

private theorem branchBits_length_le {extra : ℕ} (b : Branches extra) :
    ((branchFields b).flatMap unary).length ≤ 2 * extra + 31 := by
  cases b with
  | stop => simp [branchFields, unary_length]
  | one a =>
    simp only [branchFields, List.flatMap_cons, List.length_append, unary_length]
    have := instructionBits_length_le a
    omega
  | two a b =>
    simp only [branchFields, List.flatMap_cons, List.flatMap_append, List.length_append,
      unary_length]
    have := instructionBits_length_le a
    have := instructionBits_length_le b
    omega

private theorem rowsBits_length_le {extra : ℕ} (rows : List (Branches extra)) :
    ((rows.flatMap branchFields).flatMap unary).length ≤ rows.length * (2 * extra + 31) := by
  induction rows with
  | nil => simp
  | cons b rows ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact (Nat.add_le_add (branchBits_length_le b) ih).trans_eq (Nat.add_comm ..)

/-- Including its unary length header, a literal table has polynomial size in its state count. -/
theorem programPrefix_length_le (p : Program) :
    (programPrefix p).length ≤ 1000 * (p.extra + 1) ^ 2 := by
  have hrows := rowsBits_length_le p.rows
  rw [p.rows_length] at hrows
  simp only [programPrefix, List.length_append, unary_length, tableBits]
  split
  · simp_all
  · simp only [List.flatMap_cons, List.length_append, unary_length]
    have hsub : p.extra - 1 + 1 = p.extra := by omega
    rw [hsub]
    nlinarith [Nat.zero_le (p.extra ^ 2)]

end UniversalMachine

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStacks
section
/-!
# Elementary bit-stack instructions

A stack step changes at most one bit. All unbounded data belong to the stacks.
The named control can inspect a popped bit, including the empty-stack case.
Binary choices preserve their two branch slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- One finite-control instruction acting on a named stack bank. -/
inductive StackOp (K Q : Type*) where
  | push (k : K) (b : Bool) (next : Q)
  | pop (k : K) (next : Option Bool → Q)
  | goto (next : Q)
  | choose (low high : Q)
  | halt (accept : Bool)

/-- Instruction table for the bit-stack machine. -/
abbrev StackCode (K Q : Type*) := Q → StackOp K Q
/-- A bit list for each named stack, with its top at the head. -/
abbrev Stacks (K : Type*) := K → List Bool

variable {K Q : Type*} [DecidableEq K]

/-- A single deterministic, continuing instruction. The stored pop
continuation branches on its actual symbol. -/
inductive StackStep (code : StackCode K Q) : Q → Stacks K → Q → Stacks K → Prop
  | push {q s k b q'} (h : code q = .push k b q') :
      StackStep code q s q' (Function.update s k (b :: s k))
  | pop {q s k f} (h : code q = .pop k f) :
      StackStep code q s (f (s k).head?) (Function.update s k (s k).tail)
  | goto {q s q'} (h : code q = .goto q') : StackStep code q s q' s

/-- A deterministic sequence of exactly the given number of stack instructions. -/
inductive StackRuns (code : StackCode K Q) : ℕ → Q → Stacks K → Q → Stacks K → Prop
  | nil (q s) : StackRuns code 0 q s q s
  | cons {q s q' s' t u n} :
      StackStep code q s q' s' → StackRuns code n q' s' t u →
      StackRuns code (n + 1) q s t u

theorem StackRuns.trans {code : StackCode K Q} {a b q s q' s' t u}
    (h₁ : StackRuns code a q s q' s') (h₂ : StackRuns code b q' s' t u) :
    StackRuns code (a + b) q s t u := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hs _ ih => simpa [Nat.succ_add] using StackRuns.cons hs (ih h₂)

/-- Accepting leaf multiplicity up to a stack instruction bound. -/
def stackPaths (code : StackCode K Q) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | n + 1, q, s =>
    match code q with
    | .push k b q' => stackPaths code n q' (Function.update s k (b :: s k))
    | .pop k f => stackPaths code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => stackPaths code n q' s
    | .choose low high => stackPaths code n low s + stackPaths code n high s
    | .halt b => b.toNat

theorem StackRuns.paths {code : StackCode K Q} {n q s t u}
    (h : StackRuns code n q s t u) (fuel : ℕ) :
    stackPaths code (fuel + n) q s = stackPaths code fuel t u := by
  induction h with
  | nil => rfl
  | cons hs _ ih => cases hs <;> simp_all [stackPaths]

/-- Every branch halts within the stated number of elementary instructions. -/
def StopsWithin (code : StackCode K Q) : ℕ → Q → Stacks K → Prop
  | 0, _, _ => False
  | n + 1, q, s =>
    match code q with
    | .push k b q' => StopsWithin code n q' (Function.update s k (b :: s k))
    | .pop k f => StopsWithin code n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto q' => StopsWithin code n q' s
    | .choose low high => StopsWithin code n low s ∧ StopsWithin code n high s
    | .halt _ => True

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeRun
section
/-!
# Deterministic routines inside a branching tape program

A run contains only one-record rows. Executing it consumes its recorded number
of transitions and preserves the multiplicity of all continuations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

open UniversalMachine Turing

variable {Q : Type*}

/-- An exact finite run of deterministic two-tape commands between named configurations. -/
inductive Runs (code : Control Q) :
    ℕ → Q → Tape Symbol → Tape Symbol → Q → Tape Symbol → Tape Symbol → Prop
  | nil (q t u) : Runs code 0 q t u q t u
  | cons {q t u q' a d b e n r x y}
      (h : code q t.head u.head = .one (.next q' a d b e))
      (tail : Runs code n q' (updateTape t a d) (updateTape u b e) r x y) :
      Runs code (n+1) q t u r x y

theorem Runs.single {code : Control Q} {q t u q' a d b e}
    (h : code q t.head u.head = .one (.next q' a d b e)) :
    Runs code 1 q t u q' (updateTape t a d) (updateTape u b e) :=
  .cons h (.nil ..)

theorem Runs.trans {code : Control Q} {a b q t u q' x y r x' y'}
    (h : Runs code a q t u q' x y) (g : Runs code b q' x y r x' y') :
    Runs code (a+b) q t u r x' y' := by
  induction h with
  | nil => simpa using g
  | cons hs _ ih => simpa [Nat.succ_add] using Runs.cons hs (ih g)

theorem Runs.count [Fintype Q] {code : Control Q} {n q t u q' x y}
    (h : Runs code n q t u q' x y) (start : Q) (fuel : ℕ) :
    RAMTape.count start code (fuel+n) q t u = RAMTape.count start code fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih => rw [Nat.add_succ, paths_step, hs]; exact ih

/-- A two-way tape specified by the cells to the left and at or to the right of the head. -/
abbrev cells := Tape.mk₂ (Γ := Symbol)

@[simp] theorem cells_head (l : List Symbol) (x : Symbol) (r : List Symbol) :
    (cells l (x :: r)).head = x := rfl

@[simp] theorem cells_head_nil (l : List Symbol) : (cells l []).head = 0 := rfl

@[simp] theorem update_stay (t : Tape Symbol) : updateTape t t.head 0 = t := Tape.write_self t

theorem update_right (l r : List Symbol) (x y : Symbol) :
    updateTape (cells l (x :: r)) y 2 = cells (y :: l) r := rfl

theorem update_left (l r : List Symbol) (x z y : Symbol) :
    updateTape (cells (z :: l) (x :: r)) y 1 = cells l (z :: y :: r) := rfl

theorem cells_nil_cons_blank (l r : List Symbol) :
    cells l (r ++ [0]) = cells l r := by
  have he : ListBlank.mk (r ++ [(0 : Symbol)]) = ListBlank.mk r :=
    Quotient.sound (Or.inr ⟨1, rfl⟩)
  exact congrArg (Tape.mk' (ListBlank.mk l)) he

/-- The head points to the stack top and every cell on its left is blank. -/
abbrev tapeList (s : List Symbol) := cells [] s

theorem cells_blank_left (s : List Symbol) : cells [0] s = tapeList s :=
  congrArg (fun l => Tape.mk' l (ListBlank.mk s))
    (show ListBlank.mk [(0 : Symbol)] = ListBlank.mk [] from Quotient.sound (Or.inr ⟨1, rfl⟩))

@[simp] theorem pop_cell (a : Symbol) (s : List Symbol) :
    updateTape (tapeList (a :: s)) 0 2 = tapeList s := cells_blank_left s

theorem left_for_push (s : List Symbol) :
    updateTape (tapeList s) (tapeList s).head 1 = tapeList (0 :: s) := by
  change ((tapeList s).write (tapeList s).head).move .left = _
  rw [Tape.write_self]
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk s)).move .left = _
  rw [Tape.move_left_mk']
  rfl

@[simp] theorem replace_top (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 0 = tapeList (a :: s) := rfl

@[simp] theorem write_left (a x : Symbol) (s : List Symbol) :
    updateTape (tapeList (x :: s)) a 1 = tapeList (0 :: a :: s) := rfl

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackLift
section
/-!
# Installing a stack routine in a larger machine

Stack labels may be renamed into any disjoint set of ports. Control labels
may name states of the caller. Deterministic executions can be installed even
when a terminal state of the subroutine is used as a continuation by the caller.
Only the installed stacks can change during such an execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

variable {K L Q R : Type*}

/-- Relabel the stack and control references of an instruction, preserving its operation and
its halt verdict. -/
@[simp] def StackOp.rename (ports : K → L) (labels : Q → R) : StackOp K Q → StackOp L R
  | .push k b q => .push (ports k) b (labels q)
  | .pop k f => .pop (ports k) (labels ∘ f)
  | .goto q => .goto (labels q)
  | .choose a b => .choose (labels a) (labels b)
  | .halt b => .halt b

/-- A source `halt` can be a return boundary for the linked machine. -/
@[simp] def StackOp.returns : StackOp K Q → Bool
  | .halt _ => true
  | _ => false

/-- Replace the stacks at installed ports and retain the ambient values at all
other labels. The injection hypothesis is used in the restriction theorems. -/
noncomputable def installStacks (ports : K → L) (base : Stacks L) (small : Stacks K) : Stacks L :=
  fun l => open Classical in if h : ∃ k, ports k = l then small h.choose else base l

@[simp] theorem installStacks_at {ports : K → L} (hp : Function.Injective ports)
    (base : Stacks L) (small : Stacks K) (k : K) :
    installStacks ports base small (ports k) = small k := by
  unfold installStacks
  split
  · rename_i h
    rw [hp h.choose_spec]
  · rename_i h
    exact (h ⟨k, rfl⟩).elim

theorem installStacks_outside {ports : K → L} (base : Stacks L) (small : Stacks K) {l : L}
    (hl : ∀ k, ports k ≠ l) : installStacks ports base small l = base l := by
  simp [installStacks, not_exists.mpr hl]

theorem installStacks_eq {ports : K → L} (hp : Function.Injective ports) (base : Stacks L)
    (small : Stacks K) (he : ∀ k, base (ports k) = small k) :
    installStacks ports base small = base := by
  funext l
  by_cases hm : ∃ k, ports k = l
  · obtain ⟨k, rfl⟩ := hm
    rw [installStacks_at hp, he]
  · exact installStacks_outside _ _ (not_exists.mp hm)

theorem installStacks_update [DecidableEq K] [DecidableEq L] {ports : K → L}
    (hp : Function.Injective ports) (base : Stacks L) (small : Stacks K) (k : K) (v : List Bool) :
    Function.update (installStacks ports base small) (ports k) v =
      installStacks ports base (Function.update small k v) := by
  funext l
  by_cases hm : ∃ j, ports j = l
  · obtain ⟨j, rfl⟩ := hm
    by_cases hj : j = k
    · subst j
      simp [installStacks_at hp]
    · simp [Function.update_of_ne (fun h => hj (hp h)), Function.update_of_ne hj, installStacks_at hp]
  · have hl := not_exists.mp hm
    rw [Function.update_of_ne (Ne.symm (hl k)), installStacks_outside _ _ hl,
      installStacks_outside _ _ hl]

variable [DecidableEq K] [DecidableEq L]

/-- Lift one deterministic source instruction with exactly the same cost. -/
theorem StackStep.lift {src : StackCode K Q} {target : StackCode L R} {q s q' s'}
    (run : StackStep src q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackStep target (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  cases run with
  | push h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [installStacks_at hp, installStacks_update hp] using
      (StackStep.push (s := installStacks ports base s) he)
  | pop h =>
    have he := hc q (by simp [h])
    rw [h, StackOp.rename] at he
    simpa only [Function.comp_apply, installStacks_at hp, installStacks_update hp] using
      (StackStep.pop (s := installStacks ports base s) he)
  | goto h => exact .goto ((hc _ (by simp [h])).trans (by simp [h]))

/-- Linking preserves each step and each ambient stack outside the routine.
No control equality is required at the final state if it returns. -/
theorem StackRuns.lift {src : StackCode K Q} {target : StackCode L R} {n q s q' s'}
    (run : StackRuns src n q s q' s') (ports : K → L) (hp : Function.Injective ports) (labels : Q → R)
    (base : Stacks L) (hc : ∀ u, (src u).returns = false → target (labels u) = (src u).rename ports labels) :
    StackRuns target n (labels q) (installStacks ports base s) (labels q') (installStacks ports base s') := by
  induction run with
  | nil => exact .nil ..
  | cons hs _ ih => exact .cons (hs.lift ports hp labels base hc) ih

/-- If all rows, including halts and choices, are renamed, the bounded path
counts agree on every installed stack. Control names need only agree on the
states used by the source. -/
theorem stackPaths_lift {src : StackCode K Q} {target : StackCode L R} (ports : K → L)
    (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (hc : ∀ q, target (labels q) = (src q).rename ports labels) (n : ℕ) (q : Q) (s : Stacks K) :
    stackPaths target n (labels q) (installStacks ports base s) = stackPaths src n q s := by
  induction n generalizing q s with
  | zero => rfl
  | succ n ih =>
    rw [stackPaths, hc, stackPaths]
    cases src q <;> simp only [StackOp.rename, Function.comp_apply, installStacks_at hp,
      installStacks_update hp, ih]

end RAMTape

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeStackControl
section
/-!
# Two physical tapes for a fixed finite bank of bit stacks

The first tape lists the stacks in order, each terminated by a blank.
To reach stack `i`, move the preceding symbols onto the second tape. Each
saved symbol gets a nonblank tag, so a stored delimiter is distinguishable
from the empty scratch tape. A push or pop takes place at the exposed top.
Then restore the saved prefix, clearing every scratch cell as it is consumed.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.StackCompiler

open UniversalMachine

/-- Control states used to scan to one stack and restore the packed tape. -/
inductive Phase (k : ℕ) (Q : Type*) where
  | ready (q : Q)
  | seek (q : Q) (remaining : Fin (k+1))
  | stash (q : Q) (remaining : Fin (k+1)) (value : Symbol)
  | tag (q : Q) (remaining : Fin (k+1))
  | pushing (q : Q) (bit : Bool)
  | restore (q : Q)
  | value (q : Q)
  | write (q : Q) (value : Symbol)
  deriving Fintype

/-- Encode a Boolean by one of the two nonblank tape symbols. -/
def bit (b : Bool) : Symbol := if b then 2 else 1

variable {k : ℕ} {Q : Type*}

/-- Number of further stack separators to cross after reading this symbol. -/
def remaining (i : Fin (k+1)) (x : Symbol) : Fin (k+1) :=
  if x = 0 then ⟨i.val-1, by omega⟩ else i

/-- The physical two-tape instructions implementing the given stack table. -/
def rows (code : StackCode (Fin k) Q) : Control (Phase k Q)
  | .ready q, x, y =>
    match code q with
    | .push i .. | .pop i .. => .one (.next (.seek q i.castSucc) x 0 y 0)
    | .goto q' => .one (.next (.ready q') x 0 y 0)
    | .choose low high => .two (.next (.ready low) x 0 y 0) (.next (.ready high) x 0 y 0)
    | .halt b => .one (.halt b)
  | .seek q i, x, y =>
    if i.val = 0 then match code q with
      | .push _ b q' => .one (.next (.pushing q' b) x 1 y 0)
      | .pop _ f => if x = 0 then .one (.next (.restore (f none)) x 0 y 0)
        else .one (.next (.restore (f (some (x = 2)))) 0 2 y 0)
      | _ => .stop
    else .one (.next (.stash q (remaining i x) x) 0 2 y 1)
  | .stash q i x, a, _ => .one (.next (.tag q i) a 0 x 1)
  | .tag q i, x, _ => .one (.next (.seek q i) x 0 2 0)
  | .pushing q b, _, y => .one (.next (.restore q) (bit b) 0 y 0)
  | .restore q, x, y => if y = 0 then .one (.next (.ready q) x 0 y 0)
      else .one (.next (.value q) x 0 0 2)
  | .value q, x, y => .one (.next (.write q y) x 1 0 2)
  | .write q x, _, y => .one (.next (.restore q) x 0 y 0)

/-- Store the nearest saved symbol first. -/
def scratch (saved : List Symbol) : List Symbol :=
  saved.flatMap fun x => [2, x]

variable (code : StackCode (Fin k) Q)

theorem restore_run (q : Q) (saved data : List Symbol) :
    Runs (rows code) (3 * saved.length + 1) (.restore q) (tapeList data)
      (tapeList (scratch saved)) (.ready q) (tapeList (saved.reverse ++ data)) (tapeList []) := by
  induction saved generalizing data with
  | nil =>
    change Runs (rows code) 1 (.restore q) (tapeList data) (tapeList []) (.ready q) (tapeList data) (tapeList [])
    apply Runs.cons rfl
    rw [update_stay]
    exact .nil ..
  | cons x xs ih =>
    have h := ih (x :: data)
    simp only [scratch, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ] at *
    rw [show 3 * xs.length + 3 + 1 = ((3 * xs.length + 1 + 1) + 1) + 1 by omega]
    apply Runs.cons rfl
    simp only [update_stay, pop_cell]
    apply Runs.cons rfl
    simp only [left_for_push, pop_cell]
    apply Runs.cons rfl
    simpa only [replace_top, update_stay, cells_head] using h

/-- The byte stream of a block of consecutive stacks. -/
def fields (ss : List (List Bool)) : List Symbol :=
  ss.flatMap fun s => s.map bit ++ [0]

@[simp] theorem fields_cons (s : List Bool) (ss : List (List Bool)) :
    fields (s :: ss) = s.map bit ++ 0 :: fields ss := by simp [fields, List.append_assoc]

end RAMTape.StackCompiler

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputParametersBucket
section
/-!
# Computing a unary bucket size from the rounded binary exponent

The denominator is fixed in the finite control. For each nonempty block of at
most `q` input bits the machine doubles its unary output, using a third stack
temporarily. Every instruction reads or writes a single stack bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.InputBucket

/-- Stack labels for the logarithm marks, unary bucket, and temporary doubling stack. -/
inductive Port
  | src | out | tmp
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.src, .out, .tmp}, fun p => by cases p <;> simp⟩

/-- States that double the unary bucket once per block and count the remaining skips within a
block of size at most the fixed denominator. -/
inductive State (q : ℕ)
  | init | block | copy | pushFirst | pushSecond | restore | putBack | skip (r : Fin q) | done
  deriving DecidableEq, Fintype

/-- Start with one bucket mark and double its unary value once for every nonempty block of at
most the denominator’s number of input marks. -/
def code (q : ℕ) (hq : 0 < q) : StackCode Port (State q)
  | .init => .push .out true .block
  | .block => .pop .src (fun b => b.elim .done (fun _ => .copy))
  | .copy => .pop .out (fun b => b.elim .restore (fun _ => .pushFirst))
  | .pushFirst => .push .tmp true .pushSecond
  | .pushSecond => .push .tmp true .copy
  | .restore => .pop .tmp (fun b => b.elim (.skip ⟨q - 1, by omega⟩) (fun _ => .putBack))
  | .putBack => .push .out true .restore
  | .skip r => if r.val = 0 then .goto .block else
      .pop .src (fun b => b.elim .block (fun _ => .skip ⟨r.val - 1, by have := r.isLt; omega⟩))
  | .done => .halt true

/-- Represent the input, output, and scratch tallies of the bucket routine as stacks of true
bits. -/
def store (src out tmp : ℕ) : Stacks Port
  | .src => List.replicate src true
  | .out => List.replicate out true
  | .tmp => List.replicate tmp true

private theorem set_store (src out tmp v : ℕ) (k : Port) :
    Function.update (store src out tmp) k (List.replicate v true) = match k with
      | .src => store v out tmp
      | .out => store src v tmp
      | .tmp => store src out v := by
  cases k <;> funext j <;> cases j <;> simp [store]

variable {q : ℕ} (hq : 0 < q)

private theorem pop_src_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store (n + 1) a t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store (n + 1) a t) h

private theorem pop_src_zero {a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .src f) :
    StackStep (code q hq) s (store 0 a t) (f none) (store 0 a t) := by
  have he := StackStep.pop (s := store 0 a t) h
  change StackStep _ _ _ (f none) (Function.update (store 0 a t) .src (List.replicate 0 true)) at he
  simpa only [set_store] using he

private theorem pop_out_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .out f) :
    StackStep (code q hq) s (store n (a + 1) t) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n (a + 1) t) h

private theorem pop_tmp_succ {n a t : ℕ} {s : State q} {f}
    (h : code q hq s = .pop .tmp f) :
    StackStep (code q hq) s (store n a (t + 1)) (f (some true)) (store n a t) := by
  simpa only [store, List.replicate_succ, List.head?_cons, List.tail_cons, set_store]
    using StackStep.pop (s := store n a (t + 1)) h

private theorem push_tmp {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .tmp true s') :
    StackStep (code q hq) s (store n a t) s' (store n a (t + 1)) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .tmp (List.replicate (t+1) true)) at he
  simpa only [set_store] using he

private theorem push_out {n a t : ℕ} {s s' : State q} (h : code q hq s = .push .out true s') :
    StackStep (code q hq) s (store n a t) s' (store n (a + 1) t) := by
  have he := StackStep.push (s := store n a t) h
  change StackStep _ _ _ _ (Function.update (store n a t) .out (List.replicate (a+1) true)) at he
  simpa only [set_store] using he

private theorem copy_run (n a t : ℕ) :
    StackRuns (code q hq) (3*a+1) .copy (store n a t) .restore (store n 0 (t+2*a)) := by
  induction a generalizing t with
  | zero =>
    have he := StackStep.pop (s := store n 0 t) (show code q hq .copy = .pop .out _ from rfl)
    change StackStep (code q hq) _ _ .restore (Function.update (store n 0 t) .out (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ a ih =>
    have h := StackRuns.cons (pop_out_succ hq (show code q hq .copy = .pop .out _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushFirst = .push .tmp true _ from rfl))
      (StackRuns.cons (push_tmp hq (show code q hq .pushSecond = .push .tmp true _ from rfl))
      (ih (t + 1 + 1))))
    convert h using 1
    congr 1
    omega

private theorem restore_run (n a t : ℕ) :
    StackRuns (code q hq) (2*t+1) .restore (store n a t) (.skip ⟨q-1, by omega⟩) (store n (a+t) 0) := by
  induction t generalizing a with
  | zero =>
    have he := StackStep.pop (s := store n a 0) (show code q hq .restore = .pop .tmp _ from rfl)
    change StackStep (code q hq) _ _ (.skip ⟨q-1, by omega⟩)
      (Function.update (store n a 0) .tmp (List.replicate 0 true)) at he
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, set_store] using
      StackRuns.cons he (StackRuns.nil _ _)
  | succ t ih =>
    have h := StackRuns.cons (pop_tmp_succ hq (show code q hq .restore = .pop .tmp _ from rfl))
      (StackRuns.cons (push_out hq (show code q hq .putBack = .push .out true _ from rfl)) (ih (a+1)))
    convert h using 1
    congr 1
    omega

private theorem skip_run (r : Fin q) (n a : ℕ) : ∃ u ≤ r.val + 1,
    StackRuns (code q hq) u (.skip r) (store n a 0) .block (store (n-r.val) a 0) := by
  obtain ⟨r,hr⟩ := r
  induction r generalizing n with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    exact .cons (.goto (by simp [code])) (.nil ..)
  | succ r ih =>
    have hc : code q hq (.skip ⟨r+1,hr⟩) = .pop .src
        (fun b => b.elim .block (fun _ => .skip ⟨r, by omega⟩)) := by simp [code]
    cases n with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      simp only [Nat.zero_sub]
      exact .cons (pop_src_zero hq hc) (.nil ..)
    | succ n =>
      obtain ⟨u, hu, run⟩ := ih n (by omega)
      refine ⟨u+1, by simp at hu ⊢; omega, ?_⟩
      simpa using StackRuns.cons (pop_src_succ hq hc) run

private def rounds (k q : ℕ) := (k + (q - 1)) / q

private theorem rounds_zero (hq : 0 < q) : rounds 0 q = 0 := by
  simp only [rounds, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

private theorem rounds_succ (hq : 0 < q) (k : ℕ) : rounds (k+1) q = rounds (k - (q-1)) q + 1 := by
  unfold rounds
  by_cases h : q - 1 ≤ k
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) + (q - 1) = k := by omega
    rw [h₁, h₂, Nat.add_div_right _ hq]
  · have h₁ : k + 1 + (q - 1) = k + q := by omega
    have h₂ : k - (q - 1) = 0 := by omega
    rw [h₁, h₂, Nat.zero_add, Nat.add_div_right _ hq, Nat.div_eq_of_lt (by omega : k < q),
      Nat.div_eq_of_lt (by omega : q-1 < q)]

private theorem loop_run (k a : ℕ) : ∃ t ≤ (k+1)*(q+10)*(a * 2^rounds k q+1),
    StackRuns (code q hq) t .block (store k a 0) .done (store 0 (a * 2^rounds k q) 0) := by
  induction k using Nat.strong_induction_on generalizing a with
  | ind k ih =>
    cases k with
    | zero =>
      rw [rounds_zero hq, pow_zero, Nat.mul_one]
      refine ⟨1, Nat.succ_le_iff.mpr (by positivity), ?_⟩
      exact .cons (pop_src_zero hq (show code q hq .block = .pop .src _ from rfl)) (.nil ..)
    | succ k =>
      let r := k - (q-1)
      have hr : r < k+1 := by dsimp [r]; omega
      obtain ⟨s, hs, scan⟩ := skip_run hq ⟨q-1, by omega⟩ k (2*a)
      have hfirst := StackRuns.cons (pop_src_succ hq (show code q hq .block = .pop .src _ from rfl))
        (((copy_run hq k a 0).trans (by simpa using restore_run hq k 0 (2*a))).trans scan)
      obtain ⟨t,ht,run⟩ := ih r hr (2*a)
      have he : a*2^rounds (k+1) q = (2*a)*2^rounds r q := by
        rw [rounds_succ hq, pow_succ]; dsimp [r]; ring
      rw [he]
      refine ⟨_, ?_, hfirst.trans run⟩
      have hs' : s ≤ q := by change s ≤ q-1+1 at hs; omega
      let A := (2*a)*2^rounds r q+1
      have ha : a ≤ A := by
        have he' := Nat.mul_le_mul_left (2*a) (Nat.one_le_two_pow (n := rounds r q))
        dsimp [A]
        omega
      have hround : (3*a+1 + (2*(2*a)+1) + s + 1) ≤ (q+10)*A := by
        have h₁ := Nat.mul_le_mul_left 10 ha
        have h₂ := Nat.mul_le_mul_left q (by dsimp [A]; omega : 1 ≤ A)
        rw [Nat.add_mul]
        dsimp [A] at *
        omega
      have hremain : t ≤ (k+1)*(q+10)*A :=
        ht.trans (Nat.mul_le_mul_right A (Nat.mul_le_mul_right (q+10) (by omega)))
      calc
        _ ≤ (q+10)*A + (k+1)*(q+10)*A := Nat.add_le_add hround hremain
        _ = _ := by ring

/-- From initially empty work stacks, compute the unary bucket size and clear the input. -/
theorem bucket_run (q k : ℕ) (hq : 0 < q) :
    ∃ t ≤ (k+1)*(q+10)*(2^((k+(q-1))/q)+1)+1,
      StackRuns (code q hq) t .init (store k 0 0) .done (store 0 (2^((k+(q-1))/q)) 0) := by
  obtain ⟨t, ht, h⟩ := loop_run hq k 1
  simp only [Nat.one_mul, rounds] at ht h
  exact ⟨t+1, Nat.add_le_add_right ht 1,
    .cons (push_out hq (show code q hq .init = .push .out true _ from rfl)) h⟩

end RAMTape.InputBucket

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0087
section


-- SOURCE OAI.Computability.VPVNP.TensorFlattening
section
/-!
# Flattening across one tensor party

The row of the matrix is the basis index at the distinguished party and
the column consists of the basis indices at all other parties.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*}

/-- Column indices for the flattening at party `a`. -/
abbrev OtherBasis (a : J) (B : J → Type*) := (j : {j : J // j ≠ a}) → B j

/-- Combine one row index and one column index into a full tensor index. -/
def joinBasis [DecidableEq J] (a : J) {B : J → Type*} (x : B a) (y : OtherBasis a B) :
    (j : J) → B j := (Equiv.piSplitAt a B).symm (x, y)

@[simp] theorem joinBasis_self [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) : joinBasis a x y a = x := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply]

@[simp] theorem joinBasis_other [DecidableEq J] (a : J) {B : J → Type*}
    (x : B a) (y : OtherBasis a B) (j : {j : J // j ≠ a}) : joinBasis a x y j = y j := by
  simp [joinBasis, Equiv.piSplitAt_symm_apply, j.property]

/-- The matrix of a tensor across one party and its complement. -/
def flattening [DecidableEq J] (a : J) (T : Tensor k J) :
    Matrix (T.Basis a) (OtherBasis a T.Basis) k :=
  .of fun x y => T.coeff (joinBasis a x y)

section Rank

variable [DecidableEq J] [Fintype J] [Field k]

private theorem prod_separate (a : J) (f : J → k) :
    ∏ j, f j = f a * ∏ j : {j : J // j ≠ a}, f j := by
  rw [Fintype.prod_eq_mul_prod_compl a, Finset.prod_subtype _ (by simp : ∀ j, j ∈ ({a}ᶜ : Finset J) ↔ j ≠ a)]

/-- Applying local maps multiplies the flattening on the left and the right.
The right-hand matrix combines the local maps on the complementary parties. -/
theorem flattening_rank_mono (a : J) {T U : Tensor k J} (h : Restricts T U) :
    (flattening a U).rank ≤ (flattening a T).rank := by
  obtain ⟨L, hL⟩ := h
  let A : Matrix (U.Basis a) (T.Basis a) k := .of (L a)
  let B : Matrix (OtherBasis a T.Basis) (OtherBasis a U.Basis) k :=
    .of fun y z => ∏ j : {j : J // j ≠ a}, L j (z j) (y j)
  have heq : flattening a U = A * (flattening a T * B) := by
    ext x z
    change U.coeff (joinBasis a x z) = _
    rw [← hL]
    let f (b : (j : J) → T.Basis j) :=
      (∏ j, L j (joinBasis a x z j) (b j)) * T.coeff b
    unfold applyLocal
    convert_to! ∑ b, f b = _ using 2
    · ext
      simp
    rw [← (Equiv.piSplitAt a T.Basis).symm.sum_comp f, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    change (∏ j, L j (joinBasis a x z j) (joinBasis a i y j)) *
      T.coeff (joinBasis a i y) =
      L a x i * (T.coeff (joinBasis a i y) * ∏ j : {j : J // j ≠ a}, L j (z j) (y j))
    rw [prod_separate a]
    simp [mul_left_comm, mul_comm]
  rw [heq]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Parallel tensor factors flatten to the Kronecker product after regrouping
the two column index tuples. -/
theorem flattening_product_rank (a : J) (T U : Tensor k J) :
    (flattening a (tensorProduct T U)).rank =
      (Matrix.kronecker (flattening a T) (flattening a U)).rank := by
  let e := Equiv.arrowProdEquivProdArrow {j : J // j ≠ a}
    (fun j => T.Basis j) (fun j => U.Basis j)
  have heq : flattening a (tensorProduct T U) =
      (Matrix.kronecker (flattening a T) (flattening a U)).submatrix (Equiv.refl _) e := by
    ext x y
    change T.coeff (fun j => (joinBasis a x y j).1) * U.coeff (fun j => (joinBasis a x y j).2) =
      T.coeff (joinBasis a x.1 (fun j => (y j).1)) * U.coeff (joinBasis a x.2 (fun j => (y j).2))
    congr 2 <;> funext j <;> by_cases hj : j = a
    all_goals first | subst j; simp | simp [joinBasis, Equiv.piSplitAt_symm_apply, hj]
  rw [heq]
  exact Matrix.rank_submatrix _ _ _

/-- A zero coefficient array has zero flattening rank. -/
theorem flattening_zero_rank (a : J) (T : Tensor k J) (h : T.coeff = 0) :
    (flattening a T).rank = 0 := by
  have hz : flattening a T = 0 := by
    ext
    simp [flattening, h]
  rw [hz, Matrix.rank_zero]

/-- Flattening the simple unit gives a one-by-one matrix of rank one. -/
theorem flattening_unit_rank (a : J) : (flattening a (unit (k := k) (J := J))).rank = 1 := by
  let e := Equiv.equivPUnit (OtherBasis a (fun _ => PUnit))
  let M := (1 : Matrix PUnit PUnit k)
  have heq : flattening a (unit (k := k) (J := J)) = M.submatrix (Equiv.refl _) e := by
    ext x y
    change PUnit at x
    change 1 = M x (e y)
    simp [M]
  rw [heq]
  exact (Matrix.rank_submatrix M (Equiv.refl _) e).trans (by simp [M])

end Rank

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.TensorFlatteningSum
section
/-!
# Direct sums in one-party flattenings

Across a nontrivial cut, the pure columns form the block diagonal matrix of
the two summands. A column using both summands on the complementary parties
vanishes, so the full flattening and the block matrix have the same column span.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace WireTensor

variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J] [Nontrivial J]

omit [Fintype J] [Nontrivial J] in
private theorem joinBasis_map {B C : J → Type*} (f : ∀ j, B j → C j)
    (a : J) (x : B a) (y : OtherBasis a B) :
    joinBasis a (f a x) (fun j ↦ f j (y j)) = fun j ↦ f j (joinBasis a x y j) := by
  funext j
  by_cases hj : j = a
  · subst j
    simp
  · exact (joinBasis_other a _ _ ⟨j, hj⟩).trans
      (congrArg (f j) (joinBasis_other a x y ⟨j, hj⟩)).symm

private theorem flattening_directSum_pureColumn (a : J) (T U : Tensor k J)
    (y : OtherBasis a T.Basis ⊕ OtherBasis a U.Basis) :
    (flattening a (directSum T U)).col
        (y.elim (fun l j ↦ Sum.inl (l j)) (fun r j ↦ Sum.inr (r j))) =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).col y := by
  obtain ⟨b, hb⟩ := exists_ne a
  funext x
  rcases x with l | r <;> rcases y with l' | r'
  · change (directSum T U).coeff (joinBasis a (.inl l) (fun j ↦ .inl (l' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inl) a l l')).trans (directSum_coeff_inl T U _)
  · apply directSum_coeff_mixed T U _ (a := a) (b := b) (i := l) (l := r' ⟨b, hb⟩)
    · exact joinBasis_self a _ _
    · exact joinBasis_other a _ _ ⟨b, hb⟩
  · apply directSum_coeff_mixed T U _ (a := b) (b := a) (i := l' ⟨b, hb⟩) (l := r)
    · exact joinBasis_other a _ _ ⟨b, hb⟩
    · exact joinBasis_self a _ _
  · change (directSum T U).coeff (joinBasis a (.inr r) (fun j ↦ .inr (r' j))) = _
    exact (congrArg (directSum T U).coeff (joinBasis_map (C := (directSum T U).Basis)
      (fun _ ↦ Sum.inr) a r r')).trans (directSum_coeff_inr T U _)

/-- Mixed columns are zero, so deleting them from the direct-sum flattening
preserves its rank. -/
theorem flattening_directSum_rank_block (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank =
      (Matrix.fromBlocks (flattening a T) 0 0 (flattening a U)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun p : Submodule k ((T.Basis a ⊕ U.Basis a) → k) ↦ Module.finrank k p)
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨y, rfl⟩
  · rcases sum_assignment_cases (A := fun j : {j : J // j ≠ a} ↦ T.Basis j)
        (B := fun j ↦ U.Basis j) y with ⟨l, rfl⟩ | ⟨r, rfl⟩ | ⟨i, j, l, r, hi, hj⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inl l, (flattening_directSum_pureColumn a T U (.inl l)).symm⟩
    · exact Submodule.subset_span (R := k) (M := (T.Basis a ⊕ U.Basis a) → k)
        ⟨.inr r, (flattening_directSum_pureColumn a T U (.inr r)).symm⟩
    · have hz : (flattening a (directSum T U)).col y = 0 := by
        funext x
        apply directSum_coeff_mixed T U _ (a := i.1) (b := j.1) (i := l) (l := r)
        · exact (joinBasis_other a x y i).trans hi
        · exact (joinBasis_other a x y j).trans hj
      rw [hz]
      exact Submodule.zero_mem _
  · exact Submodule.subset_span (R := k) (M := (directSum T U).Basis a → k)
      ⟨_, flattening_directSum_pureColumn a T U y⟩

/-- Flattening rank is additive under direct sum when there are at least two parties. -/
theorem flattening_directSum_rank (a : J) (T U : Tensor k J) :
    (flattening a (directSum T U)).rank = (flattening a T).rank + (flattening a U).rank :=
  (flattening_directSum_rank_block a T U).trans (rank_fromBlocks_zero _ _)

end WireTensor

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortCorrect
section
/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

private theorem width_succ (b : ℕ) : 2 ^ (b + 1) = 2 * 2 ^ b := by
  rw [Nat.pow_succ, Nat.mul_comm]

private def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

/-- The Boolean block with `k` ones in the specified order. -/
def orderedBits (b : ℕ) (up : Bool) (k : ℕ) : Wires b Bool :=
  fun i ↦ if up then decide (2 ^ b - k ≤ i.val) else decide (i.val < k)

private theorem min_bool (x y : Bool) : min x y = (x && y) := by cases x <;> cases y <;> rfl
private theorem max_bool (x y : Bool) : max x y = (x || y) := by cases x <;> cases y <;> rfl

private theorem splitMin (b s k : ℕ) :
    (fun i ↦ min (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (k - 2 ^ b) := by
  funext i
  change min (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [min_bool, width_succ, pulse_and (Nat.pow_pos (by decide))]
  rfl

private theorem splitMax (b s k : ℕ) :
    (fun i ↦ max (lo (pulseBlock (b+1) s k) i) (hi (pulseBlock (b+1) s k) i)) =
      pulseBlock b s (min k (2 ^ b)) := by
  funext i
  change max (pulse (2 ^ (b+1)) s k i.val) (pulse (2 ^ (b+1)) s k (i.val + 2^b)) = _
  rw [max_bool, width_succ, pulse_or (Nat.pow_pos (by decide))]
  rfl

private theorem merge_pulse (b : ℕ) (up : Bool) (s k : ℕ) (hk : k ≤ 2 ^ b) :
    merge b up (pulseBlock b s k) = orderedBits b up k := by
  induction b generalizing k up with
  | zero =>
    funext i
    have hi : i.val = 0 := by have := i.isLt; simp at this; omega
    cases up <;> simp [merge, orderedBits, pulseBlock, pulse] <;> omega
  | succ b ih =>
    have hwidth := width_succ b
    have hsmall : k - 2 ^ b ≤ 2 ^ b := by omega
    have hlarge : min k (2 ^ b) ≤ 2 ^ b := min_le_right ..
    cases up <;> simp only [merge, lower, upper, Bool.false_eq_true, ite_false, ite_true,
      splitMin, splitMax, ih _ _ hsmall, ih _ _ hlarge]
    all_goals
      apply eq_of_halves <;> simp only [lo_join, hi_join]
      all_goals
        funext i
        have := i.isLt
        simp only [orderedBits, lo, hi, Bool.false_eq_true, ite_false, ite_true, decide_eq_decide]
        omega

private theorem bits_join_pulse (b k t : ℕ) (hk : k ≤ 2 ^ b) (ht : t ≤ 2 ^ b) :
    join (orderedBits b true k) (orderedBits b false t) =
      pulseBlock (b+1) (2 * 2 ^ b - (2 ^ b - k)) (k + t) := by
  funext i
  have hi := i.isLt
  have hw := width_succ b
  have hseg := pulse_of_segments (n := 2 ^ b) (a := 2 ^ b - k) (b := t)
    (Nat.sub_le ..) ht (i := i.val) (by omega)
  have hc : 2 ^ b - (2 ^ b - k) = k := by omega
  rw [hc] at hseg
  simp only [pulseBlock, hw, hseg, join, orderedBits, ite_true, Bool.false_eq_true, ite_false]
  split <;> rfl

/-- The network sorts every Boolean block into a single run of zeros and a
single run of ones in the requested order. -/
theorem sort_bits (b : ℕ) (up : Bool) (x : Wires b Bool) :
    ∃ k ≤ 2 ^ b, sort b up x = orderedBits b up k := by
  induction b generalizing up with
  | zero =>
    refine ⟨if x 0 then 1 else 0, ?_, ?_⟩
    · split <;> decide
    · funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this; omega)
      rw [hi]
      cases h : x 0 <;> cases up <;> simp [sort, orderedBits, h]
  | succ b ih =>
    obtain ⟨k, hk, h₀⟩ := ih true (lo x)
    obtain ⟨t, ht, h₁⟩ := ih false (hi x)
    have hkt : k + t ≤ 2 ^ (b + 1) := by have := width_succ b; omega
    refine ⟨k + t, hkt, ?_⟩
    rw [sort, h₀, h₁, bits_join_pulse b k t hk ht, merge_pulse _ _ _ _ hkt]

private theorem cut_mono {α : Type*} [LinearOrder α] (a : α) :
    Monotone (fun x ↦ decide (a ≤ x)) := by
  intro x y h
  exact Bool.le_iff_imp.mpr (by simpa using fun hax : a ≤ x ↦ hax.trans h)

/-- Batcher's ascending network sorts the entire block. -/
theorem sort_monotone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Monotone (sort b true x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b true x i ≤ a)
  have hmap := sort_map cut (cut_mono _) b true x
  obtain ⟨k, _, hbits⟩ := sort_bits b true (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hj.mpr (hi.trans (Nat.add_le_add_right hij k))

/-- Odd-numbered intermediate blocks are sorted in descending order. -/
theorem sort_antitone {α : Type*} [LinearOrder α] (b : ℕ) (x : Wires b α) :
    Antitone (sort b false x) := by
  intro i j hij
  let cut := fun a : α ↦ decide (sort b false x j ≤ a)
  have hmap := sort_map cut (cut_mono _) b false x
  obtain ⟨k, _, hbits⟩ := sort_bits b false (cut ∘ x)
  rw [hbits] at hmap
  have hi := congrFun hmap i
  have hj := congrFun hmap j
  simp [cut, orderedBits] at hi hj
  exact hi.mpr (lt_of_le_of_lt hij hj)

end RAMSort

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMSortedRecords
section
/-!
# Checking the reads after the addressed Batcher sort

The canonical call buckets supply `2^d` contiguous blocks, each of width
`4 * 2^e`. The globally addressed sorting layers permute these very records.
Consequently the predecessor check on the final array recovers the original
read semantics from the headers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

variable {w : ℕ}

/-- The padded records on the input wires. Outside the physical array the
wire function is extended by the empty slot. -/
def recordWires (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    ℕ → OrderedSlot (Word w) :=
  fun i => ⟨((canonicalRecordBlocks header (2^d) (2^e) rs).flatten[i]?).getD none⟩

private theorem record_block_width (e : ℕ) : 2 ^ (2 + e) = 4 * 2 ^ e := by
  rw [Nat.pow_add]

private theorem record_array_width (d e : ℕ) : 2 ^ ((2 + e) + d) = 2^d * (4 * 2^e) := by
  rw [Nat.pow_add, record_block_width, Nat.mul_comm]

/-- The finite input to the network is exactly the array produced by the
call buckets. Every comparison moves the full record. -/
theorem raw_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    List.ofFn (block ((2 + e) + d) 0 (recordWires header d e rs)) =
      (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.map OrderedSlot.mk := by
  have hlen := length_flatten_canonicalRecordBlocks header (Nat.two_pow_pos e) hcap hc
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, hlen, record_array_width]
  intro i _ hi
  simp only [List.length_map] at hi
  simp only [List.getElem_ofFn, block, recordWires, Nat.zero_mul, Nat.zero_add,
    List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map]

/-- Reading the aligned input block at site `v` uses precisely the records
from that site's canonical call bucket. -/
theorem block_recordWires (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (v : Fin (2^d)) :
    List.ofFn (block (2 + e) v.val (recordWires header d e rs)) =
      ((canonicalRecordBlocks header (2^d) (2^e) rs)[v.val]'(by
        simp [length_canonicalRecordBlocks])).map OrderedSlot.mk := by
  let rows := canonicalRecordBlocks header (2^d) (2^e) rs
  have hw : ∀ row ∈ rows, row.length = 2 ^ (2 + e) := by
    rw [record_block_width]
    exact canonicalRecordBlocks_width header (Nat.two_pow_pos e) hcap hc
  have hv : v.val < rows.length := by simp [rows, length_canonicalRecordBlocks]
  have hrow := hw rows[v.val] (List.getElem_mem hv)
  apply List.ext_getElem
  · exact List.length_ofFn.trans ((List.length_map ..).trans hrow).symm
  intro j hj hj'
  have hjW : j < 2 ^ (2 + e) := by simpa only [List.length_ofFn] using hj
  have hjrow : j < rows[v.val].length := hrow.symm ▸ hjW
  simp only [List.getElem_ofFn, List.getElem_map, block, recordWires]
  change ⟨(rows.flatten[v.val * 2 ^ (2 + e) + j]?).getD none⟩ = OrderedSlot.mk rows[v.val][j]
  rw [getElem?_flatten_rect hw hv hjW, List.getElem?_eq_getElem hjrow]
  rfl

/-- The five-word slots after the last addressed layer of the network. -/
def sortedRecords (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    List (Option (Record (Word w))) :=
  let b := (2 + e) + d
  (List.ofFn (block b 0 (runPhases b (recordWires header d e rs)))).map OrderedSlot.record

/-- Concatenate the final blocks scanned by the physical site validators,
retaining every padding slot. -/
theorem flatten_sorted_record_blocks (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    let h := 2 + e
    let output := runPhases (h + d) (recordWires header d e rs)
    (List.ofFn fun v : Fin (2^d) =>
      (List.ofFn (block h v.val output)).map OrderedSlot.record).flatten =
      sortedRecords header d e rs := by
  let h := 2 + e
  let output := runPhases (h + d) (recordWires header d e rs)
  simpa only [sortedRecords, List.map_flatten, List.map_ofFn, Function.comp_def] using
    congrArg (List.map OrderedSlot.record) (flatten_ofFn_blocks h d output)

/-- The physical ascending output contains exactly the original padded records. -/
theorem sortedRecords_perm (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    (canonicalRecordBlocks header (2^d) (2^e) rs).flatten.Perm (sortedRecords header d e rs) := by
  let b := (2 + e) + d
  let x := recordWires header d e rs
  have hp := ((sort_perm b true (block b 0 x)).symm).map OrderedSlot.record
  rw [show List.ofFn (block b 0 x) = _ from raw_recordWires header hcap hc] at hp
  have hid : OrderedSlot.record ∘ (@OrderedSlot.mk (Word w)) = id := rfl
  simpa only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, b, x, List.map_map,
    hid, List.map_id_fun, id_eq] using hp

/-- The physical output is in the paper's padded-key order. -/
theorem sortedRecords_sorted (header : ℕ → Word w) (d e : ℕ) (rs : List (Report w)) :
    (sortedRecords header d e rs).Pairwise fun x y => paddedKey x ≤ paddedKey y := by
  simp only [sortedRecords, block_runPhases, Nat.zero_mod, decide_true, List.pairwise_map,
    List.pairwise_ofFn]
  intro i j hij
  exact paddedKey_mono (sort_monotone _ _ hij.le)

/-- The local predecessor rule applied to the actual sorting-network output
accepts exactly the correct read guesses of the original RAM events. -/
theorem sortedRecords_read_check (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) :
    PaddedCheck none (sortedRecords header d e rs) ↔
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten :=
  (paddedCheck_iff_filter (sortedRecords_sorted ..) none).trans
    (padded_read_check (canonicalRecordBlocks_perm header hcap)
      (sortedRecords_perm header hcap hc) (sortedRecords_sorted ..))

end BurstRAM

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMMemoryMessages
section
/-!
# The memory checks in a single site's transcript

Starting with its own padded records, a site verifies its outgoing messages,
replays the sorting layers using the prescribed partners, and checks reads
against preceding slots. Together these independent checks enforce the true
memory semantics and uniquely determine all sorting and last-record fields.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open RAMMemory RAMSort

/-- Blocks of ordered record slots sent by each site at each cross-site sorting layer. -/
abbrev SortSends (h d w : ℕ) :=
  RAMLayout.Layer d → Fin (2 ^ d) → Wires h (OrderedSlot (Word w))

/-- All outgoing sorting blocks and the last sorted records passed along successor links for
the memory check. -/
@[ext] structure MemoryMessages (h d w : ℕ) where
  /-- Claimed outgoing record block for every site at every cross-site sorting layer. -/
  sortSends : SortSends h d w
  /-- Claimed last record sent to each succeeding site for checking the boundary of its sorted
  block. -/
  lastRecords : RAMBoundary.Sends (2 ^ d) (Word w)

variable {h d w : ℕ}

abbrev schedule (h d : ℕ) := phases (h + d) (h + d) le_rfl

/-- The final local block is computed from the local records and the incident
sort sends, with the receive for each cross-layer taken from its XOR partner. -/
def outputAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Wires h (Option (Record (Word w))) :=
  fun i => (replay v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input i).record

/-- The site passes its sorting-layer message checks and verifies its output reads using the
predecessor record at its block boundary. -/
def MemoryAt (m : MemoryMessages h d w) (v : Fin (2^d)) (input : Wires h (OrderedSlot (Word w))) :
    Prop :=
  checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ m.sortSends) input ∧
    RAMBoundary.checkAt (Nat.two_pow_pos h) m.lastRecords v (outputAt m v input)

/-- The site's block after running the full sorting network, with each ordered slot projected
to its optional memory record. -/
def sortedBlock (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) (v : Fin (2^d)) :
    Wires h (Option (Record (Word w))) :=
  fun i => (block h v.val (runPhases (h + d) x) i).record

/-- The genuine sorting messages and predecessor records, computed in their
order of use. -/
def actualMemoryMessages (h d : ℕ) (x : ℕ → OrderedSlot (Word w)) : MemoryMessages h d w where
  sortSends := (physicalFieldsEquiv.{0,0} h d _).symm (actual (schedule h d) x)
  lastRecords := RAMBoundary.actual (Nat.two_pow_pos h) (sortedBlock h d x)

/-- Local checks force both families of messages. The only remaining test is
the immediate-predecessor rule in the sorted array. -/
theorem memoryAt_iff (m : MemoryMessages h d w) (x : ℕ → OrderedSlot (Word w)) :
    (∀ v, MemoryAt m v (block h v.val x)) ↔
      m = actualMemoryMessages h d x ∧
      PaddedCheck none (RAMBoundary.flat (sortedBlock h d x)) := by
  constructor
  · intro hm
    have hc := fun v => (hm v).1
    have hout (v) : outputAt m v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    have hb := (RAMBoundary.checks_iff (Nat.two_pow_pos h) (sortedBlock h d x) m.lastRecords).mp
      (fun v => by change RAMBoundary.checkAt _ _ _ _; rw [← hout v]; exact (hm v).2)
    refine ⟨MemoryMessages.ext ?_ hb.2, hb.1⟩
    apply (physicalFieldsEquiv.{0,0} h d _).injective
    change _ = (physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)
    rw [Equiv.apply_symm_apply]
    exact fields_eq_actual _ _ x hc
  · rintro ⟨rfl, hb⟩
    let msg := actualMemoryMessages h d x
    have hc (v) : checks v (schedule h d) (physicalFieldsEquiv.{0,0} h d _ msg.sortSends)
        (block h v.val x) := by
      change checks v _ ((physicalFieldsEquiv.{0,0} h d _) ((physicalFieldsEquiv.{0,0} h d _).symm _)) _
      rw [Equiv.apply_symm_apply]
      exact checks_actual ..
    intro v
    refine ⟨hc v, ?_⟩
    have hout : outputAt msg v (block h v.val x) = sortedBlock h d x v := by
      funext i
      exact congrArg (fun f : Wires h (OrderedSlot (Word w)) => (f i).record)
        (replay_phases _ x hc v)
    change RAMBoundary.checkAt _ _ _ (outputAt msg v _)
    rw [hout]
    exact (RAMBoundary.checks_iff _ _ _).mpr ⟨hb, rfl⟩ v

/-- The memory transcript for the actual RAM record blocks. -/
theorem report_memoryAt_iff (header : ℕ → Word w) {d e : ℕ} {rs : List (Report w)}
    (hcap : RAMBuckets.cost Report.probes rs ≤ 2^d * 2^e)
    (hc : ∀ r ∈ rs, 1 + r.probes ≤ 2^e) (m : MemoryMessages (2+e) d w) :
    (∀ v, MemoryAt m v (block (2+e) v.val (recordWires header d e rs))) ↔
      m = actualMemoryMessages (2+e) d (recordWires header d e rs) ∧
      Correct (initialMemory (2^d) header) (rs.map Report.events).flatten := by
  rw [memoryAt_iff, ← sortedRecords_read_check header hcap hc]
  have hflat : RAMBoundary.flat (sortedBlock (2+e) d (recordWires header d e rs)) =
      sortedRecords header d e rs := by
    let x := runPhases ((2+e)+d) (recordWires header d e rs)
    have he := flatten_ofFn_blocks (2+e) d (fun i => (x i).record)
    unfold sortedRecords
    rw [List.map_ofFn]
    exact he
  rw [hflat]

end BurstRAM

end VPVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0072x13
section


-- SOURCE OAI.Computability.VPVNP.MatchClauses
section
/-! # Boolean flags for matching finite words

Each match flag is equivalent to a conjunction of prescribed bit values.
There is one binary implication per bit and one clause for the converse.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace HardnessCNF

open scoped Classical

variable {k : ℕ} {I : Type*} [Fintype I]

noncomputable def indices (I : Type*) [Fintype I] : List I :=
  (List.finRange _).map (Fintype.equivFin I).symm

@[simp] private theorem mem_indices (i : I) : i ∈ indices I := by
  simp [indices]
  exact (Fintype.equivFin I).symm.surjective i

@[simp] private theorem length_indices : (indices I).length = Fintype.card I := by
  simp [indices]

/-- Conjunction over a finite index type. -/
noncomputable def meetCNF (c : I → CNF k) : CNF k := (indices I).flatMap c

theorem satisfies_meetCNF (c : I → CNF k) (x : Fin k → Bool) :
    Satisfies (meetCNF c) x ↔ ∀ i, Satisfies (c i) x := by
  simp [Satisfies, meetCNF]
  aesop

theorem literalCount_meetCNF_const (c : I → CNF k) (n : ℕ) (hc : ∀ i, literalCount (c i) = n) :
    literalCount (meetCNF c) = Fintype.card I * n := by
  have h (s : List I) : literalCount (s.flatMap c) = s.length * n := by
    induction s with
    | nil => simp [literalCount]
    | cons i s ih =>
      change literalCount (c i ++ s.flatMap c) = (s.length + 1) * n
      rw [Nat.add_mul, Nat.one_mul, ← ih, ← hc i]
      simp [literalCount, Nat.add_comm]
  simpa [meetCNF] using h (indices I)

/-- A flag is set exactly when the payload bits match the specified word. -/
noncomputable def matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) : CNF k :=
  ((flag, true) :: (indices I).map (fun i => (bit i, !(target i)))) ::
    (indices I).map (fun i => [(flag, false), (bit i, target i)])

theorem satisfies_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool)
    (x : Fin k → Bool) :
    Satisfies (matchClauses flag bit target) x ↔ (x flag = true ↔ ∀ i, x (bit i) = target i) := by
  have hneg (i : I) : (x (bit i) = !target i) ↔ x (bit i) ≠ target i := by
    cases x (bit i) <;> cases target i <;> decide
  simp only [Satisfies, matchClauses, List.forall_mem_cons, List.forall_mem_map,
    List.exists_mem_cons_iff, mem_indices, forall_const, List.not_mem_nil, false_and,
    exists_false, or_false]
  have hreverse : (∃ l ∈ (indices I).map (fun i => (bit i, !target i)), x l.1 = l.2) ↔
      ∃ i, x (bit i) ≠ target i := by
    constructor
    · rintro ⟨_, hm, hx⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨i, (hneg i).mp hx⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, List.mem_map.mpr ⟨i, mem_indices _, rfl⟩, (hneg i).mpr hi⟩
  rw [hreverse]
  cases x flag <;> simp

theorem literalCount_matchClauses (flag : Fin k) (bit : I → Fin k) (target : I → Bool) :
    literalCount (matchClauses flag bit target) = 3 * Fintype.card I + 1 := by
  simp [literalCount, matchClauses, Function.comp_def, Nat.mul_comm]
  omega

end HardnessCNF

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.ExactOneClauses
section
/-!
# Exact-one clauses for a CNF verifier

Each clause selects one literal occurrence. Its selector requires that occurrence
to be true and all earlier occurrences to be false. Each implication uses one
filler bit in an exact-one triple. Pairs outside the triangular part of the table
receive a singleton constraint fixing their filler to false.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace ExactOne

open HardnessCNF
variable {k : ℕ}

/-- An exact-one constraint counts literal occurrences, including repetitions. -/
def Holds (φ : CNF k) (x : Fin k → Bool) : Prop :=
  ∀ c ∈ φ, c.countP (fun l => x l.1 == l.2) = 1

/-- A literal occurrence identified by its clause and its position within that clause. -/
abbrev Occ (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length)

/-- An ordered pair of literal occurrences in the same clause, including pairs with equal
positions. -/
abbrev PairOcc (φ : CNF k) := Σ c : Fin φ.length, Fin (φ[c].length) × Fin (φ[c].length)

/-- Variables of the exact-one encoding, partitioned into original data bits, occurrence
selectors, and pair fillers. -/
abbrev Slot (φ : CNF k) := Fin k ⊕ (Occ φ ⊕ PairOcc φ)

/-- Total number of Boolean variables in the exact-one encoding of the formula. -/
def width (φ : CNF k) := Fintype.card (Slot φ)

/-- Number the three kinds of exact-one variables by finite ordinals. -/
noncomputable def index (φ : CNF k) : Slot φ ≃ Fin (width φ) := Fintype.equivFin _

/-- Variable index in the exact-one encoding that carries the original Boolean variable `v`. -/
noncomputable def data (φ : CNF k) (v : Fin k) : Fin (width φ) := index φ (.inl v)

/-- Variable index marking occurrence `i` as the selected literal in clause `c`. -/
noncomputable def selector (φ : CNF k) (c : Fin φ.length) (i : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inl ⟨c,i⟩))

/-- Variable index for the filler attached to ordered positions `i,j` in clause `c`. -/
noncomputable def filler (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Fin (width φ) := index φ (.inr (.inr ⟨c,i,j⟩))

/-- Recover the original assignment from an assignment to the enlarged exact-one variable set. -/
noncomputable def original (φ : CNF k) (x : Fin (width φ) → Bool) : Fin k → Bool :=
  x ∘ data φ

/-- Bit required by selector `i` when testing occurrence `j ≤ i`. -/
def needed (φ : CNF k) (y : Fin k → Bool) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    Bool :=
  let l := φ[c][j]
  if j = i then y l.1 == l.2 else !(y l.1 == l.2)

/-- Clause of positive occurrence selectors requiring exactly one selected position in the
original clause. -/
noncomputable def selectorClause (φ : CNF k) (c : Fin φ.length) : List (Literal (width φ)) :=
  (List.finRange (φ[c].length)).map fun i => (selector φ c i, true)

/-- Exact-one constraint comparing a candidate selector at `i` with occurrence `j`, with a
filler bit making the choice canonical. -/
noncomputable def pairClause (φ : CNF k) (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    List (Literal (width φ)) :=
  let l := φ[c][j]
  if j ≤ i then [(selector φ c i, true), (data φ l.1, if j = i then !l.2 else l.2),
    (filler φ c i j, true)]
  else [(filler φ c i j, false)]

/-- The selector clause and all ordered-pair constraints for one clause of the original
formula. -/
noncomputable def rows (φ : CNF k) (c : Fin φ.length) : CNF (width φ) :=
  selectorClause φ c :: (List.finRange (φ[c].length)).flatMap fun i =>
    (List.finRange (φ[c].length)).map (pairClause φ c i)

/-- Polynomial-size exact-one CNF with original, selector and filler variables. -/
noncomputable def augment (φ : CNF k) : CNF (width φ) :=
  (List.finRange φ.length).flatMap (rows φ)

/-- Exactly one occurrence selector in clause `c` is true under assignment `x`. -/
noncomputable def selectedOnce (φ : CNF k) (x : Fin (width φ) → Bool) (c : Fin φ.length) : Prop :=
  (List.finRange (φ[c].length)).countP (fun i => x (selector φ c i)) = 1

private def exactlyOne {n : ℕ} (x : Fin n → Bool) (c : List (Literal n)) : Prop :=
  c.countP (fun l => x l.1 == l.2) = 1

private theorem exactlyOne_selector (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) : exactlyOne x (selectorClause φ c) ↔ selectedOnce φ x c := by
  simp [exactlyOne, selectorClause, selectedOnce, List.countP_map, Function.comp_def]

private theorem triple (a b f : Bool) :
    ((if f then 1 else 0) + (if !b then 1 else 0) + (if a then 1 else 0) = 1) ↔
      (a = true → b = true) ∧ f = (b && !a) := by
  cases a <;> cases b <;> cases f <;> decide

private theorem exactlyOne_pair (φ : CNF k) (x : Fin (width φ) → Bool)
    (c : Fin φ.length) (i j : Fin (φ[c].length)) :
    exactlyOne x (pairClause φ c i j) ↔
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  by_cases hji : j ≤ i
  · have complement :
        (x (data φ (φ[c][j]).1) == (if j = i then !(φ[c][j]).2 else (φ[c][j]).2)) =
          !(needed φ (original φ x) c i j) := by
      unfold needed original
      simp only [Function.comp_apply]
      split <;> cases h : x (data φ (φ[c][j]).1) <;> cases hp : (φ[c][j]).2 <;> rfl
    simp only [exactlyOne, pairClause, ite_eq_left hji, List.countP_cons, List.countP_nil,
      Nat.zero_add, complement, beq_iff_eq]
    exact triple _ _ _
  · cases hx : x (filler φ c i j) <;> simp [exactlyOne, pairClause, hji, hx]

/-- Exact-one satisfaction determines one selector per clause, forces the tested
literal or its negation when that selector is true, and determines every filler bit. -/
theorem holds_augment_iff (φ : CNF k) (x : Fin (width φ) → Bool) :
    Holds (augment φ) x ↔ (∀ c, selectedOnce φ x c) ∧ ∀ c i j,
      if j ≤ i then
        (x (selector φ c i) = true → needed φ (original φ x) c i j = true) ∧
        x (filler φ c i j) = (needed φ (original φ x) c i j && !(x (selector φ c i)))
      else x (filler φ c i j) = false := by
  change (∀ row ∈ augment φ, exactlyOne x row) ↔ _
  have hh : (∀ row ∈ augment φ, exactlyOne x row) ↔
      ∀ c, exactlyOne x (selectorClause φ c) ∧ ∀ i j, exactlyOne x (pairClause φ c i j) := by
    simp only [augment, rows, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_map, forall_exists_index, or_imp, forall_and]
    aesop
  rw [hh]
  simp only [exactlyOne_selector, exactlyOne_pair, forall_and]

end ExactOne

end VPVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.VPVNP.RAMTapeInputPorts
section
/-! # Stack registers of the length-independent physical input reader -/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape

/-- Input, working counters, and the four extracted data fields. Each stack
contains individual bits in head-first order. -/
inductive InputPort where
  | input | tmp | count | prefix | address | header | incident | addressCount | incidentCount | size
  deriving DecidableEq

instance : Fintype InputPort := derive_fintype% _

end RAMTape

end VPVNP
end Computability
end OAI
end
end
