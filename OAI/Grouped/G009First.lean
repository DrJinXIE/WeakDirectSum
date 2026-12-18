module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G004
public import OAI.Grouped.G002
public import OAI.Compact.P024
public import OAI.Fused.B0022
public import OAI.Compact.P021
public import OAI.Compact.P002
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.Grouped.G005
public import OAI.Compact.P015
public import Mathlib.FieldTheory.Finite.Valuation
public import OAI.Compact.P004
public import OAI.Grouped.G006
public import OAI.Fused.B0076x4
public import OAI.Fused.B0021
public import OAI.Compact.P031
public import OAI.Compact.P005
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Grouped.G007
public import Mathlib.Tactic.IntervalCases
public import OAI.Fused.B0104
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

-- CLEAN MODULE OAI.Compact.P030
section


-- ORIGINAL MODULE OAI.Fused.B0155x0
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankBox
section
/-! # Sparse records for the repeated paid-term tensor

Every junction of a fixed paid term has one private directory entry. The local
public list stages each incident lane with one strided equality and invokes the
directory entry at all occurrences with a single box record. The reported
positions are addresses of the actual table entries of the shortening identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Canonical enumeration of the distinct local addresses, including zero-valued rows. -/
noncomputable def entryID (t : e.Entry) : Fin (Fintype.card e.Entry) := Fintype.equivFin e.Entry t

/-- Tag an actual table read with its position in the full gadget directory. -/
def ids (position : e.Entry → ℕ) (a : Fin e.count) : (e.net a).Tables ℕ :=
  fun v z x => position ⟨a,v,z,x⟩

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- The number of one-copy lanes at this site. -/
noncomputable abbrev arity := ∑ r, widths (e.net a) v r

/-- One-copy private factor with a fixed position ID for every possible bit row. -/
noncomputable def tableFactor : Factor :=
  factor (e.net a) (ids e position a) v (laneOrder (e.net a) v) Fin.val

/-- All public rows of one repeated internal site, followed by its one private box invocation. -/
noncomputable def siteDirectory (copies : ℕ) : Directory :=
  let d := arity e a v
  let b := copies*d
  ⟨[[tableFactor e position a v]],
    stageRecords copies b (src (widths (e.net a) v) copies) ++ [.box 0 b copies d], []⟩

/-- A fixed number of records, independently of the histogram count. -/
theorem recordCount (copies : ℕ) :
    (siteDirectory e position a v copies).records.length = arity e a v + 1 := by
  simp [siteDirectory,stageRecords_length]

private theorem records_valid_iff (copies : ℕ) (bank : ℕ → Bool) :
    (∀ r ∈ (siteDirectory e position a v copies).records,
      r.Valid (siteDirectory e position a v copies).boxes bank) ↔
    ∀ r ∈ stageRecords copies (copies*arity e a v) (src (widths (e.net a) v) copies),
      r.Valid (siteDirectory e position a v copies).boxes bank := by
  simp only [siteDirectory,List.mem_append,List.mem_singleton]
  constructor
  · exact fun h r hr => h r (Or.inl hr)
  · intro h r hr
    rcases hr with hr | rfl
    · exact h r hr
    · simp [Record.Valid]

theorem terminalBound (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by
  obtain ⟨i,b⟩ := u
  cases b <;> simp [antipodalPosition]

/-- Actual incident bits at this site in the physical paid profile's cable assignment. -/
noncomputable def data (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    Fin (p a) → Fin (arity e a v) → Bool :=
  fun i k => bankLanes e.net antipodalPosition terminalBound p y a v i
    ((laneOrder (e.net a) v).symm k)

/-- The two consecutive regions of the canonical assignment, one cable-major and one copy-major. -/
noncomputable def siteBank (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) : ℕ → Bool :=
  let w := widths (e.net a) v
  stageBank (copies := p a) (inputBank w (data e a v p y)) (p a*arity e a v) (src w (p a))

/-- The physical incident data have exactly one extension across the two allocated regions. -/
theorem valid_unique (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    let dir := siteDirectory e position a v (p a)
    let w := widths (e.net a) v
    (∀ r ∈ dir.records, r.Valid dir.boxes (siteBank e a v p y)) ∧
    ∀ bank, (∀ (i : Fin (p a)) (k : Fin (arity e a v)),
        bank ((src w (p a) k).atBit i.val 0) = data e a v p y i k) →
      (∀ r ∈ dir.records, r.Valid dir.boxes bank) →
      ∀ t < (p a*arity e a v) + (p a*arity e a v), bank t = siteBank e a v p y t := by
  dsimp only
  let w := widths (e.net a) v
  let old := inputBank w (data e a v p y)
  let base := p a * arity e a v
  let dir := siteDirectory e position a v (p a)
  have hs := stageBank_valid old base (src w (p a)) (fun i k => src_lt w i k) dir.boxes
  refine ⟨(records_valid_iff e position a v (p a) _).2 hs.2, fun bank hbits hrows => ?_⟩
  apply stageBank_unique old bank base (src w (p a)) (fun i k => src_lt w i k) _ dir.boxes
  · exact (records_valid_iff e position a v (p a) _).1 hrows
  · intro t ht
    obtain ⟨i,k,rfl⟩ := src_cover w ht
    exact (hbits i k).trans (inputBank_read w _ i k).symm

private theorem visits (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences =
      List.ofFn (fun i : Fin copies => (⟨tableFactor e position a v,
        copies * arity e a v + i.val * arity e a v,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, siteDirectory, List.flatMap_append]
  rw [show (stageRecords copies (copies * arity e a v) (src (widths (e.net a) v) copies)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getD_cons_zero,
    List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The selected actual table address for one occurrence of the internal site. -/
noncomputable def selectedEntry (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment)
    (i : Fin (p a)) : e.Entry :=
  let lanes := bankLanes e.net antipodalPosition terminalBound p y a v i
  ⟨a,v,(fun u l => lanes (.inl ⟨u,l⟩)),(fun u l => lanes (.inr ⟨u,l⟩))⟩

/-- All observations of the staged directory are exactly the selected shortening-table IDs. -/
theorem observations (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    (siteDirectory e position a v (p a)).observations (siteBank e a v p y) =
      some (List.ofFn fun i => (false,some (position (selectedEntry e a v p y i)))) := by
  rw [Directory.observations,visits,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  let result (i : Fin (p a)) := (false,some (position (selectedEntry e a v p y i)))
  have h (i : Fin (p a)) : (tableFactor e position a v).observe (siteBank e a v p y)
        (p a * arity e a v + i.val * arity e a v) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    change stageBank (copies := p a) _ _ _
      (p a * arity e a v + i.val * arity e a v + ((laneOrder (e.net a) v) l).val) = _
    rw [Nat.add_assoc]
    simp only [stageBank, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left, packedBank_read,inputBank_read,data,Equiv.symm_apply_apply]
  change (List.finRange (p a)).mapM (fun i => (tableFactor e position a v).observe
    (siteBank e a v p y) (p a * arity e a v + i.val * arity e a v) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

/-- Evaluating those entry IDs gives the exact field-valued physical junction table. -/
theorem profile_read (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).read (e.profileTables j p first) y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), e.entry (selectedEntry e a v p y i) := rfl

/-- Per-site allocated bit count and privately expanded box visits, with no replication
of one-copy metadata. -/
theorem expandedCount (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences.length +
      ((copies*arity e a v) + (copies*arity e a v)) = copies * (1 + 2*arity e a v) := by
  rw [visits,List.length_ofFn]
  ring

end Packing.PaidBox

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchCheckPacked
section
/-! # Executable packed parse-block validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {m g n : ℕ}

/-- Decode each fixed-width record and reject the entire block on a range or padding failure. -/
def unpackRows (m g n : ℕ) : List Fields → Option (List (GrammarLabel (Fin m × Bool) (Fin g) n))
  | [] => some []
  | a :: as => match unpack m g n a, unpackRows m g n as with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- A decoded block recovers exactly the raw records, including every unused field. -/
theorem unpackRows_eq_some_iff {raw : List Fields}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    unpackRows m g n raw = some rs ↔ raw = rs.map pack := by
  induction raw generalizing rs with
  | nil => cases rs <;> simp [unpackRows]
  | cons a as ih =>
    cases h : unpack m g n a with
    | none =>
      cases rs with
      | nil => simp [unpackRows, h]
      | cons t ts =>
        have ne : a ≠ pack t := fun he => by rw [he, unpack_pack] at h; contradiction
        simp [unpackRows, h, ne]
    | some t =>
      have ha := (unpack_eq_some_iff.mp h).symm
      cases ht : unpackRows m g n as with
      | none =>
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          have ne : as ≠ vs.map pack := fun he => by rw [ih.mpr he] at ht; contradiction
          simp [unpackRows, h, ht, ne]
      | some ts =>
        have he := (ih.mp ht).symm
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          simp only [unpackRows, h, ht, List.map_cons,
            Option.some.injEq, List.cons.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨ha.symm, he.symm⟩
          · rintro ⟨hav, has⟩
            exact ⟨Option.some.inj (h.symm.trans (unpack_eq_some_iff.mpr hav)),
              Option.some.inj (ht.symm.trans (ih.mpr has))⟩

/-- Validate a guessed block, with all field, interval, address and root checks. -/
def checkPacked (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) : Bool :=
  (unpackRows m g n raw).any (check d h)

/-- Acceptance is exactly the existence of a valid parse block with these raw records. -/
theorem checkPacked_iff (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) :
    checkPacked m d h raw = true ↔
      ∃ rs : List (GrammarLabel (Fin m × Bool) (Fin g) n), raw = rs.map pack ∧ Valid d h rs := by
  rw [checkPacked, Option.any_eq_true]
  simp only [unpackRows_eq_some_iff, check_iff_valid]

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchChildValidity
section
/-! # Finite-index interface for the batched child lookups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n J : ℕ}

/-- An addressed read of a finite table succeeds precisely when a physical row with the
given index and label exists. This includes rejection beyond the last row. -/
theorem rootAt_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u k : ℕ) (h : H) :
    RootAt (List.ofFn rs) u k h ↔
      ∃ t : Fin J, t.val = u ∧ depth (rs t) = k ∧ state (rs t) = h := by
  constructor
  · rintro ⟨a, ha, hd, hs⟩
    obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp ha
    let t : Fin J := ⟨u, by simpa using hu⟩
    have he' : rs t = a := by simpa only [List.getElem_ofFn] using he
    exact ⟨t, rfl, he' ▸ hd, he' ▸ hs⟩
  · rintro ⟨t, rfl, hd, hs⟩
    refine ⟨rs t, ?_, hd, hs⟩
    exact List.getElem?_eq_some_iff.mpr ⟨by simp, by simp⟩

private theorem local_ofFn_iff (rs : Fin J → GrammarLabel V H n) (u : Fin J) :
    Local (List.ofFn rs) u.val (rs u) ↔ u.val+2*depth (rs u) < J ∧
      ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin J, t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  rcases hr : rs u with v | ⟨d,h,b,i,j⟩ <;>
    simp only [Local, List.length_ofFn, childRequests, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, and_true, forall_eq_or_imp, forall_eq, rootAt_ofFn_iff]
  simp

/-- The abstract preorder verifier on a fixed-length physical block is equivalent to the
pointwise format/interval/root checks and the batched lookup relation. -/
theorem valid_ofFn_iff (d : Fin n) (h : H) (rs : Fin (2*d.val+1) → GrammarLabel V H n) :
    Valid d h (List.ofFn rs) ↔
      (∀ u : Fin (2*d.val+1), u.val + 2*depth (rs u) < 2*d.val+1 ∧
        (u.val = 0 → depth (rs u) = d.val ∧ state (rs u) = h)) ∧
      ∀ u : Fin (2*d.val+1), ∀ q ∈ childRequests u.val (rs u),
        ∃ t : Fin (2*d.val+1), t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  have hlocal : (∀ u r, (List.ofFn rs)[u]? = some r → Local (List.ofFn rs) u r) ↔
      ∀ u : Fin (2*d.val+1), Local (List.ofFn rs) u.val (rs u) := by
    constructor
    · intro all u
      exact all _ _ (List.getElem?_eq_some_iff.mpr
        ⟨by simpa only [List.length_ofFn] using u.isLt, by simp only [List.getElem_ofFn]⟩)
    · intro all u r hr
      obtain ⟨hu, he⟩ := List.getElem?_eq_some_iff.mp hr
      let i : Fin (2*d.val+1) := ⟨u, by simpa using hu⟩
      have hi : rs i = r := by simpa only [List.getElem_ofFn] using he
      exact hi ▸ all i
  simp only [Valid, List.length_ofFn, true_and, hlocal, rootAt_ofFn_iff, local_ofFn_iff]
  constructor
  · rintro ⟨⟨root, hroot, hd, hs⟩, all⟩
    refine ⟨fun u => ⟨(all u).1, fun hu => ?_⟩, fun u => (all u).2⟩
    have he : u = root := Fin.ext (hu.trans hroot.symm)
    exact he ▸ ⟨hd, hs⟩
  · rintro ⟨rows, children⟩
    let z : Fin (2*d.val+1) := ⟨0, Nat.succ_pos _⟩
    exact ⟨⟨z, rfl, (rows z).2 rfl⟩, fun u => ⟨(rows u).1, children u⟩⟩

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitsQuery
section
/-! # Bijection of bit assignments with the parses counted by a coefficient query -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {m g n : ℕ}

/-- Decode each fixed-size record in a guessed list. A malformed record rejects the entire
list. -/
def readBlock (m g n : ℕ) (bs : List (BitSlot (recordWidth m g n) → Bool)) :
    Option (List (GrammarLabel (Fin m × Bool) (Fin g) n)) :=
  bs.mapM (fun b => unpack m g n (fieldsOfBits b))

/-- Successful word decoding permits precisely the canonical bit encodings, slot by slot. -/
theorem readBlock_eq_some_iff {bs : List (BitSlot (recordWidth m g n) → Bool)}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    readBlock m g n bs = some rs ↔ bs = rs.map packBits := by
  induction bs generalizing rs with
  | nil => cases rs <;> simp [readBlock]
  | cons b bs ih =>
    rw [readBlock, List.mapM_cons]
    change ((unpack m g n (fieldsOfBits b)).bind (fun t =>
      (readBlock m g n bs).bind (fun ts => some (t :: ts)))) = some rs ↔ _
    simp only [Option.bind_eq_some_iff, unpack_bits_iff, ih, Option.some.injEq]
    constructor
    · rintro ⟨t, rfl, ts, rfl, rfl⟩
      rfl
    · cases rs with
      | nil => simp
      | cons t ts =>
        rintro he
        obtain ⟨hb, hbs⟩ := List.cons.inj he
        exact ⟨t, hb, ts, hbs, rfl⟩

/-- The complete test on a fixed-length block of bit guesses. The same dummy-padded
multiset comparison is used for all tree shapes. -/
def CheckedBits (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) : Prop :=
  ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs ∧
    Matches d (fun i => (i,x i)) rs

/-- The raw bits in the physical slot of an ordered tree. -/
def treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool :=
  fun i => packBits ((encode d h p)[i.val]'((encode_length d h p).symm ▸ i.isLt))

/-- As a list the guessed block has exactly the bits of the preorder records. -/
theorem ofFn_treeBits (d : Fin n) (h : Fin g) (p : OrderedParse (Fin m × Bool) (Fin g) d.val) :
    List.ofFn (treeBits d h p) = (encode d h p).map packBits := by
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, treeBits]

/-- Guessing all `(2d−1)(2+6w)` node bits and enforcing the local and padded-leaf checks
counts each parse choice exactly once, including in positive characteristic. Here the
degree is one more than the layer `d.val`. -/
noncomputable def queryBitsEquiv (d : Fin n) (h : Fin g) (x : Fin m → Bool) :
    ParseChoice (Fin g) d x ≃
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} := by
  classical
  let f (a : ParseChoice (Fin g) d x) :
      {bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool // CheckedBits d h x bs} :=
    ⟨treeBits d h a.1, encode d h a.1, readBlock_eq_some_iff.mpr (ofFn_treeBits d h a.1),
      (queryEquiv d h x a).property⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    apply (queryEquiv d h x).injective
    apply Subtype.ext
    have he : treeBits d h a.1 = treeBits d h b.1 := congrArg Subtype.val e
    have hl : List.ofFn (treeBits d h a.1) = List.ofFn (treeBits d h b.1) := congrArg _ he
    rw [ofFn_treeBits, ofFn_treeBits] at hl
    exact Option.some.inj ((readBlock_eq_some_iff.mpr rfl).symm.trans (readBlock_eq_some_iff.mpr hl))
  · rintro ⟨bs, rs, hread, hvalid, hmatch⟩
    obtain ⟨a, ha⟩ := (queryEquiv d h x).surjective ⟨rs, hvalid, hmatch⟩
    have he : encode d h a.1 = rs := congrArg Subtype.val ha
    refine ⟨a, Subtype.ext ?_⟩
    apply List.ofFn_injective
    change List.ofFn (treeBits d h a.1) = List.ofFn bs
    rw [ofFn_treeBits, he, readBlock_eq_some_iff.mp hread]

/-- The forward map in the bit-level bijection is the preorder bit array. -/
theorem queryBitsEquiv_apply (d : Fin n) (h : Fin g) (x : Fin m → Bool)
    (p : ParseChoice (Fin g) d x) : (queryBitsEquiv d h x p).val = treeBits d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitSum
section
/-! # Lemma 2.3's weighted contraction over the actual guessed record bits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar BorderVNP.ParseRecords
open scoped Classical

variable {m g n r : ℕ}

/-- The bit-guess domain for `r` fixed-size blocks, before imposing any range, child,
or leaf constraints. -/
abbrev Guess (m g n r : ℕ) (d : Fin n) :=
  Fin r → Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool

/-- All the range, structure, and leaf conditions at once. -/
def Accepted (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) (bs : Guess m g n r d) : Prop :=
  ∀ i, CheckedBits d h (x i) (bs i)

/-- Count uses of one parameter by comparing its canonical record bits with the guessed
record at every slot. Sorting the same keys and counting each run yields this count. -/
noncomputable def uses (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) : ℕ :=
  ∑ i, (List.ofFn (bs i)).count (packBits t)

private theorem count_packed (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n))
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    (rs.map packBits).count (packBits t) = (rs.map (fun z => Finsupp.single z (1 : ℕ))).sum t := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, ih,
      List.count_cons, beq_iff_eq, packBits_injective.eq_iff]
    omega

/-- The count obtained from the raw record bits agrees with the grammar's occurrence
histogram for every tuple of accepted parses. -/
theorem uses_treeBits (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice (Fin g) d (x i)) (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d (fun i => treeBits d h (p i).1) t = counts d h x p t := by
  rw [uses, counts, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofFn_treeBits, count_packed, encode_histogram]

/-- A guessed batch is weighted by at most one unary polynomial factor for every
parameter and bit position in its total occurrence count. -/
noncomputable def bitWeight (d : Fin n) (bs : Guess m g n r d) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r*(2*d.val+1)+1)),
    if (uses d bs t).testBit j.val then X t ^ (2^j.val) else 1

/-- Contracting all raw record bits, rejecting malformed guesses and applying the unary
count-bit factors, gives exactly the product of the queried coefficients over the integers. -/
theorem product_eq_bit_sum (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
  let e : (∀ i, ParseChoice (Fin g) d (x i)) ≃ {bs // Accepted d h x bs} :=
    (Equiv.piCongrRight fun i => queryBitsEquiv d h (x i)).trans Equiv.subtypePiEquivPi.symm
  rw [product_eq_binary_weights]
  calc
    _ = ∑ p, bitWeight d (e p).val := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change _ = bitWeight d (fun i => treeBits d h (p i).1)
      simp only [bitWeight, uses_treeBits d h x p]
    _ = ∑ bs : {bs // Accepted d h x bs}, bitWeight d bs.val :=
      e.sum_comp (fun bs => bitWeight d bs.val)
    _ = ∑ bs : Guess m g n r d, if Accepted d h x bs then bitWeight d bs else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
      simp

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchBitCounts
section
/-! # Identifying the sorted-key counts with the raw bit contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open VPVNP BorderVNP.ParseRecords BorderVNP.ParseBatchCounts
open scoped Classical

variable {m g n r k : ℕ}

theorem count_ofFn_sum {A : Type*} [DecidableEq A] {N : ℕ} (v : Fin N → A) (a : A) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- Flattening all the block and slot addresses gives precisely the multiplicity used
by the end-marker count. The sort key may use any injective numbering of the table labels. -/
theorem uses_eq_useCount (d : Fin n) (bs : Guess m g n r d)
    (records : Fin r × Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hbits : ∀ i j, bs i j = packBits (records (i,j)))
    (key : GrammarLabel (Fin m × Bool) (Fin g) n ↪ Fin k)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    uses d bs t = useCount (key ∘ records) (key t) := by
  simp only [uses, useCount, Finset.card_filter, Fintype.sum_prod_type, count_ofFn_sum,
    hbits, packBits_injective.eq_iff, Function.comp_apply, key.injective.eq_iff]

end ParseBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchSpecializationParse
section
/-!
# Specialization of the actual universal parse table

A border circuit for an integral input polynomial puts its entire degree-component
vector in the closure of the table image over the algebraic closure of the ground
field. The degrees and binary coefficient heights needed in Section 9 come from
the integral parse counts of Section 2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Polynomial bound on the binary logarithm of the integral coordinate norm in
the table of degree `k + 1`, with `v` variables and gate budget `s`. -/
def tableHeightExponent (v k s : ℕ) : ℕ :=
  2 * k + (v + s + 1) * (2 * k) + v * (k + 1)

/-- Every entry of the universal coefficient map has parameter degree at most
twice the output degree minus one. -/
theorem table_degree_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    (table V k s e).totalDegree ≤ 2 * k + 1 :=
  coordinate_degree (Fin.last k) (0 : State V s) e.val

/-- The binary coefficient height bound follows from counting all ordered parses,
including the terms of the table for monomials with repeated variables. -/
theorem table_norm_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    coefficientNorm (table V k s e) ≤ 2 ^ tableHeightExponent (Fintype.card V) k s := by
  have h := coordinate_norm_le (Fin.last k) (0 : State V s) e.val
  rw [← intCast_coefficientNorm] at h
  have h' : coefficientNorm (table V k s e) ≤
      4 ^ k * (Fintype.card V + s + 1) ^ (2 * k) * Fintype.card V ^ (k + 1) := by
    simpa only [table, State, Fintype.card_fin, Fin.val_last] using Int.ofNat_le.mp h
  calc
    _ ≤ _ := h'
    _ ≤ 4 ^ k * (2 ^ (Fintype.card V + s + 1)) ^ (2 * k) *
          (2 ^ Fintype.card V) ^ (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
    _ = _ := by simp only [tableHeightExponent, pow_add, pow_mul]; norm_num

/-- A geometric border circuit over any ground field gives the image-closure
hypothesis of Section 9 with the integral coefficient vector of the input. -/
theorem tableClosure_of_borderApprox_int {F V : Type*} [Field F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s : ℕ)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k + 1) p ∈ imageClosure
      (polynomialImage (fun i => map (Int.castRingHom (AlgebraicClosure F)) (table V k s i))) := by
  have hc : (algebraMap F (AlgebraicClosure F)).comp (Int.castRingHom F) =
      Int.castRingHom (AlgebraicClosure F) := Subsingleton.elim _ _
  rw [BorderApprox, map_map, hc] at hp
  have h := geometricApprox_mem_tableClosure V hp
  simpa only [polynomialImage, coeffVector_map, eval_map] using h

/-- Explicit binary exponent for a prime preserving the universal table closure,
including an exclusion integer with `e`-bit absolute value. -/
noncomputable def tablePrimeExponent (V : Type*) [Fintype V] (k s e : ℕ) : ℕ :=
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  let d := 2 * k + 1
  primeExponent h d (separatingDegree h d) (tableHeightExponent (Fintype.card V) k s) e

/-- With a characteristic-zero border circuit, the entire reduced degree-component
vector lies in the image closure of the universal table at a prime avoiding the
fixed bad denominators. The same prime works for every infinite extension. -/
theorem exists_prime_preserving_tableClosure {F V : Type*} [Field F] [CharZero F] [Fintype V]
    (p : MvPolynomial V ℤ) (k s e : ℕ) (z : ℤ) (hz : z ≠ 0) (he : z.natAbs ≤ 2 ^ e)
    (hp : BorderApprox (k + 1) s (map (Int.castRingHom F) p)) :
    ∃ t : ℕ, t.Prime ∧ t ≤ 2 ^ tablePrimeExponent V k s e ∧ ¬ (t : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K t] [Infinite K],
        Int.castRingHom K ∘ coeffVector (k + 1) p ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (table V k s i))) :=
  exists_prime_preserving_imageClosure (E := AlgebraicClosure F) (table V k s)
    (coeffVector (k + 1) p) _ _ e z hz he (table_degree_le V k s) (table_norm_le V k s)
    (tableClosure_of_borderApprox_int p k s hp)

/-- The prime has polynomial bit length in the Section 9 parameter whenever
the number of variables, output degree, gate budget and exclusion bit length
are polynomially bounded in that parameter. -/
theorem polynomiallyBounded_tablePrimeExponent {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {k s e : ℕ → ℕ} (hv : PolynomiallyBounded fun n => Fintype.card (V n))
    (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) (he : PolynomiallyBounded e) :
    PolynomiallyBounded fun n => tablePrimeExponent (V n) (k n) (s n) (e n) := by
  have ht := (hv.add hs).add (.const 1)
  have hh := ((ht.mul hv).add (((hk.add (.const 1)).pow 2).mul (ht.pow 3))).of_le
    (fun n => parameter_count_le (V n) (k n) (s n))
  have h2 := (PolynomiallyBounded.const 2).mul hk
  have hd := h2.add (.const 1)
  have hb := (h2.add (ht.mul h2)).add (hv.mul (hk.add (.const 1)))
  exact polynomiallyBounded_perron_primeExponent hh hd.clog hb.clog he.clog

/-- A single polynomial bounds the prime bit length for all parse tables whose
individual numeric parameters are at most `M`. The table may be chosen
nonuniformly, and the sizes `M` need not run through all natural numbers. -/
theorem exists_uniform_tablePrimeExponent_bound :
    ∃ A C : ℕ, ∀ (V : Type*) [Fintype V] (k s e M : ℕ),
      Fintype.card V ≤ M → k ≤ M → s ≤ M → e ≤ M → tablePrimeExponent V k s e ≤ A * (M + 1) ^ C := by
  let states (M : ℕ) := M + M + 1
  let count (M : ℕ) := states M * M + (M + 1) ^ 2 * states M ^ 3
  let degree (M : ℕ) := 2 * M + 1
  let cost (M : ℕ) := primeExponent (count M) (degree M) (separatingDegree (count M) (degree M))
    (tableHeightExponent M M M) M
  have hi := PolynomiallyBounded.id
  have hs := (hi.add hi).add (.const 1)
  have hh := (hs.mul hi).add (((hi.add (.const 1)).pow 2).mul (hs.pow 3))
  have ht := (PolynomiallyBounded.const 2).mul hi
  have hcost : PolynomiallyBounded cost := polynomiallyBounded_perron_primeExponent hh
    (ht.add (.const 1)).clog ((ht.add (hs.mul ht)).add (hi.mul (hi.add (.const 1)))).clog hi.clog
  obtain ⟨A, C, hAC⟩ := hcost.exists_global_bound
  refine ⟨A, C, fun V _ k s e M hv hk hs he => LE.le.trans ?_ (hAC M)⟩
  let h := Fintype.card (GrammarLabel V (State V s) (k + 1))
  have hcard : h ≤ count M := (parameter_count_le V k s).trans (by dsimp [count, states]; gcongr)
  have hdeg : 2 * k + 1 ≤ degree M := by dsimp [degree]; omega
  have hsep : separatingDegree h (2 * k + 1) ≤ separatingDegree (count M) (degree M) := by
    dsimp [separatingDegree, RadicalCertificate.perronSimplexBound, RadicalCertificate.perronRadius]
    gcongr
    omega
  have hheight : tableHeightExponent (Fintype.card V) k s ≤ tableHeightExponent M M M := by
    dsimp [tableHeightExponent]
    gcongr
  change primeExponent h (2 * k + 1) (separatingDegree h (2 * k + 1)) _ _ ≤ _
  dsimp only [cost, primeExponent]
  gcongr

end ParseTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchPoleRatioEliminant
section
/-! # A bounded eliminant for a rational function on a finite parameter fiber

Apply the Macaulay minor to the equations obtained by adjoining the inverse of
the denominator. The bidegree bound is uniform in the number of fiber equations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem defined_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  obtain ⟨Q, hQ, hW, ht, he⟩ := generic_fiber_eliminant φ (ratioSystem g A B) (by omega : 3 ≤ d+1)
    (ratioSystem_totalDegree_le g A B hg hA hB) (ratioSystem_Wdegree_le g A B)
    (ratioSystem_tdegree_le g A B hgt hAt hBt) (finite_ratioSystem_parameters_of_domain φ g A B hfin)
  refine ⟨Q, hQ, hW, ht, fun x hx hden => ?_⟩
  obtain ⟨y, hy⟩ := (ratioSystem_solution_iff φ _ g A B).2 ⟨x, hx, hden, rfl⟩
  exact he _ y hy

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem finite_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  exact defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
    (hfin.subset fun _ h => h.1)

/-- A bounded eliminant when every point where the ratio is defined is a simple root.
Singular components of the cleared equations can have arbitrary dimension. -/
theorem nonsingular_fiber_ratio_eliminant {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
      (Matrix.of fun i j => eval₂ φ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  apply defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
  apply (finite_nonsingular_roots (fun i => map φ (g i))).subset
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [← eval₂_eq_eval_map] using hx.1 i
  · simpa only [pderiv_map, ← eval₂_eq_eval_map] using hsimple x hx.1 hx.2

/-- The equation produced over the geometric fiber holds in the arithmetic function
field itself, by injectivity of its embedding in the algebraic closure. -/
theorem nonsingular_fiber_ratio_eliminant_over_field {K L : Type*} [Field K] [Field L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
      ∀ x : Fin h → AlgebraicClosure L, (∀ i, eval₂ ψ x (g i) = 0) → eval₂ ψ x B ≠ 0 →
        (Matrix.of fun i j => eval₂ ψ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  let incl := algebraMap L (AlgebraicClosure L)
  obtain ⟨Q, hQ, hW, ht, hr⟩ := nonsingular_fiber_ratio_eliminant (incl.comp φ)
    g A B hd hg hA hB hgt hAt hBt hsimple
  refine ⟨Q, hQ, hW, ht, fun x hx hb => incl.injective ?_⟩
  have he (p : MvPolynomial (Fin h) (Polynomial K)) :
      eval₂ (incl.comp φ) (incl ∘ x) p = incl (eval₂ φ x p) :=
    (eval₂_comp_left incl φ x p).symm
  have hr' := hr (incl ∘ x) (fun i => (he _).trans ((congrArg incl (hx i)).trans (map_zero _)))
    (by rw [he]; exact (map_ne_zero_iff _ incl.injective).2 hb)
  rwa [Polynomial.hom_eval₂, map_div₀, ← he, ← he, map_zero]

/-- A polynomial exponent bounds the value-degree cutoff when the input degree has
at most `b+1` bits. The extra variable is the inverse of the denominator. -/
theorem ratioEliminant_width_le {h d b : ℕ} (hd : d ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) ≤ 2 ^ (((b+2) * (4*(h+3)) + 2) * (h+1)) := by
  let k := 4 * (h+3)
  have h₁ : d+1 ≤ 2 ^ (b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₂ : 2*(d+1) ≤ 2 ^ (b+2) := by rw [pow_succ' 2 (b+1)]; omega
  have hm : (2*(d+1))^k ≤ 2 ^ ((b+2)*k) := by
    rw [pow_mul 2 (b+2) k]
    exact Nat.pow_le_pow_left h₂ _
  have hn : d+1 ≤ 2 ^ ((b+2)*k) := by
    have hpos : 1 ≤ k := by dsimp [k]; omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hpos]))
  have hbase : (2*(d+1))^k + (d+1) + 1 ≤ 2 ^ ((b+2)*k + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos ((b+2)*k)
    omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _

/-- The parameter-degree cutoff also has polynomial bit length, including the input
parameter degree factor in the Macaulay determinant. -/
theorem ratioEliminant_parameterDegree_le {h d e b : ℕ} (hd : d ≤ 2 ^ b) (he : e ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) * e ≤ 2 ^ ((((b+2) * (4*(h+3)) + 2) * (h+1)) + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ratioEliminant_width_le hd) he

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchCurveBoxEliminants
section
/-! # Bounded eliminants for all the coordinate functions and box tests

The denominator always contains the Jacobian. Its nonvanishing removes the
singular components before elimination. Coordinate eliminants use `xᵢJ/J`,
and box eliminants use the explicitly cleared `tʲxᵅ/J`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

private theorem chart_ratio_eliminant (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (A U : MvPolynomial (Option (Fin h)) E)
    (d : ℕ) (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : (U * boxJacobian g).totalDegree ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hden : eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (U * boxJacobian g) ≠ 0) :
    let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x)
    ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (v A / v (U * boxJacobian g)) = 0 := by
  let T := optionEquivRight E (Fin h)
  let B := U * boxJacobian g
  let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
  have simple (y : Fin h → AlgebraicClosure L) (hy : eval₂ ψ y (T B) ≠ 0) :
      (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))).det ≠ 0 := by
    let v := eval₂Hom (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y)
    have hden' : v (U * boxJacobian g) ≠ 0 :=
      fun hz => hy ((eval_parameter_coefficients ψ y B).trans hz)
    rw [map_mul, eval_boxJacobian] at hden'
    have e : (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))) =
        chartJacobian (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y) g := by
      ext i j
      rw [Matrix.of_apply, parameter_pderiv, eval_parameter_coefficients]
      rfl
    rw [e]
    exact right_ne_zero_of_mul hden'
  obtain ⟨Q, hQ, hW, hD, ha⟩ := nonsingular_fiber_ratio_eliminant_over_field φ (fun i => T (g i))
    (T A) (T B) hd (fun i => (parameter_totalDegree_le _).trans (hg i))
    ((parameter_totalDegree_le A).trans hA) ((parameter_totalDegree_le B).trans hB)
    (fun i m => (parameter_coeff_natDegree_le _ m).trans (hg i))
    (fun m => (parameter_coeff_natDegree_le A m).trans hA)
    (fun m => (parameter_coeff_natDegree_le B m).trans hB) (fun y _ => simple y)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  have hAx := ha x (fun i => (eval_parameter_coefficients φ x (g i)).trans (hx i))
    (fun e => hden ((eval_parameter_coefficients φ x B).symm.trans e))
  rwa [eval_parameter_coefficients φ x A, eval_parameter_coefficients φ x B] at hAx

/-- The affine coordinates of a nonsingular solution satisfy bivariate
eliminants with bounded degrees in both the coordinate and the parameter. -/
theorem chart_coordinate_eliminants (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (d : ℕ) (hd : 2 ≤ d)
    (hS : (∑ j, (g j).totalDegree) + 1 ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hJ : eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (boxJacobian g) ≠ 0) :
    ∀ i : Fin h, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (x i) = 0 := by
  intro i
  let A := X (some i) * boxJacobian g
  have hg (j) : (g j).totalDegree ≤ d := (Finset.single_le_sum
    (fun l _ => Nat.zero_le (g l).totalDegree) (Finset.mem_univ j)).trans (Nat.le_succ _ |>.trans hS)
  have hA : A.totalDegree ≤ d := (totalDegree_mul ..).trans (by
    rw [totalDegree_X, Nat.add_comm]
    exact (Nat.add_le_add_right (boxJacobian_degree g) 1).trans hS)
  have hB : (1 * boxJacobian g).totalDegree ≤ d := by
    simpa using (boxJacobian_degree g).trans (Nat.le_succ _ |>.trans hS)
  obtain ⟨Q, hQ, hW, hD, hr⟩ := chart_ratio_eliminant φ g A 1 d hd hg hA hB x hx (by simpa using hJ)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  rwa [one_mul, show A = X (some i) * boxJacobian g from rfl, map_mul, eval₂Hom_X',
    Option.elim_some, mul_div_cancel_right₀ _ hJ] at hr

/-- A uniform degree bound for the cleared coordinate and box quotients. -/
def boxEliminantInputDegree (h H S : ℕ) : ℕ := 2 + H + h * H + S

/-- Coordinate and ratio eliminants at one actual simple root, over the coefficient
field of the equations. Both degree bounds are independent of the chosen root. -/
theorem chart_box_eliminants (φ : Polynomial E →+* L) (t : Lˣ) (ht : φ Polynomial.X = t)
    (x : Fin h → L) (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det ≠ 0) :
    let S := ∑ i, (g i).totalDegree
    let d := boxEliminantInputDegree h H S
    let C := eliminantWidth (h+1) (d+1)
    let J := (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det
    (∀ i : Fin h, ∃ R : Polynomial (Polynomial E), R ≠ 0 ∧ R.natDegree ≤ C ∧ R.eval₂ φ (x i) = 0) ∧
    (∀ e : {a : Exponent (Fin h) // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ C*d) ∧
      Q.eval₂ φ ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) / J) = 0) := by
  let S := ∑ i, (g i).totalDegree
  let d := boxEliminantInputDegree h H S
  let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x)
  have hd : 2 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hS : S + 1 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hg (i) : (g i).totalDegree ≤ d := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (g j).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ S |>.trans hS)
  have hx' : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0 :=
    ht ▸ hx
  have hjv : v (boxJacobian g) ≠ 0 := by
    change eval₂Hom _ _ (boxJacobian g) ≠ 0
    rw [eval_boxJacobian]
    exact hJ
  dsimp only
  constructor
  · intro i
    obtain ⟨Q, hQ, hW, _, hr⟩ := chart_coordinate_eliminants φ g d hd hS x hx' (ht ▸ hjv) i
    exact ⟨Q, hQ, hW, hr⟩
  · intro e
    let U : MvPolynomial (Option (Fin h)) E := X none ^ (-(e.val none)).toNat
    have hA : (boxNumerator (E := E) e.val).totalDegree ≤ d :=
      (boxNumerator_degree _ e.property).trans (by simp only [Fintype.card_fin]; dsimp [d, boxEliminantInputDegree]; omega)
    have hB : (U * boxJacobian g).totalDegree ≤ d := (boxDenominator_degree _ _ e.property).trans (by
      dsimp [d, boxEliminantInputDegree, S]; omega)
    obtain ⟨Q, hQ, _, hD, hr⟩ := chart_ratio_eliminant φ g (boxNumerator e.val) U d hd hg hA hB x hx'
      (by rw [ht, map_mul]; apply mul_ne_zero _ hjv; simp [U])
    refine ⟨Q, hQ, fun k _ => hD k, ?_⟩
    rw [ht] at hr
    exact (eval_boxRatio (φ.comp Polynomial.C) (t : L) x g e.val) ▸ hr

end Branch

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchAffineRows
section


/-! # The selected affine slice rows on the graph deformation

Clear each degree-one graph slice in the original parameters, evaluate the chosen
target on the generic component, and obtain the actual roots and nonzero Jacobian
in those parameters. The fiber and the affine equations use the same slice polynomials.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m d : ℕ}

/-- Graph-coordinate numerators in the original affine parameters. -/
noncomputable def affineGraphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim affineChartDen (fun i => Y i * affineChartDen k)

/-- Numerator of a degree-one graph slice expressed in the original affine parameters. -/
noncomputable def affineSlice (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) : MvPolynomial (Fin m) K :=
  clearedSubstitution (affineChartDen k) (affineGraphNums Y k) 1 row

/-- A linear graph slice gives an affine numerator of degree at most `d + 1`. -/
theorem affineSlice_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (hr : row.totalDegree ≤ 1) : (affineSlice Y k row).totalDegree ≤ d+1 := by
  have hd := (affineChart_degrees (K := K) k).1
  have hn (j) : (affineGraphNums Y k j).totalDegree ≤ d+1 := by
    cases j with
    | inl l => exact (affineChart_degrees (K := K) l).1.trans (by omega)
    | inr i => exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) hd)
  simpa only [affineSlice, one_mul] using clearedSubstitution_degree (affineChartDen k)
    (affineGraphNums Y k) (hd.trans (by omega)) hn row hr

/-- The graph map whose fiber at `v` is the deformation (9.1) at generic `t`. -/
noncomputable def displacementMap (k : Option (Fin m)) (t : T)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (i : Fin m) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl (chartIndex k i)) + C t⁻¹ * map (algebraMap K T) (D i)

private theorem mapDegree (p : MvPolynomial I K) :
    (map (algebraMap K T) p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ (algebraMap K T).injective]

/-- Select the finite advice-field target for the specified degree-one graph rows. -/
theorem choose_affine_slice_target (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K] [IsAlgClosed K]
    [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    let s := m*(2*(d+1))
    ∃ E : IntermediateField E₀ K, Finite E ∧ Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d (d+1)) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T), eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q : MvPolynomial (Option (Fin m) ⊕ I) T,
          graphChartMap (fun i => map (algebraMap K T) (Y i)) k
            (aeval (displacementMap k t D) f - affineChartException k t A s * q) = 0 := by
  let t := algebraMap (Polynomial K) T Polynomial.X
  have hψ (i) : (displacementMap k t D i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) _)
    exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C, zero_add, mapDegree] using hD i)
  exact exists_good_affine_target E₀ (fun i => map (algebraMap K T) (Y i)) k
    (fun i => (mapDegree (T := T) _).trans_le (hY i)) (fun i => affineSlice Y k (D i))
    (by omega) (fun i => affineSlice_degree Y k _ hY (hD i)) (displacementMap k t D) hψ

private theorem aeval_map_tower {σ : Type*} (x : σ → L) (p : MvPolynomial σ K) :
    aeval x (map (algebraMap K T) p) = aeval x p := by
  rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
  rfl

private theorem root_finite_chart (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (φ : ChartRing Y k →ₐ[K] L) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (hd : φ (chartRatio Y k none) ≠ 0) :
    let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
    let x := chartParameters Y k φ
    ∀ j, z j * aeval x (affineChartDen (K := K) k) = aeval x (affineGraphNums Y k j) := by
  intro z x
  have hgen : chartRatio Y k k = 1 := by
    apply Subtype.ext
    change aeval (graphValues Y k) (X (.inl k)) = 1
    rw [aeval_X]; exact div_self hk
  have hkey : z (.inl k) = 1 := by change φ (chartRatio Y k k) = 1; rw [hgen, map_one]
  have hx (i) : z (.inl (some i)) / z (.inl none) = x i := rfl
  have hden : aeval x (affineChartDen (K := K) k) = (z (.inl none))⁻¹ := by
    cases k with
    | none => simp [affineChartDen, hkey]
    | some j => rw [affineChartDen, Option.elim_some, aeval_X, ← hx, hkey, one_div]
  intro j
  cases j with
  | inl j =>
    rw [hden]
    cases j with
    | none => exact (mul_inv_cancel₀ hd).trans (map_one _).symm
    | some j => simpa only [affineGraphNums, Sum.elim_inl, affineChartDen, Option.elim_some,
        aeval_X, ← div_eq_mul_inv] using hx j
  | inr i =>
    change φ (chartOutput Y k i) * _ = aeval x (Y i * affineChartDen k)
    rw [map_mul, chartOutput_specializes Y k φ hd i]

/-- At every generic component root of the graph deformation the affine row equations
vanish and their actual Jacobian is invertible. -/
theorem affine_slice_component_root [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (hk : homogeneousParameters (Fin m) K k ≠ 0)
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (t : T) (ht : t ≠ 0)
    (v : Fin m → T) (f : MvPolynomial (Fin m) T) (hv : eval v f ≠ 0)
    (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f -
        affineChartException k t (fun i => map (algebraMap K T) (affineSlice Y k (D i))) (m*(2*(d+1))) * q) = 0)
    (φ : ChartRing Y k →ₐ[K] L)
    (hroot : ∀ i, φ ((graphChartAlgHom Y k).rangeRestrict (D i)) +
      algebraMap T L t * (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L (v i)) = 0) :
    φ (chartRatio Y k none) ≠ 0 ∧
      let x := chartParameters Y k φ
      let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
      (∀ i, aeval x (affineRow k t A v i) = 0) ∧
      (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let z := Sum.elim (fun j => φ (chartRatio Y k j)) (fun i => φ (chartOutput Y k i))
  let x := chartParameters Y k φ
  let A (i) := map (algebraMap K T) (affineSlice Y k (D i))
  have hmap : aeval (R := K) z = φ.comp (graphChartAlgHom Y k).rangeRestrict := by
    ext j
    rw [aeval_X, AlgHom.comp_apply]
    cases j <;> rfl
  have hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom := by
    intro p hp
    change aeval z p = 0
    rw [hmap, AlgHom.comp_apply]
    have h : (graphChartAlgHom Y k).rangeRestrict p = 0 := by
      apply Subtype.ext
      change (graphChartAlgHom Y k).toRingHom p = 0
      rwa [graphChartAlgHom_toRingHom]
    rw [h, map_zero]
  have hr (i) : aeval z (D i) + algebraMap T L t * (z (.inl (chartIndex k i)) - algebraMap T L (v i)) = 0 := by
    rw [hmap, AlgHom.comp_apply]
    exact hroot i
  have hψ (i) : aeval z (displacementMap k t D i) = algebraMap T L (v i) := by
    simp only [displacementMap, map_add, map_mul, aeval_X, aeval_C, map_inv₀, aeval_map_tower]
    have hn := (map_ne_zero_iff (algebraMap T L) (algebraMap T L).injective).mpr ht
    field_simp [hn]
    linear_combination hr i
  have hJ := affineDisplacementJacobian_degree k t A (d := d+1) (by omega)
    (fun i => (mapDegree (T := T) _).trans_le (affineSlice_degree Y k _ hY (hD i)))
  obtain ⟨hd, hreg⟩ := good_affine_target_nonsingular Y k t A _ hJ _ f q he z hz v hv hψ
  have hchart := root_finite_chart Y k φ hk hd
  have ha (i) : aeval x (affineSlice Y k (D i)) = aeval z (D i) * aeval x (affineChartDen (K := K) k) := by
    rw [affineSlice, eval_clearedSubstitution x z _ _ hchart _ (hD i), pow_one]
  have hu (i) : z (.inl (chartIndex k i)) * aeval x (affineChartDen (K := K) k) =
      aeval x (affineChartDen (K := K) (chartIndex k i)) := hchart (.inl (chartIndex k i))
  have hconstant (j) : aeval (R := T) x (affineChartDen j) = aeval (R := K) x (affineChartDen j) := by
    cases j <;> simp [affineChartDen]
  have roots (i) : aeval x (affineRow k t A v i) = 0 := by
    simp only [affineRow, map_sub, map_add, map_mul, aeval_C, A, aeval_map_tower, ha, hconstant]
    change _ + _ * aeval (R := T) x (affineChartDen (chartIndex k i)) - _ = 0
    rw [hconstant, ← hu]
    linear_combination aeval x (affineChartDen (K := K) k) * hr i
  exact ⟨hd, roots, hreg roots⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveBoxOrder
section


/-!
# The pole cutoff for the completed arithmetic branch

Every concrete finite test of Lemma 10.1 satisfies one pole bound, computed
from the equation degrees and the box radius. The cutoff applies to a simple
root on a possibly reducible fiber. Its binary length grows polynomially in
the coordinate count and the binary lengths of the input degree bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Uniform pole cutoff in terms of the number of coordinates, the radius,
and the sum of the equation degrees. -/
def chartBoxPoleBudget (h H S : ℕ) : ℕ :=
  let d := boxEliminantInputDegree h H S
  let C := eliminantWidth (h+1) (d+1)
  C * d * C ^ h

/-- At a nonsingular root of the given chart system, all box tests times `dt/J`
have order bounded below by the explicit budget. The estimate applies in the
DVR completion used for the residue and permits poles of the individual coordinates. -/
theorem nonsingular_box_test_order {E L β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [IsScalarTower E (Polynomial E) L]
    [Algebra (FractionRing (Polynomial E)) L] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime] [CharP V p]
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)] [Algebra (ZMod p) E]
    (s : V) (hs : Irreducible s) (t : Lˣ) (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X)
    (h0 : (t : L) ∈ V.nonunits) {h : ℕ} (x : Fin h → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ) (B : Basis β (ZMod p) E)
    (hx : ∀ i, MvPolynomial.eval₂Hom (algebraMap E L) (fun j => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E L) (fun j => j.elim (t : L) x) g).det ≠ 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β (Fin h) H, -((chartBoxPoleBudget h H (∑ j, (g j).totalDegree) : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) *
        (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let φ₀ := algebraMap (Polynomial E) L
  let d := boxEliminantInputDegree h H (∑ j, (g j).totalDegree)
  let C := eliminantWidth (h+1) (d+1)
  have hφ : φ₀.comp Polynomial.C = algebraMap E L := (IsScalarTower.algebraMap_eq E (Polynomial E) L).symm
  obtain ⟨hRs, hQ⟩ := chart_box_eliminants φ₀ t ht.symm x g H (hφ ▸ hx) (hφ ▸ hJ)
  choose R hne hC hr using hRs
  have root (i) : Polynomial.aeval (x i)
      ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq (Polynomial E) (FractionRing (Polynomial E)) L]
    exact hr i
  have hp := box_test_pole_bound V p s hs t ht h0 x R hgen hne root C hC g H (C*d) B (hφ ▸ hQ)
  simpa only [Fintype.card_fin, chartBoxPoleBudget, d, C] using hp

/-- The first admissible cardinality power has a polynomial binary-length bound
in the field-cardinality bits, input-degree bits, and number of coordinates. -/
theorem chart_box_pin_power_bits {q k h H S a b : ℕ} (hk : k ≤ 2 ^ a)
    (hd : boxEliminantInputDegree h H S ≤ 2 ^ b)
    (hq : q ≤ k * max (chartBoxPoleBudget h H S) 1) :
    let c := ((b+2) * (4*(h+3)) + 2) * (h+1)
    Nat.clog 2 q ≤ a + (c+b) + c*h := by
  let d := boxEliminantInputDegree h H S
  exact pin_power_bit_bound hk (ratioEliminant_parameterDegree_le (h := h) (d := d) hd hd)
    (ratioEliminant_width_le (h := h) hd) hq

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchAffineDescent
section


/-! # The equations over the finite advice field

The construction of the cleared rows commutes with scalar extension, so the curve
equations over the constant closure descend to the common finite advice field. The
equations in the affine variables and deformation parameter have total degree at most
the table degree plus two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I σ K T : Type*} [Field K] [Field T] {m d : ℕ}

/-- Clearing chart numerators is compatible with every field embedding, at the same
prescribed denominator exponent. -/
theorem map_clearedSubstitution (f : K →+* T) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) :
    map f (clearedSubstitution den num e p) =
      clearedSubstitution (map f den) (fun i => map f (num i)) e (map f p) := by
  classical
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, map_C,
    support_map_of_injective p f.injective, coeff_map]

/-- Every advice-field affine row numerator maps to the identical numerator over the
ambient constants. -/
theorem map_affineSlice (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) :
    map f (affineSlice Y k row) = affineSlice (fun i => map f (Y i)) k (map f row) := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineGraphNums Y k j) = affineGraphNums (fun i => map f (Y i)) k j := by
    cases j <;> simp [affineGraphNums, hd]
  rw [affineSlice, map_clearedSubstitution, hd, funext hn]
  rfl

/-- The actual polynomial equation in the affine parameters and the extra variable `t`. -/
noncomputable def affineEquation (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    MvPolynomial (Option (Fin m)) K :=
  rename some (affineSlice Y k (D i)) + X none * rename some (affineChartNum k i - C (v i) * affineChartDen k)

/-- The bivariate parameter system has total degree at most `d + 2` in the original
affine parameters and `t`, including on the chart boundary. -/
theorem affineEquation_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) (v : Fin m → K) (i : Fin m) :
    (affineEquation Y k D v i).totalDegree ≤ d+2 := by
  obtain ⟨hd, hn⟩ := affineChart_degrees (K := K) k
  have hrow := affineSlice_degree Y k (D i) hY (hD i)
  have hlin : (affineChartNum k i - C (v i) * affineChartDen k).totalDegree ≤ 1 := by
    apply (totalDegree_sub ..).trans (max_le (hn i) _)
    exact (totalDegree_mul ..).trans (by simpa using hd)
  apply (totalDegree_add ..).trans
  apply max_le
  · exact (totalDegree_rename_le ..).trans (hrow.trans (by omega))
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X none).le
      ((totalDegree_rename_le ..).trans hlin) |>.trans (by omega))

/-- Mapping the coefficient field of the full equation gives the equation built after
extending every table entry, slice and target. -/
theorem map_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    map f (affineEquation Y k D v i) = affineEquation (fun i => map f (Y i)) k
      (fun j => map f (D j)) (f ∘ v) i := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, map_X, map_rename, map_sub, map_C, map_affineSlice,
    Function.comp_apply, hd, hn]

/-- Replacing the distinguished polynomial variable by the generic field parameter
recovers the cleared row used to prove nonsingularity. -/
theorem specialize_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) (t : T) :
    eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (affineEquation Y k D v i) =
      affineRow k t (fun j => map f (affineSlice Y k (D j))) (f ∘ v) i := by
  have ev (p : MvPolynomial (Fin m) K) :
      eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (rename some p) = map f p := by
    rw [coe_eval₂Hom, eval₂_rename]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, map_sub,
    map_C, affineRow, Function.comp_apply, hd, hn]
  ring

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveGeometric
section


/-!
# The horizontal geometric branch through the prescribed output

The special-fiber point of the sliced parameter graph lifts to a function field
over the parameter line. Its finite-parameter generic point satisfies the
deformed square system with invertible Jacobian, while its discrete valuation
specializes all output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h d : ℕ}

private theorem branch_on_component {A L : Type u} [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Infinite K] (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (t : FractionRing (Polynomial K)) (ht : t = algebraMap (Polynomial K) _ Polynomial.X)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K)))
    (he : graphChartMap (fun i => map (algebraMap K (FractionRing (Polynomial K))) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t
        (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (h*(2*(d+1))) * q) = 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (hparam : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (hdeform : ∀ i, π (Polynomial.C ((graphChartAlgHom Y k).rangeRestrict (D i)) + Polynomial.X *
      Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K _ (v i))) = 0)
    (point : A →ₐ[K] K) (c : I → K) (hzero : point (π Polynomial.X) = 0)
    (hc : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i) :
    Nonempty (GeometricBranch Y c (affineRow k t
      (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (algebraMap K _ ∘ v))) := by
  let T := FractionRing (Polynomial K)
  let φ := (IsScalarTower.toAlgHom K A L).comp (π.comp (IsScalarTower.toAlgHom K
    (ChartRing Y k) (Polynomial (ChartRing Y k))))
  have hφ (r : ChartRing Y k) : φ r = algebraMap A L (π (Polynomial.C r)) := rfl
  have t_nonzero : t ≠ 0 := by
    rw [ht]
    intro h0
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial K) T)
      (h0.trans (map_zero _).symm))
  have hline : algebraMap A L (π Polynomial.X) = algebraMap T L t := by
    rw [hparam, ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
      ← IsScalarTower.algebraMap_apply (Polynomial K) T L]
  have hroot (i : Fin h) : φ ((graphChartAlgHom Y k).rangeRestrict (D i)) + algebraMap T L t *
      (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L ((algebraMap K T ∘ v) i)) = 0 := by
    have eq := congrArg (algebraMap A L) (hdeform i)
    simp only [map_add, map_mul, map_zero] at eq
    rw [← hφ, ← hφ, map_sub, AlgHom.commutes, hline] at eq
    simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply K T L] using eq
  obtain ⟨hd, hg, hJ⟩ := affine_slice_component_root Y k hk D hD hY t t_nonzero
    (algebraMap K T ∘ v) f hv q he φ hroot
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd ⟨t, hline⟩
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system _ _ hgen hg hJ
  obtain ⟨V, hdis, reg, hz, res⟩ := chart_place_realizes_outputs Y k hk π hπ hparam φ hφ hd
    point c hzero hc _ hg hJ
  refine ⟨⟨L, chartParameters Y k φ, hgen, hfin, hsep, hg, hJ, V, hdis, fun p => ?_, ?_, res⟩⟩
  · rw [← IsScalarTower.algebraMap_apply (Polynomial K) T L]
    exact reg p
  · rwa [← IsScalarTower.algebraMap_apply (Polynomial K) T L]

private theorem use_chart_component {S : Type u} [CommRing S] [Algebra K S]
    (δ : Fin h → Polynomial S) (χ : S →ₐ[K] K)
    (P : Ideal (Polynomial S)) [P.IsPrime] (hmem : ∀ i, δ i ∈ P)
    (hthrough : P ≤ RingHom.ker (Polynomial.aevalTower χ 0))
    (ha : Function.Injective (Polynomial.aeval (R := K)
      (Ideal.Quotient.mk (R := Polynomial S) P Polynomial.X)))
    {claim : Prop}
    (finish : ∀ (A L : Type u) [CommRing A] [Field L] [Algebra K A] [Algebra K L]
      [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
      [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
      [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
      (π : Polynomial S →ₐ[K] A), Function.Surjective π →
        π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X →
        (∀ i, π (δ i) = 0) → ∀ point : A →ₐ[K] K, point (π Polynomial.X) = 0 →
          (∀ r : S, point (π (Polynomial.C r)) = χ r) → claim) : claim := by
  let A := ComponentRing (A := Polynomial S) P
  let π : Polynomial S →ₐ[K] A := Ideal.Quotient.mkₐ (A := Polynomial S) K P
  let a : A := π Polynomial.X
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (Decision.parameterFractionMap K a ha).toAlgebra
  obtain ⟨hline, hfrac, hbase, _, ht⟩ := component_scalar_towers K a ha
  obtain ⟨point, hzero, hs⟩ := special_point_on_component χ P hthrough
  exact finish A (FractionRing A) π (Ideal.Quotient.mkₐ_surjective K P) ht
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)) point hzero hs

set_option maxHeartbeats 500000 in
/-- A finite weighted special fiber and a displacement target avoiding the
exceptional polynomial produce a discrete, finite separable branch through
the retained point with all the prescribed output residues. -/
theorem geometric_branch_of_finite_slice [IsAlgClosed K] [Finite I]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (finite : {x ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ i, eval x (D i) = 0}.Finite)
    (z : Option (Fin h) → K) (c : I → K)
    (retained : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)))
    (cuts : ∀ i, eval (Sum.elim z c) (D i) = 0)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K))) :
    let T := FractionRing (Polynomial K)
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t A (h*(2*(d+1))) * q) = 0 →
    Nonempty (GeometricBranch Y c (affineRow k t A (algebraMap K T ∘ v))) := by
  classical
  intro T t _ he
  let S : Type u := ChartRing Y k
  let ρ : MvPolynomial (Option (Fin h) ⊕ I) K →ₐ[K] S := (graphChartAlgHom Y k).rangeRestrict
  let δ (i : Fin h) := Polynomial.C (ρ (D i)) + Polynomial.X *
    Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K S (v i))
  let eqns := Finset.univ.image δ
  have eqs : (eqns : Set _) = Set.range δ := by simp [eqns]
  obtain ⟨χ, hχr, hχo⟩ := graph_point_character Y k z c retained
  have ev : χ.comp ρ = aeval (R := K) (Sum.elim z c) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    cases i with
    | inl j => exact hχr j
    | inr j => exact hχo j
  have hcut (i : Fin h) : χ (ρ (D i)) = 0 := by
    change (χ.comp ρ) (D i) = 0
    rw [ev]
    exact cuts i
  have ker : RingHom.ker ρ.toRingHom = RingHom.ker (graphChartMap Y k) :=
    (AlgHom.ker_rangeRestrict (graphChartAlgHom Y k)).trans (congrArg RingHom.ker
      (graphChartAlgHom_toRingHom Y k))
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  have isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
    rw [eqs]
    refine isolated_point_of_finite_fiber ρ.toRingHom (graphChartAlgHom Y k).rangeRestrict_surjective
      D δ (fun i => by
        simp only [δ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X, zero_mul, add_zero]
        rfl) ?_ χ hcut
    rwa [ker]
  have count : eqns.card ≤ Nat.card (Fin h) := by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using (Finset.card_image_le
      (f := δ) (s := Finset.univ))
  obtain ⟨P, hP, hPm, _, hdom⟩ := exists_chart_curve Y k hk eqns count m isolated
  have : P.IsPrime := hP.isPrime
  apply use_chart_component (S := S) δ χ P (fun i => hP.le (Ideal.subset_span
    (eqs ▸ Set.mem_range_self i))) hPm.le hdom
  intro A L _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ ht eqn point hzero hs
  exact branch_on_component (A := A) (L := L) Y k hk D hD hY t rfl v f hv q he
    π hπ ht eqn point c hzero (fun i => (hs _).trans (hχo i))

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResiduePinsQuantitative
section


/-! # Quantitative residue pins for a nonsingular arithmetic chart

The local input is a place over the vanishing parameter on the field generated by
the coordinates of a nonsingular chart root. The pole cutoff and a common extraction
power are obtained from the equation degrees. Neither the pin nor the power depends
on the input polynomial whose special value will be read.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Branch Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {E K β : Type*} [Field E] [Fintype E] [Field K] [Fintype β]
  [Algebra E K] [Algebra (Polynomial E) K] [IsScalarTower E (Polynomial E) K]
  [Algebra (FractionRing (Polynomial E)) K] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)] [CharP E p] [Algebra (ZMod p) E]

/-- Scalar action of the prime field on the finite residue field. -/
noncomputable local instance chartResidueAlgebra : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Lemma 10.1's explicit index dimension and bounded, uniformly chosen extraction
power on the branch from Proposition 9.2. The vector is nonzero and every regular
polynomial of degree at most L acts by its prime-field residue. -/
theorem quantitative_residue_pins (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    {h : ℕ} (x : Fin h → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ i, MvPolynomial.eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) v) g).det
    let η₀ := LaurentSeries.derivative (ResidueField V) (τ : LaurentSeries _) / J
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let Ω := pin B H (testFunctional p φ v τ η₀)
    Fintype.card (Index β (Fin h) H) = Module.finrank (ZMod p) E * (H+1)^h * (2*H+1) ∧
    ∃ u > 0, chartBoxPoleBudget h H S < p ^ u ∧
      p ^ u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial (Fin h) E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField V) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ J η₀ S H Ω
  constructor
  · simpa only [Fintype.card_fin] using (pin_dimension (σ := Fin h) B H)
  have hgen' : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤ := by
    rw [ht]; exact parameter_adjoin_eq_top x hgen
  let r : V := ⟨(t : K), V.nonunits_subset h0⟩
  have hr : r ≠ 0 := fun hz => t.ne_zero (congrArg Subtype.val hz)
  have ht' : 0 < (ρ (t : K)).order :=
    positive_order_at_zero p π hπ r hr ((residue_eq_zero_iff r).mpr (V.coe_mem_nonunits_iff.mp h0))
  have hg' (i : Fin h) : MvPolynomial.eval₂Hom φ (fun j => j.elim (τ : LaurentSeries _) v) (g i) = 0 := by
    have eq := congrArg ρ (hg i)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at eq
    have hy : (fun j : Option (Fin h) => j.elim (τ : LaurentSeries _) v) =
        (fun j => ρ (j.elim (t : K) x)) := by funext j; cases j <;> rfl
    rw [hy]
    exact eq
  have hJ' : J ≠ 0 := by
    have eq : ρ (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det = J :=
      map_chartJacobian_det (algebraMap E K) ρ (t : K) x g
    rw [← eq]
    exact (map_ne_zero_iff _ ρ.injective).mpr hJ
  exact branch_residue_pins p π hπ x t hgen' B L (chartBoxPoleBudget h H S) g ht' hg' hJ'
    (nonsingular_box_test_order V p π hπ t ht h0 x hgen g H B hg hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchFieldEmbedding
section


/-!
# Embedding the advice-field parameter and its equations

The rational parameter field over a finite advice field embeds in the rational
parameter field over its algebraic closure by sending `t` to `t`. Substitution
of the generic parameter in the branch equations commutes with this embedding.
All polynomial expressions in the finite constants and a regular parameter
are regular for any valuation centered on the geometric component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Rational functions in the deformation parameter over the indicated coefficient field. -/
abbrev DeformationField (E : Type*) [Field E] := FractionRing (Polynomial E)

/-- Scalar extension of rational functions, fixing the deformation parameter. -/
noncomputable def deformationMap {E K : Type*} [Field E] [Field K] (f : E →+* K) :
    DeformationField E →+* DeformationField K :=
  IsFractionRing.lift (g := (algebraMap (Polynomial K) (DeformationField K)).comp
    (Polynomial.mapRingHom f)) ((IsFractionRing.injective (Polynomial K) (DeformationField K)).comp
    (Polynomial.map_injective f f.injective))

/-- The rational-function embedding acts on polynomials by ordinary coefficient extension. -/
theorem deformationMap_polynomial {E K : Type*} [Field E] [Field K] (f : E →+* K) (p : Polynomial E) :
    deformationMap f (algebraMap (Polynomial E) _ p) =
      algebraMap (Polynomial K) (DeformationField K) (p.map f) := by
  unfold deformationMap
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- The rational-function embedding agrees with the chosen embedding of constant fields. -/
theorem deformationMap_constant {E K : Type*} [Field E] [Field K] (f : E →+* K) (c : E) :
    deformationMap f (algebraMap E (DeformationField E) c) =
      algebraMap K (DeformationField K) (f c) := by
  rw [IsScalarTower.algebraMap_apply E (Polynomial E) (DeformationField E),
    deformationMap_polynomial, IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K)]
  simp

/-- A row in variables `(X,t)` considered as a polynomial in `X` over `E(t)`. -/
noncomputable def genericRow {σ E : Type*} [Field E] :
    MvPolynomial (Option σ) E →+* MvPolynomial σ (DeformationField E) :=
  eval₂Hom (C.comp (algebraMap E (DeformationField E)))
    (fun o => o.elim (C (algebraMap (Polynomial E) (DeformationField E) Polynomial.X)) X)

/-- Mapping a generic row from `E(t)` to `K(t)` gives the identical row formed over `K`. -/
theorem genericRow_map {σ E K : Type*} [Field E] [Field K] (f : E →+* K)
    (p : MvPolynomial (Option σ) E) :
    map (deformationMap f) (genericRow p) = genericRow (map f p) := by
  have e : (map (σ := σ) (deformationMap f)).comp genericRow =
      genericRow.comp (map (σ := Option σ) f) := by
    apply ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, genericRow, eval₂Hom_C, map_C, deformationMap_constant]
    · intro i
      cases i <;> simp [genericRow, deformationMap_polynomial]
  exact RingHom.congr_fun e p

/-- A valuation ring contains the image of every element of a finite constant field. -/
theorem finite_constants_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (f : E →+* L) (V : ValuationSubring L) (a : E) : f a ∈ V := by
  let := f.toAlgebra
  exact (V.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one V.valuation a)

/-- Over finite constants it suffices for the parameter to be regular in order to
obtain the inclusion of the entire polynomial parameter ring. -/
theorem polynomial_parameters_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (i : Polynomial E →+* L) (V : ValuationSubring L) (ht : i Polynomial.X ∈ V) :
    ∀ a : Polynomial E, i a ∈ V := by
  intro a
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact V.toSubring.add_mem hp hq
  | monomial n e =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact V.toSubring.mul_mem (finite_constants_regular (i.comp Polynomial.C) V e) (V.toSubring.pow_mem ht _)

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchWeightedAffineEquation
section


/-! # Reading the actual weighted affine equations

The affine equations produced from the finite graph cut can be evaluated using one
weighted table evaluation, a stored offset, and at most `h + 1` chart coordinates.
The formula is a polynomial identity and remains valid at a zero chart denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I E R : Type*} [Field E] [Field R] [Fintype I] {m : ℕ}

/-- Weighted offset from all prescribed coefficients and pinned parameter coordinates. -/
noncomputable def weightedOffset (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) : E :=
  ∑ i, c i * a^e i + ∑ j : s, p j.val * a^(residualExponent e B s (.inr j))

omit [Fintype I] in
private theorem affineSlice_generic (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (r : MvPolynomial (Option (Fin m) ⊕ I) E) (hd : r.totalDegree ≤ 1) :
    algebraMap _ (ParameterField (Fin m) E) (affineSlice Y k r) =
      aeval (graphValues Y k) r * algebraMap _ _ (affineChartDen (K := E) k) := by
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc (affineChartDen k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [affineChartDen]
  have he (j) : graphValues Y k j * inc (affineChartDen k) = inc (affineGraphNums Y k j) := by
    cases j with
    | inl l =>
      change _ / _ * inc (affineChartDen k) = inc (affineChartDen l)
      rw [← hu, ← hu, div_mul_cancel₀ _ hn]
    | inr i =>
      change inc (eval₂Hom C Y (X i)) * _ = inc (Y i * _)
      rw [eval₂Hom_X', map_mul]
  rw [← eval_affineParameter, affineSlice, eval_clearedSubstitution _ (graphValues Y k) _ _
    (fun i => by simpa only [eval_affineParameter] using he i) _ hd, pow_one, eval_affineParameter]

/-- An equality of formal polynomials gives the compact affine numerator of the actual
weighted graph slice. In particular it holds at all points off and on the chart boundary. -/
theorem affineSlice_weighted (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a : E) :
    affineSlice Y k (graphSliceRow c s p e B a) =
      affineChartDen k * ((∑ i, Y i * C (a^e i)) - C (weightedOffset c s p e B a)) +
      ∑ j : s, affineChartDen ((_root_.finSuccEquiv m) j.val) * C (a^(residualExponent e B s (.inr j))) := by
  classical
  let inc := algebraMap (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  let emb := algebraMap E (ParameterField (Fin m) E)
  let den := affineChartDen (K := E) k
  have hconst (u) : inc (C u) = emb u := (IsScalarTower.algebraMap_apply E (MvPolynomial (Fin m) E) _ u).symm
  have ho (i : I) : graphValues Y k (.inr i) = inc (Y i) := by
    change inc (eval₂Hom C Y (X i)) = _
    rw [eval₂Hom_X']
  have hu (j : Option (Fin m)) : inc (affineChartDen j) = homogeneousParameters (Fin m) E j := by
    cases j <;> simp [inc, affineChartDen, homogeneousParameters]
  have hn : inc den ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [den, affineChartDen]
  have hp (l : Option (Fin m)) : graphValues Y k (.inl l) * inc den = inc (affineChartDen l) := by
    change _ / _ * inc den = _
    rw [← hu, ← hu, div_mul_cancel₀ _ hn]
  apply IsFractionRing.injective (MvPolynomial (Fin m) E) (ParameterField (Fin m) E)
  change inc _ = inc _
  rw [show inc (affineSlice Y k (graphSliceRow c s p e B a)) =
    aeval (graphValues Y k) (graphSliceRow c s p e B a) * inc den from
      affineSlice_generic Y k _ (graphSliceRow_degree ..)]
  simp only [graphSliceRow, map_sum, map_mul, aeval_C, Fintype.sum_sum_type, fiberResiduals, Sum.elim_inl,
    Sum.elim_inr, map_sub, aeval_X, ho, weightedOffset, hconst, map_add, add_mul, Finset.sum_mul,
    mul_sub, Finset.mul_sum, residualExponent, mul_add]
  have hrow (j : s) (u : ParameterField (Fin m) E) :
      graphValues Y k (.inl ((_root_.finSuccEquiv m) j.val)) * u * inc den =
        inc (affineChartDen ((_root_.finSuccEquiv m) j.val)) * u := by
    rw [mul_right_comm, hp]
  simp only [sub_mul, Finset.sum_sub_distrib, hrow]
  dsimp only [den, emb]
  ring_nf
  have ht (i : I) : inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) * inc (affineChartDen k) =
      inc (affineChartDen k) * inc (Y i) * algebraMap E (ParameterField (Fin m) E) (a^e i) := by ring
  simp_rw [ht]
  ring

/-- Division-free reader for the exact advice-field equation, including every input
where the chart denominator vanishes. The first sum is the single weighted table
evaluation and the offset is an advice scalar. -/
theorem eval_weighted_affineEquation (f : E →+* R) (Y : I → MvPolynomial (Fin m) E) (k : Option (Fin m))
    (c : I → E) (s : Finset (Fin (m+1))) (p : Fin (m+1) → E)
    (e : I → ℕ) (B : ℕ) (a v : Fin m → E) (i : Fin m) (t : R) (x : Fin m → R) :
    let value := eval₂Hom f x
    let den := value (affineChartDen (K := E) k)
    eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (affineEquation Y k (fun j => graphSliceRow c s p e B (a j)) v i) =
      den * ((∑ j, value (Y j) * (f (a i))^(e j)) - f (weightedOffset c s p e B (a i))) +
      (∑ j : s, value (affineChartDen ((_root_.finSuccEquiv m) j.val)) * (f (a i))^(residualExponent e B s (.inr j))) +
      t * (value (affineChartNum k i) - f (v i) * den) := by
  intro value den
  have ev (r : MvPolynomial (Fin m) E) : eval₂Hom f (fun o : Option (Fin m) => o.elim t x)
      (rename some r) = value r := by rw [coe_eval₂Hom, eval₂_rename]; rfl
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, affineSlice_weighted,
    map_sub, map_sum, eval₂Hom_C, map_pow, den, value]

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchArithmetic
section


/-!
# The arithmetic function field of the constructed branch

Over a finite advice field, restrict the geometric place to the field generated by the
affine parameters and the deformation parameter. Nonsingularity ensures a finite
separable extension. Its normalized place has finite residue field and preserves the
prescribed residues of all coefficient outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

/-- Descend the actual simultaneous branch from the ambient constants to its finite
field of equations. The resulting valuation is discrete, has finite residue field,
and specializes all the same outputs. -/
theorem advice_field_branch {E K : Type u} [Field E] [Finite E] [Field K] {I : Type*} {h : ℕ}
    (i : E →+* K) (Y : I → MvPolynomial (Fin h) E) (c : I → E)
    (g : Fin h → MvPolynomial (Fin h) (DeformationField E))
    (M : GeometricBranch (fun j => map i (Y j)) (i ∘ c)
      (fun j => map (deformationMap i) (g j))) :
    ∃ B : GeometricBranch Y c g, Finite (IsLocalRing.ResidueField B.place) := by
  let F := DeformationField E
  let T := DeformationField K
  let emb := (algebraMap T M.L).comp (deformationMap i)
  let : Algebra F M.L := emb.toAlgebra
  have embedPoly (p : Polynomial E) : algebraMap F M.L (algebraMap _ _ p) =
      algebraMap T M.L (algebraMap _ _ (p.map i)) := by
    change emb _ = _
    exact congrArg (algebraMap T M.L) (deformationMap_polynomial i p)
  have coeffs : (algebraMap F M.L).comp (algebraMap E F) = (algebraMap K M.L).comp i := by
    ext e
    change algebraMap T M.L (deformationMap i (algebraMap E F e)) = algebraMap K M.L (i e)
    rw [deformationMap_constant, ← IsScalarTower.algebraMap_apply K T M.L]
  have ev (p : MvPolynomial (Fin h) F) :
      aeval M.x (map (deformationMap i) p) = aeval M.x p := by
    rw [aeval_def, eval₂_map]; rfl
  have hroot (j) : aeval M.x (g j) = 0 := (ev _).symm.trans (M.root j)
  have hJ : (Matrix.of fun j l => aeval M.x (pderiv l (g j))).det ≠ 0 := by
    have eq (j l) : aeval M.x (pderiv l (map (deformationMap i) (g j))) =
        aeval M.x (pderiv l (g j)) := by rw [pderiv_map, ev]
    simpa only [eq] using M.jacobian
  have hv (p : MvPolynomial (Fin h) E) :
      aeval M.x (map (algebraMap E F) p) = aeval M.x (map i p) := by
    rw [aeval_def, aeval_def, eval₂_map, eval₂_map, coeffs]
  obtain ⟨xs, hx, gen, hd, hs, hdisc, hfin, ho⟩ := restricted_branch_over_finite_field
    g M.x hroot hJ M.place (fun p => (embedPoly p) ▸ M.regular (p.map i))
    (by rw [embedPoly]; simpa using M.parameter_zero)
    (fun j => map (algebraMap E F) (Y j)) (algebraMap E F ∘ c) (fun j => by
      rw [hv]
      have e := RingHom.congr_fun coeffs (c j)
      change aeval M.x (map i (Y j)) ∈ M.place ∧
        aeval M.x (map i (Y j)) - (algebraMap F M.L).comp (algebraMap E F) (c j) ∈ M.place.nonunits
      rw [e]
      exact M.outputs j)
  let S := IntermediateField.adjoin F (Set.range M.x)
  let V := M.place.comap S.val.toRingHom
  let : Algebra E S := ((algebraMap F S).comp (algebraMap E F)).toAlgebra
  have tower : IsScalarTower E F S := .of_algebraMap_eq fun _ => rfl
  have ex (p : MvPolynomial (Fin h) F) : S.val (aeval xs p) = aeval M.x p := by
    rw [comp_aeval_apply]; exact congrArg (fun z => aeval z p) hx
  have rootS (j) : aeval xs (g j) = 0 := S.val.injective ((ex _).trans ((hroot j).trans (map_zero _).symm))
  let Jsource :=  Matrix.of fun j l => aeval xs (pderiv l (g j))
  have Jmap : Jsource.map S.val = Matrix.of fun j l => aeval M.x (pderiv l (g j)) := by
    ext j l
    exact ex _
  have hj : Jsource.det ≠ 0 := by
    intro hz
    apply hJ
    rw [← Jmap]
    exact (S.val.map_det Jsource).symm.trans ((congrArg S.val hz).trans (map_zero _))
  have hreg (p : Polynomial E) : algebraMap F S (algebraMap _ _ p) ∈ V := by
    apply ValuationSubring.mem_comap.mpr
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, embedPoly]
    exact M.regular _
  have h0 : algebraMap F S (algebraMap (Polynomial E) F Polynomial.X) ∈ V.nonunits := by
    apply (vanishes_at_comap M.place S.val.toRingHom _).mpr
    change S.val (algebraMap F S _) ∈ M.place.nonunits
    rw [AlgHom.commutes, embedPoly]; simpa using M.parameter_zero
  have out (j) : aeval xs (Y j) ∈ V ∧ aeval xs (Y j) - algebraMap E S (c j) ∈ V.nonunits := by
    have ey : aeval xs (map (algebraMap E F) (Y j)) = aeval xs (Y j) := by
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq E F S]; rfl
    rw [IsScalarTower.algebraMap_apply E F S]
    simpa only [ey, Function.comp_apply] using ho j
  let N : GeometricBranch Y c g :=
    { L := S
      x := xs
      generates := gen
      finiteDegree := hd
      separable := hs
      root := rootS
      jacobian := hj
      place := V
      discrete := hdisc
      regular := hreg
      parameter_zero := h0
      outputs := out }
  exact ⟨N, hfin⟩

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.BranchCurveEvaluation
section


/-!
# The affine equations on the constructed function field

The same parameter in the base field and in the evaluated affine coordinates
gives the original polynomial equations and their Jacobian on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Residue.JetRing

variable {K L σ : Type*} [Field K] [Field L]

/-- The generic row is the coefficient embedding of the equation with its
distinguished variable transferred to the univariate coefficient ring. -/
theorem genericRow_parameter (p : MvPolynomial (Option σ) K) :
    genericRow p = map (algebraMap (Polynomial K) (DeformationField K)) (optionEquivRight K σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [genericRow, eval₂Hom_C, RingHom.comp_apply, optionEquivRight_C, map_C]
    exact congrArg C (IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K) c)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases j <;> simp only [genericRow, eval₂Hom_X', optionEquivRight_X_none,
      optionEquivRight_X_some, Option.elim_some, Option.elim_none, map_X, map_C]

/-- Evaluating a generic row in any extension of the rational parameter field
agrees with ordinary evaluation of the full affine equation. -/
theorem genericRow_eval [Algebra (DeformationField K) L] (x : σ → L) (p : MvPolynomial (Option σ) K) :
    let φ := (algebraMap (DeformationField K) L).comp (algebraMap (Polynomial K) (DeformationField K))
    aeval x (genericRow p) = eval₂Hom (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) p := by
  intro φ
  rw [genericRow_parameter, aeval_def, eval₂_map]
  exact eval_parameter_coefficients φ x p

/-- The chart parameter and original affine parameters satisfy the equations
with invertible Jacobian in the function field of the constructed branch. -/
theorem branch_affine_equations {h : ℕ} {I : Type*} {Y : I → MvPolynomial (Fin h) K}
    {c : I → K} {g : Fin h → MvPolynomial (Option (Fin h)) K}
    (B : GeometricBranch Y c (fun i => genericRow (g i))) :
    let φ := (algebraMap (DeformationField K) B.L).comp (algebraMap (Polynomial K) (DeformationField K))
    let v := eval₂Hom (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x)
    (∀ i, v (g i) = 0) ∧ v (boxJacobian g) ≠ 0 := by
  intro φ v
  have ev (p : MvPolynomial (Option (Fin h)) K) : aeval B.x (genericRow p) = v p :=
    genericRow_eval B.x p
  refine ⟨fun i => (ev _).symm.trans (B.root i), ?_⟩
  change eval₂Hom _ _ (boxJacobian g) ≠ 0
  rw [eval_boxJacobian]
  have mat : chartJacobian (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x) g =
      Matrix.of fun i j => aeval B.x (pderiv j (genericRow (g i))) := by
    ext i j
    change v (pderiv (some j) (g i)) = aeval B.x (pderiv j (genericRow (g i)))
    rw [← ev, genericRow_parameter, genericRow_parameter, pderiv_map, parameter_pderiv]
  rw [mat]
  exact B.jacobian

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0171x8
section


-- SOURCE OAI.Computability.BorderVNP.BranchAdviceBits
section
/-! # Bit lengths of the finite fields used to choose the branch

The parameter count and degree are polynomial in the paper's size parameter `M`.
The number of output coordinates and their scalar exponents can be exponential. Every
extension-cardinality threshold used to choose the slices and the displacement vector
has polynomial binary logarithm under precisely these bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP VPVNP.RadicalCertificate

private theorem clog_max {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded (fun m ↦ Nat.clog 2 (f m)))
    (hg : PolynomiallyBounded (fun m ↦ Nat.clog 2 (g m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (max (f m) (g m))) :=
  (PolynomiallyBounded.clog_add hf hg).of_le fun m ↦ Nat.clog_mono_right _ (by omega)

private theorem perron_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (perronSimplexBound (h m) (d m))) := by
  let c := fun k ↦ (PolynomiallyBounded.const k).clog
  exact PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_mul (c 2) (PolynomiallyBounded.clog_add hd (c 1))) hh)

private theorem fiber_pin_clog {h d : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded (fun m ↦ Nat.clog 2 (d m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (fiberPinBound (h m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hH := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul (c 2).clog hd)
    ((c 4).mul (hh.add (c 2)))
  exact PolynomiallyBounded.clog_mul (c 2).clog (PolynomiallyBounded.clog_pow
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hH hd) (c 1).clog) hh)

private theorem mixture_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (mixtureBound (h m) (B m) (n m) (d m))) := by
  let c := PolynomiallyBounded.const
  have hrad := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul
    (clog_max hB (c 1).clog) (((hh.add (c 1)).mul hd).add (c 1)).clog) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hn)
    (PolynomiallyBounded.clog_mul (hh.add (c 1)).clog hrad)

/-- The finite constant grid for all fiber cuts has polynomial bit length, even with
exponentially many output coordinates and exponentially large slice exponents. -/
theorem sliceGridBound_clog {h d B n : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hB : PolynomiallyBounded (fun m ↦ Nat.clog 2 (B m)))
    (hn : PolynomiallyBounded (fun m ↦ Nat.clog 2 (n m))) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (n m))) := by
  let c := PolynomiallyBounded.const
  have hgeom := clog_max (c 3).clog (PolynomiallyBounded.clog_mul (c 2).clog
    (perron_clog (hh.add (c 2)) (hd.add (c 3)).clog))
  exact clog_max (fiber_pin_clog (hh.add (c 1)) hgeom) (mixture_clog hh (hd.add (c 1))
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_add hB hh.clog) (c 1).clog)
    (PolynomiallyBounded.clog_add (hh.add (c 1)).clog hn))

/-- The exceptional polynomial in the generic displacement variables has singly
exponential degree, measured in the same size parameter as the grid for the fiber. -/
theorem displacementDegree_clog {h d r : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hd : PolynomiallyBounded d) (hr : PolynomiallyBounded r) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (r m))) := by
  let c := PolynomiallyBounded.const
  exact perron_clog (hh.add (c 1))
    ((((hh.mul ((c 2).mul hr)).add (c 1)).mul (hd.add (c 1))).add (c 1)).clog

/-- Each extension produced by the grid construction keeps polynomial bit length. -/
theorem grid_field_card_clog {q e D : ℕ → ℕ}
    (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q m)))
    (hD : PolynomiallyBounded (fun m ↦ Nat.clog 2 (D m)))
    (he : ∀ m, e m ≤ q m * max (D m) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m)) :=
  (PolynomiallyBounded.clog_mul hq (clog_max hD (PolynomiallyBounded.const 1).clog)).of_le
    fun m ↦ Nat.clog_mono_right _ (he m)

/-- The entire matrix of row advice (one scalar, offset, target and `h` slopes per row)
requires polynomially many bits over the final field. -/
theorem slice_advice_bits {h e : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (he : PolynomiallyBounded (fun m ↦ Nat.clog 2 (e m))) :
    PolynomiallyBounded (fun m ↦ h m * (h m + 3) * Nat.clog 2 (e m)) :=
  (hh.mul (hh.add (PolynomiallyBounded.const 3))).mul he

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchAdviceBitsTable
section
/-! # The size bounds specialized to the universal homogeneous table

The paired family of degree `n` has `2n` variables, so all its coordinates fit in
`(n+1)^(2n)` digit slots. The table for a gate budget `s` uses the actual terminal and
binary-production labels from Lemma 2.2. Its degree in those parameters is at most
`2n−1`. Size estimates below are indexed by `M`, allowing `s` to grow faster than a
polynomial in `n` while `n,s ≤ M`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

private theorem digit_le_of_degree {k n : ℕ} (ν : DegreeMonomial (Fin k) n) (i : Fin k) :
    ν.val i ≤ n := (Finsupp.le_degree i ν.val).trans ν.prop.le

/-- The number of formal coefficient coordinates is bounded by the full digit box. -/
theorem card_degreeMonomial_le (k n : ℕ) :
    Nat.card (DegreeMonomial (Fin k) n) ≤ (n+1)^k := by
  let enc (ν : DegreeMonomial (Fin k) n) (i : Fin k) : Fin (n+1) := ⟨ν.val i, Nat.lt_succ_of_le (digit_le_of_degree ν i)⟩
  have hinj : Function.Injective enc := fun x y eq ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun eq i)
  simpa only [Nat.card_eq_fintype_card (α := Fin k → Fin (n+1)), Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective enc hinj

/-- The paper's digit exponent on all degree-`n` monomials, including non-multilinear
monomials whose prescribed coefficient is zero. -/
def pairedDegreeExponent (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) : ℕ :=
  digitExponent (n+1) ν.val

/-- The slice coefficients occupy distinct slots, also at length zero. -/
theorem pairedDegreeExponent_injective (n : ℕ) : Function.Injective (pairedDegreeExponent n) := by
  cases n with
  | zero =>
    intro x y _
    apply Subtype.ext
    apply Finsupp.ext
    exact fun i ↦ Fin.elim0 (i.cast (by decide))
  | succ n =>
    intro x y eq
    exact Subtype.ext (DFunLike.coe_injective (digitExponent_inj (by omega)
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree x i))
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree y i)) eq))

/-- All original coefficient slots are below the first hyperplane exponent. -/
theorem pairedDegreeExponent_lt (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) :
    pairedDegreeExponent n ν < (n+1)^(2*n) := by
  cases n with
  | zero => simp [pairedDegreeExponent, digitExponent]
  | succ n => exact digitExponent_lt (by omega) (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree ν i))

/-- Number of advice input parameters in the genuine universal parse table. -/
def pairedTableParameters (n s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin (2*n)) (ParseTable.State (Fin (2*n)) s) n)

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

/-- The parameter count remains polynomial when both `n` and `s` are measured against `M`. -/
theorem pairedTableParameters_polynomial {n s : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m)) := by
  let c := PolynomiallyBounded.const
  have vars := (c 2).mul hn
  have states := (vars.add hs).add (c 1)
  exact ((states.mul vars).add ((hn.pow 2).mul (states.pow 3))).of_le fun m ↦ pairedTableParameters_le ..

/-- Actual simultaneous grid and displacement degree bounds for the paired table. -/
theorem pairedTable_choice_bits {n s : ℕ → ℕ} (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded s) :
    let h := fun m ↦ pairedTableParameters (n m) (s m)
    let d := fun m ↦ 2 * n m - 1
    let B := fun m ↦ (n m + 1) ^ (2 * n m)
    let N := fun m ↦ Nat.card (DegreeMonomial (Fin (2 * n m)) (n m))
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (N m))) ∧
      PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (d m + 1))) := by
  let c := PolynomiallyBounded.const
  let vars := fun m ↦ 2 * n m
  have hv : PolynomiallyBounded vars := (c 2).mul hn
  have hd : PolynomiallyBounded (fun m ↦ 2 * n m - 1) := hv.of_le fun _ ↦ Nat.sub_le ..
  have hB := PolynomiallyBounded.clog_pow (hn.add (c 1)).clog hv
  have hh := pairedTableParameters_polynomial hn hs
  exact ⟨sliceGridBound_clog hh hd hB (hB.of_le fun m ↦ Nat.clog_mono_right _ (card_degreeMonomial_le ..)),
    displacementDegree_clog hh hd (hd.add (c 1))⟩

/-- Combined bit lengths of the two geometric choice thresholds at actual length and gate
budget, before extending the field of constants. -/
noncomputable def pairedChoiceBitBudget (n s : ℕ) : ℕ :=
  let h := pairedTableParameters n s
  let d := 2*n - 1
  Nat.clog 2 (sliceGridBound h d ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) +
    Nat.clog 2 (displacementDegree h d (d+1))

/-- One pair of constants works simultaneously for every length and gate budget below
`M`. They are chosen before the circuit, its size, its field, or its characteristic. -/
theorem uniform_paired_choice_bits :
    ∃ A c : ℕ, ∀ M n s : ℕ, n ≤ M → s ≤ M → pairedChoiceBitBudget n s ≤ A*(M+1)^c := by
  let budget (M : ℕ) (u : Fin (M+1) × Fin (M+1)) := pairedChoiceBitBudget u.1.val u.2.val
  have hmax (M : ℕ) := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (budget M)
  choose u _ hu using hmax
  have h₁ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).1.isLt
  have h₂ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).2.isLt
  obtain ⟨hgrid, hdisp⟩ := pairedTable_choice_bits h₁ h₂
  obtain ⟨A, c, hbound⟩ := (hgrid.add hdisp).exists_global_bound
  refine ⟨A, c, fun M n s hn hs ↦ ?_⟩
  let z : Fin (M+1) × Fin (M+1) := (⟨n, Nat.lt_succ_of_le hn⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  exact (Finset.le_sup (f := budget M) (Finset.mem_univ z)).trans ((hu M) ▸ hbound M)

/-- Both field extensions, and every scalar in the whole advised system of equations, fit
the polynomial-bit budget when the input length and gate budget are at most `M`. -/
theorem pairedTable_field_advice_bits (n s q₀ q₁ q₂ : ℕ → ℕ) (hn : ∀ m, n m ≤ m)
    (hs : ∀ m, s m ≤ m) (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₀ m)))
    (first : ∀ m, q₁ m ≤ q₀ m * max (sliceGridBound (pairedTableParameters (n m) (s m))
      (2*n m-1) ((n m+1)^(2*n m)) (Nat.card (DegreeMonomial (Fin (2*n m)) (n m)))) 1)
    (second : ∀ m, q₂ m ≤ q₁ m * max (displacementDegree (pairedTableParameters (n m) (s m))
      (2*n m-1) (2*n m-1+1)) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₂ m)) ∧
      PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m) *
        (pairedTableParameters (n m) (s m)+3) * Nat.clog 2 (q₂ m)) := by
  have hn' := PolynomiallyBounded.id.of_le hn
  have hs' := PolynomiallyBounded.id.of_le hs
  obtain ⟨h₁, h₂⟩ := pairedTable_choice_bits hn' hs'
  have he := grid_field_card_clog (grid_field_card_clog hq h₁ first) h₂ second
  exact ⟨he, slice_advice_bits (pairedTableParameters_polynomial hn' hs') he⟩

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchParseFamily
section
/-!
# The actual degree-component coefficient table for the branch construction

The graph chart uses a finite numbering of the grammar labels. Its output coordinates
remain the entire degree component, including nonsquarefree monomials. The weighted
equations use the exponents in base `n+1` specified in Section 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Label dimension of the universal table on `v` variables and degree `k+1`. -/
abbrev parameterCount (v k s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin v) (State (Fin v) s) (k+1))

/-- Actual coefficient map over any specified field, with the grammar labels numbered. -/
noncomputable def numberedTable (K : Type*) [Field K] (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) : MvPolynomial (Fin (parameterCount v k s)) K :=
  rename (Fintype.equivFin _) (map (Int.castRingHom K) (table (Fin v) k s ν))

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

/-- A nonempty variable set supplies a terminal label and a nonempty parameter chart. -/
theorem parameterCount_pos {v : ℕ} (hv : 0 < v) (k s : ℕ) : 0 < parameterCount v k s := by
  let : Nonempty (GrammarLabel (Fin v) (State (Fin v) s) (k+1)) := ⟨Sum.inl (0,⟨0,hv⟩)⟩
  exact Fintype.card_pos

/-- The genuine digit exponents distinguish the entire degree component. -/
theorem degreeMonomial_digits (v k : ℕ) :
    Function.Injective (fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val) ∧
      ∀ ν : DegreeMonomial (Fin v) (k+1), digitExponent (k+2) ν.val < (k+2)^v := by
  have hd (ν : DegreeMonomial (Fin v) (k+1)) (j) : ν.val j < k+2 :=
    (Finsupp.le_degree j ν.val).trans_lt (by rw [ν.property]; omega)
  refine ⟨fun p q hp => Subtype.ext (DFunLike.ext' (digitExponent_inj (by omega) (hd p) (hd q) hp)),
    fun p => digitExponent_lt (by omega) (hd p)⟩

/-- Renaming the label parameters by their enumeration preserves the actual image set. -/
theorem numberedTable_image (K : Type*) [Field K] (v k s : ℕ) :
    polynomialImage (numberedTable K v k s) =
      polynomialImage (fun i => map (Int.castRingHom K) (table (Fin v) k s i)) :=
  polynomialImage_rename (Fintype.equivFin _) _

/-- The field change of the numbered table is the coefficientwise extension of the table. -/
theorem numberedTable_map {E K : Type*} [Field E] [Field K] (i : E →+* K) (v k s : ℕ)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    map i (numberedTable E v k s ν) = numberedTable K v k s ν := by
  rw [numberedTable, numberedTable, map_rename, map_map]
  exact congrArg (rename _) (congrArg (fun f : ℤ →+* K => map f (table (Fin v) k s ν))
    (Subsingleton.elim ..))

/-- The §9 input for every integral polynomial supplied by a genuine degree-component
border approximation, over the algebraic closure of the original field. -/
theorem numbered_table_closure_of_borderApprox {F : Type*} [Field F] (v k s : ℕ)
    (p : MvPolynomial (Fin v) ℤ)
    (hp : BorderApprox (k+1) s (map (Int.castRingHom F) p)) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable (AlgebraicClosure F) v k s)) := by
  rw [numberedTable_image]
  exact tableClosure_of_borderApprox_int p k s hp

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchNumberedReader
section
/-! # The numbered universal table in the affine-equation reader

The chart variables use the enumeration of production labels of the universal grammar.
For every assignment to these variables, the degree-component sum in the weighted
affine equation is exactly one dynamic-programming table entry. All degree-component
monomials are accounted for, even when a coefficient specializes to zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable

variable {E R : Type*} [Field E] [Field R] {v k s : ℕ}

/-- Read grammar production labels from the numbered parameter vector. -/
noncomputable def numberedGrammar (x : Fin (parameterCount v k s) → R) :
    ParseGrammar R (Fin v) (State (Fin v) s) (k+1) where
  terminal j i := x (Fintype.equivFin _ (.inl (j,i)))
  binary d j r l u := x (Fintype.equivFin _ (.inr ⟨d,j,r,l,u⟩))

/-- Evaluating any one coordinate of the numbered table reads the corresponding
coefficient of the specialized grammar polynomial. -/
theorem eval_numberedTable (f : E →+* R) (x : Fin (parameterCount v k s) → R)
    (ν : DegreeMonomial (Fin v) (k+1)) :
    eval₂Hom f x (numberedTable E v k s ν) =
      ((numberedGrammar x).eval (Fin.last k) 0).coeff ν.val := by
  let G := numberedGrammar x
  have he : G.labelValue = x ∘ Fintype.equivFin _ := by
    funext j
    rcases j with ⟨j,i⟩ | ⟨d,j,r,l,u⟩ <;> rfl
  rw [numberedTable, coe_eval₂Hom, eval₂_rename, eval₂_map,
    show f.comp (Int.castRingHom E) = Int.castRingHom R from Subsingleton.elim .., ← he]
  exact G.specialize_coefficient _ _ _

/-- The full weighted sum of the numbered table's coordinates is one entry in the
shared layer-by-layer table, evaluated at the indicated powers of the slice scalar. -/
theorem numberedTable_weighted [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (x : Fin (parameterCount v k s) → R) (a : R) :
    ∑ ν : DegreeMonomial (Fin v) (k+1), eval₂Hom f x (numberedTable E v k s ν) *
      a ^ digitExponent (k+2) ν.val =
    (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] := by
  classical
  rw [show (tableRows (numberedGrammar x) (fun i => a^((k+2)^i.val)) (k+1) le_rfl)[k][0] =
      eval (fun i => a^((k+2)^i.val)) ((numberedGrammar x).eval (Fin.last k) 0) from
    tableRows_correct _ _ _ _ (Fin.last k) 0, eval_at_digit_powers]
  simp_rw [eval_numberedTable]
  let p := (numberedGrammar x).eval (Fin.last k) 0
  have hh : p.IsHomogeneous (k+1) := (numberedGrammar x).eval_isHomogeneous (Fin.last k) 0
  let inc (i : p.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun he => (mem_support_iff.mp i.property) (hh.coeff_eq_zero he)⟩
  have hi : Function.Injective inc := fun i j h => Subtype.ext (congrArg (fun q : DegreeMonomial (Fin v) (k+1) => q.val) h)
  change _ = ∑ i ∈ p.support, p.coeff i * a ^ digitExponent (k+2) i
  rw [← Finset.sum_coe_sort p.support]
  symm
  apply Fintype.sum_of_injective inc hi
  · intro ν hn
    have h : ν.val ∉ p.support := fun h => hn ⟨⟨ν.val, h⟩, Subtype.ext rfl⟩
    rw [notMem_support_iff.mp h, zero_mul]
  · intro i
    rfl

/-- Evaluation of the selected branch equation for the actual universal numbered
coefficient map. The only access to the output coefficient vector is via its scalar offset. -/
theorem eval_numbered_affineEquation [Fintype (DegreeMonomial (Fin v) (k+1))] (f : E →+* R)
    (chart : Option (Fin (parameterCount v k s))) (c : DegreeMonomial (Fin v) (k+1) → E)
    (pins : Finset (Fin (parameterCount v k s + 1))) (p : Fin (parameterCount v k s + 1) → E)
    (a target : Fin (parameterCount v k s) → E) (i : Fin (parameterCount v k s)) (t : R)
    (x : Fin (parameterCount v k s) → R) :
    let e := fun ν : DegreeMonomial (Fin v) (k+1) => digitExponent (k+2) ν.val
    let B := (k+2)^v
    let val := eval₂Hom f x
    let den := val (affineChartDen (K := E) chart)
    let row := fun j => graphSliceRow c pins p e B (a j)
    eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) =
      den * ((tableRows (numberedGrammar x) (fun j => (f (a i))^((k+2)^j.val)) (k+1) le_rfl)[k][0] -
        f (weightedOffset c pins p e B (a i))) +
      (∑ j : pins, val (affineChartDen ((_root_.finSuccEquiv _) j.val)) *
        (f (a i))^(residualExponent e B pins (.inr j))) +
      t * (val (affineChartNum chart i) - f (target i) * den) := by
  intro e B val den row
  rw [show eval₂Hom f (fun o : Option (Fin (parameterCount v k s)) => o.elim t x)
      (affineEquation (numberedTable E v k s) chart row target i) = _ from
    eval_weighted_affineEquation f _ chart c pins p e B a target i t x]
  rw [numberedTable_weighted f x]

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchConstruction
section
/-!
# From image closure to the finite advice-field branch

This is the curve construction of Proposition 9.2. The coefficient map and prescribed
point are defined over a finite field. The hypothesis is membership in the actual
image closure over its algebraic closure. The resulting system is in the original
affine parameters and one deformation variable, has bounded degree and uses the
weighted rows specified by finite scalar advice. Its generic point specializes all
prescribed output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial

variable {E₀ : Type v} {K : Type u} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K]
  [Algebra E₀ K] {I : Type*} [Fintype I] {h : ℕ}

private theorem map_graphSliceRow {E L : Type*} [Field E] [Field L] (f : E →+* L)
    (c : I → E) (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    map f (graphSliceRow c s p e B a) = graphSliceRow (f ∘ c) s (f ∘ p) e B (f a) := by
  simp only [graphSliceRow, map_sum, map_mul, map_C, map_pow]
  apply Finset.sum_congr rfl
  intro j _
  cases j <;> simp [fiberResiduals]

/-- Advice data for the weighted slices and the affine deformation. -/
structure CurveAdvice (E : Type*) (h : ℕ) where
  /-- Index of the chosen standard projective chart. -/
  chart : Option (Fin h)
  /-- Parameter coordinates fixed during the first finite cut. -/
  pins : Finset (Fin (h+1))
  /-- Constants used in these coordinate hyperplanes. -/
  pinValue : Fin (h+1) → E
  /-- Scalars selecting the weighted slices. -/
  scalar : Fin h → E
  /-- Constant displacement yielding a generically nonsingular curve. -/
  target : Fin h → E

/-- The square branch system computed from the advice, before any specialization of t. -/
noncomputable def CurveAdvice.equations {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (B : ℕ) :
    Fin h → MvPolynomial (Option (Fin h)) E :=
  affineEquation Y advice.chart
    (fun i => graphSliceRow c advice.pins advice.pinValue e B (advice.scalar i)) advice.target

/-- Each full row has total degree at most the table degree plus two. -/
theorem CurveAdvice.equations_degree {E : Type*} [Field E] (advice : CurveAdvice E h)
    (Y : I → MvPolynomial (Fin h) E) (c : I → E) (e : I → ℕ) (d B : ℕ)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (j : Fin h) :
    (advice.equations Y c e B j).totalDegree ≤ d+2 :=
  affineEquation_degree Y advice.chart hd _ (fun _ => graphSliceRow_degree ..) advice.target j

set_option maxHeartbeats 2000000 in
/-- The finite field, bounded equations, geometric branch, arithmetic branch and finite
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branches_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          Nonempty (GeometricBranch (fun i => map E.subtype (YE i)) (E.subtype ∘ cE)
            (fun i => genericRow (map E.subtype (G i)))) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  let T := DeformationField K
  have : Infinite T := Infinite.of_injective (algebraMap K T) (algebraMap K T).injective
  let t := algebraMap (Polynomial K) T Polynomial.X
  let yK := fun i => map (algebraMap E₀ K) (Y i)
  let cK := algebraMap E₀ K ∘ c
  have hyK (i) : (yK i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset _ _)).trans (hY i)
  obtain ⟨k,E₁,hE₁,hcard₁,hk,s,p,a,hcut,z,hz⟩ := exists_finite_slices yK c e d B hh hyK he hB hc
  let := Fintype.ofFinite E₁
  let D₁ := fun i => graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i)
  let D := fun i => map E₁.subtype (D₁ i)
  have hD (i) : (D i).totalDegree ≤ 1 :=
    (Finset.sup_mono (support_map_subset E₁.subtype (D₁ i))).trans
      (graphSliceRow_degree (E := E₁) _ s p e B (a i))
  obtain ⟨E₂,hE₂,hcard₂,v,f,hv,q,heq⟩ := choose_affine_slice_target (T := T) E₁ yK k hyK D hD
  let E := E₂.restrictScalars E₀
  have : Finite E := hE₂
  let vv := E₂.subtype ∘ v
  obtain ⟨M⟩ := geometric_branch_of_finite_slice yK k hk D hD hyK hcut z cK hz.1 hz.2 vv f hv q heq
  let inc : E →+* K := E.subtype
  let inc₁ : E₁ →+* K := E₁.subtype
  let lift : E₁ →+* E := algebraMap E₁ E₂
  let vE : Fin h → E := v
  let advice : CurveAdvice E h := ⟨k,s,lift ∘ p,lift ∘ a,vE⟩
  let yE := fun i => map (algebraMap E₀ E) (Y i)
  let cE := algebraMap E₀ E ∘ c
  let G := advice.equations yE cE e B
  have yi : (fun i => map inc (yE i)) = yK := by
    funext i; rw [show yE i = map (algebraMap E₀ E) (Y i) from rfl, map_map]; rfl
  have ci : inc ∘ cE = cK := rfl
  have di (i) : map inc (graphSliceRow cE s (lift ∘ p) e B (lift (a i))) = D i := by
    change map inc _ = map inc₁ (graphSliceRow ((algebraMap E₀ E₁) ∘ c) s p e B (a i))
    rw [map_graphSliceRow inc, map_graphSliceRow inc₁]
    rfl
  have gi (i) : map (deformationMap inc) (genericRow (G i)) =
      affineRow k t (fun j => map (algebraMap K T) (affineSlice yK k (D j))) (algebraMap K T ∘ vv) i := by
    rw [genericRow_map]
    let D₂ := fun j => graphSliceRow cE s (lift ∘ p) e B (lift (a j))
    change genericRow (map inc (affineEquation yE k D₂ vE i)) = _
    rw [map_affineEquation inc, yi, show (fun j => map inc (D₂ j)) = D from funext di]
    change genericRow (affineEquation yK k D vv i) = _
    exact specialize_affineEquation (algebraMap K T) yK k D vv i t
  have m : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => map (deformationMap inc) (genericRow (G i))) := by
    rw [yi, ci, funext gi]
    exact M
  have geom : GeometricBranch (fun i => map inc (yE i)) (inc ∘ cE)
      (fun i => genericRow (map inc (G i))) := by
    rw [← funext (fun i => genericRow_map inc (G i))]
    exact m
  have hcard : Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
      max (displacementDegree h d (d+1)) 1 := by
    change Nat.card E₂ ≤ _
    rw [Nat.card_eq_fintype_card] at hcard₁
    exact hcard₂.trans (Nat.mul_le_mul_right _ hcard₁)
  exact ⟨E,hE₂,hcard,advice,advice.equations_degree yE cE e d B
    (fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hY i)),
    ⟨geom⟩, advice_field_branch inc yE cE _ m⟩

/-- The finite field, bounded equations, generically nonsingular branch and arithmetic
residue field arise from the full closure hypothesis. Both extension factors are explicit;
the number of field constants stored for the weighted rows is polynomial in the parameter
count. -/
theorem branch_of_imageClosure (Y : I → MvPolynomial (Fin h) E₀) (c : I → E₀)
    (e : I → ℕ) (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin h → K => fun i => eval x (map (algebraMap E₀ K) (Y i))))) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 *
        max (displacementDegree h d (d+1)) 1 ∧
      ∃ (advice : CurveAdvice E h),
        let YE := fun i => map (algebraMap E₀ E) (Y i)
        let cE := algebraMap E₀ E ∘ c
        let G := advice.equations YE cE e B
        (∀ i, (G i).totalDegree ≤ d+2) ∧
          ∃ branch : GeometricBranch YE cE (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  obtain ⟨E, hE, hcard, advice, hdeg, _, branch⟩ :=
    branches_of_imageClosure Y c e d B hh hY he hB hc
  exact ⟨E, hE, hcard, advice, hdeg, branch⟩

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.BranchTableConstruction
section
/-!
# Proposition 9.2 for the degree-component universal circuit table

The coefficient vector includes every monomial of the prescribed total degree in the
paired variables. This theorem takes the image-closure inclusion obtained after the
common characteristic specialization and returns the finite arithmetic branch used by
the residue construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u v

namespace Branch

open MvPolynomial ParseTable BranchSpecialization

set_option maxHeartbeats 2000000 in
/-- The actual paired table yields one branch over a finite extension of the already
chosen constant field. It realizes every prescribed coefficient in a single discrete
valuation ring, and every affine equation uses the weighted parse-table advice. -/
theorem numbered_branch_of_tableClosure (E₀ : Type v) (K : Type u) [Field E₀] [Fintype E₀]
    [Field K] [IsAlgClosed K] [Algebra E₀ K] (k s : ℕ) (p : MvPolynomial (Fin (2*(k+1))) ℤ)
    (hc : Int.castRingHom K ∘ coeffVector (k+1) p ∈ imageClosure
      (polynomialImage (numberedTable K (2*(k+1)) k s))) :
    let n := k+1
    let m := parameterCount (2*n) k s
    let _ := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ *
        max (sliceGridBound m (2*k+1) ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) 1 *
        max (displacementDegree m (2*k+1) (2*k+2)) 1 ∧
      ∃ advice : CurveAdvice E m,
        let Y := numberedTable E (2*n) k s
        let c := Int.castRingHom E ∘ coeffVector n p
        let G := advice.equations Y c (pairedDegreeExponent n) ((n+1)^(2*n))
        (∀ i, (G i).totalDegree ≤ 2*k+3) ∧
          ∃ branch : GeometricBranch Y c (fun i => genericRow (G i)),
            Finite (IsLocalRing.ResidueField branch.place) := by
  classical
  intro n m inst
  let c := Int.castRingHom E₀ ∘ coeffVector n p
  have hcast {E : Type u} [Field E] (i : E₀ →+* E) : i ∘ c = Int.castRingHom E ∘ coeffVector n p := by
    have hc' : i.comp (Int.castRingHom E₀) = Int.castRingHom E := Subsingleton.elim _ _
    funext j
    exact RingHom.congr_fun hc' _
  have hclosure : algebraMap E₀ K ∘ c ∈ imageClosure (Set.range
      (fun x : Fin m → K => fun i => eval x
        (map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))) := by
    change _ ∈ imageClosure (polynomialImage (fun i => map (algebraMap E₀ K) (numberedTable E₀ (2*n) k s i)))
    rw [hcast (algebraMap E₀ K), funext (numberedTable_map (algebraMap E₀ K) (2*n) k s)]
    exact hc
  obtain ⟨E,hE,hsize,a,hd,hg⟩ := branch_of_imageClosure (numberedTable E₀ (2*n) k s)
    c (pairedDegreeExponent n) (2*k+1) ((n+1)^(2*n)) (parameterCount_pos (by dsimp [n]; omega) k s)
    (numberedTable_degree E₀ (2*n) k s) (pairedDegreeExponent_injective n) (pairedDegreeExponent_lt n) hclosure
  have eqY := funext (numberedTable_map (algebraMap E₀ E) (2*n) k s)
  have eqc := hcast (algebraMap E₀ E)
  refine ⟨E,hE,?_,a,?_,?_⟩
  · rw [Nat.card_eq_fintype_card (α := DegreeMonomial (Fin (2*n)) n)]
    exact hsize
  · rw [← eqY, ← eqc]
    exact hd
  · rw [← eqY, ← eqc]
    exact hg

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedQuery
section
/-!
# The signed row on the numbered coefficient table

The geometric branch is constructed for a table on `2n` variables, with
every grammar label numbered. Reindexing the paired signed polynomial and
the requested monomials gives the signed live contraction over precisely
that table. The row degree is bounded before evaluation at any branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The full degree monomial obtained by numbering the paired input variables. -/
noncomputable def numberedMonomial {n : ℕ} (e : Fin n × Bool ≃ Fin (2*n))
    (d : DegreeMonomial (Fin n × Bool) n) : DegreeMonomial (Fin (2*n)) n :=
  ⟨d.val.mapDomain e, (Finsupp.degree_mapDomain _ _).trans d.property⟩

/-- Numbering both the queried degree monomial and the signed polynomial preserves
the coefficient value at every physical query. -/
theorem numbered_live_eq_eval {n : ℕ} {K : Type*} [CommRing K] (e : Fin n × Bool ≃ Fin (2*n))
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (rename e (Pstar n))))
        (queryPolynomial K (fun l r => numberedMonomial e (pairedQuery layout pins l r))) := by
  rw [live_eq_eval, eval_queryPolynomial, eval_queryPolynomial, map_rename]
  congr 1
  funext l
  apply Finset.prod_congr rfl
  intro r _
  exact (coeff_rename_mapDomain e e.injective _ _).symm

/-- The polynomial in the numbered parameters used by a substituted row. -/
noncomputable def numberedSubstituted (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E :=
  ∑ links, ∏ proc, numberedTable E _ k s (numberedMonomial e (pairedQuery layout pins links proc))

/-- The degree budget of the substituted row comes from one bounded-degree table
coordinate per live processor, independently of the number of shared wire assignments. -/
theorem numberedSubstituted_degree (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : (numberedSubstituted E k s e layout pins).totalDegree ≤
      Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun proc _ => numberedTable_degree E _ k s (numberedMonomial e (pairedQuery layout pins links proc)))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

/-- The exact pin row evaluated on the numbered system whose closure is used in §9. -/
theorem numbered_signed_pinRow (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (φ : E →+* LaurentSeries κ) (v : Fin (parameterCount (2*(k+1)) k s) → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (Ω : Index β (Fin (parameterCount (2*(k+1)) k s)) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order)
    (hc : ∀ a, (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a))
    (i : Index β (Fin (parameterCount (2*(k+1)) k s)) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (numberedSubstituted E k s e layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  let Q := queryPolynomial (ZMod p) (fun l r => numberedMonomial e (pairedQuery layout pins l r))
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v (numberedTable E _ k s) c hy hc Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) (numberedTable E _ k s) Q =
      numberedSubstituted E k s e layout pins := substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from
    (numbered_live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _
    ((numberedSubstituted_degree E k s e layout pins).trans hL) _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueParseReindex
section
/-!
# Numbering the variables and states of the residue coefficient table

The integral table in the branch argument has numbered input variables. The diagonal
queries use paired variables. Relabeling all terminal and binary productions transports
the entire table, including every nonsquarefree degree-component query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar

variable {V W H J : Type*}

/-- Relabel the variables of a degree-component monomial without changing its degree. -/
noncomputable def degreeEquiv (e : V ≃ W) (d : ℕ) : DegreeMonomial V d ≃ DegreeMonomial W d :=
  (Finsupp.equivCongrLeft e).subtypeEquiv fun a => by
    change a.degree = d ↔ (Finsupp.equivCongrLeft e a).degree = d
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain]

/-- The underlying exponent vector is transported by the same variable map. -/
theorem degreeEquiv_val (e : V ≃ W) {d : ℕ} (μ : DegreeMonomial V d) :
    (degreeEquiv e d μ).val = μ.val.mapDomain e := Finsupp.equivMapDomain_eq_mapDomain e μ.val

/-- Renaming a formal polynomial transports every full degree-component coefficient. -/
theorem coefficient_reindex {K : Type*} [CommSemiring K] (e : V ≃ W) {d : ℕ}
    (P : MvPolynomial V K) (μ : DegreeMonomial V d) :
    (rename e P).coeff (degreeEquiv e d μ).val = P.coeff μ.val := by
  rw [degreeEquiv_val, coeff_rename_mapDomain e e.injective]

/-- Relabel a terminal's variable and state, and the three states of a binary production.
The degree layer and ordered split index are fixed. -/
def labelEquiv (e : V ≃ W) (h : H ≃ J) (n : ℕ) :
    GrammarLabel V H n ≃ GrammarLabel W J n :=
  (h.prodCongr e).sumCongr (Equiv.sigmaCongrRight fun d =>
    h.prodCongr ((Equiv.refl (Fin d.val)).prodCongr (h.prodCongr h)))

variable [Fintype V] [Fintype W] [Fintype H] [Fintype J]

/-- The layer polynomial of the universal grammar is equivariant in the variables and states.
Its coefficient ring is renamed by the induced equivalence of grammar labels. -/
theorem eval_reindex (e : V ≃ W) (h : H ≃ J) {n : ℕ} (d : Fin n) (i : H) :
    (universalGrammar W J n).eval d (h i) = rename e
      (map (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).eval d i)) := by
  have ht (i : H) (v : V) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).terminal i v) =
      (universalGrammar W J n).terminal (h i) (e v) := rename_X _ _
  have hb (d : Fin n) (i : H) (b : Fin d.val) (j k : H) :
      (rename (R := ℤ) (labelEquiv e h n)).toRingHom ((universalGrammar V H n).binary d i b j k) =
      (universalGrammar W J n).binary d (h i) b (h j) (h k) := rename_X _ _
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing i with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [(universalGrammar W J n).eval_terminal hd, (universalGrammar V H n).eval_terminal hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, rename_C, rename_X, ht]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    · rw [(universalGrammar W J n).eval_binary hd, (universalGrammar V H n).eval_binary hd]
      simp only [map_sum, map_mul, MvPolynomial.map_C, rename_C, hb]
      symm
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv h
      intro j
      apply Fintype.sum_equiv h
      intro k
      rw [← ih (leftDegree d b) (leftDegree_lt d b) j, ← ih (rightDegree d b) (rightDegree_lt d b) k]

/-- The state cast preserves the numerical index of every shared-circuit grammar state. -/
def stateEquiv (e : V ≃ W) (s : ℕ) : State V s ≃ State W s :=
  finCongr (by rw [Fintype.card_congr e])

/-- The state read by the universal coefficient table is preserved. -/
theorem stateEquiv_zero (e : V ≃ W) (s : ℕ) : stateEquiv e s 0 = 0 := rfl

/-- Transport the full degree-component table between any two enumerations of the input
variables, preserving each coefficient as a formal integer polynomial in the production labels. -/
theorem table_reindex (e : V ≃ W) (k s : ℕ) (μ : DegreeMonomial V (k + 1)) :
    table W k s (degreeEquiv e (k + 1) μ) =
      rename (labelEquiv e (stateEquiv e s) (k + 1)) (table V k s μ) := by
  unfold table coordinate
  rw [← stateEquiv_zero e s, eval_reindex e (stateEquiv e s), coefficient_reindex, coeff_map]
  rfl

/-- Row-major numbering of the two variables at each input position. -/
def pairedNumbering (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv.trans
    (finCongr (Nat.mul_comm n 2)))

/-- Carry production labels to the precise numbered chart coordinates used in §9. -/
noncomputable def numberedLabelEquiv {v : ℕ} (e : V ≃ Fin v) (k s : ℕ) :
    GrammarLabel V (State V s) (k + 1) ≃ Fin (Branch.parameterCount v k s) :=
  (labelEquiv e (stateEquiv e s) (k + 1)).trans (Fintype.equivFin _)

/-- The branch's numbered coefficient map is the label renaming of the unnumbered
integral parse table, after extension of its coefficients to the selected field. -/
theorem numberedTable_reindex (K : Type*) [Field K] {v : ℕ} (e : V ≃ Fin v)
    (k s : ℕ) (μ : DegreeMonomial V (k+1)) :
    Branch.numberedTable K v k s (degreeEquiv e (k+1) μ) =
      rename (numberedLabelEquiv e k s) (map (Int.castRingHom K) (table V k s μ)) := by
  rw [Branch.numberedTable, table_reindex e, map_rename, rename_rename]
  rfl

end ParseTable

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.ResidueAdviceCircuit
section


/-!
# Circuits for the actual branch equations

The polynomials used by the residue reader are the full cleared equations
produced by the chosen `CurveAdvice`. Their weighted sum of all degree-component
coordinates is computed by one shared grammar table. The coordinate pins and
affine deformation add only linearly many gates. This is a formal-polynomial
identity over the advice field, including when that field is finite.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable MvPolynomial
open scoped BigOperators Classical

variable {E : Type*} [Field E]

/-- Bound on the gate count of a selected full affine row, including its chart pins. -/
def adviceGateBudget (v k s : ℕ) :=
  tableGateBudget v (v+s+1) (k+1) + 2*(parameterCount v k s + 1) + 7

private theorem numbered_weightedTable (v k s : ℕ) (a : E)
    [Fintype (DegreeMonomial (Fin v) (k+1))] :
    (∑ i : DegreeMonomial (Fin v) (k+1), numberedTable E v k s i * C (a ^ digitExponent (k+2) i.val)) =
      weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
        (fun i => a^((k+2)^i.val)) (Fin.last k) 0 := by
  rw [weightedTable_eq_coordinateSum]
  let P := (universalGrammar (Fin v) (State (Fin v) s) (k+1)).eval (Fin.last k) 0
  have hh : P.IsHomogeneous (k+1) := (universalGrammar ..).eval_isHomogeneous (Fin.last k) 0
  let inc (i : P.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun h => (mem_support_iff.mp i.property) (hh.coeff_eq_zero h)⟩
  have hin : Function.Injective inc := fun i j he => Subtype.ext (congrArg (fun a : DegreeMonomial (Fin v) (k+1) => a.val) he)
  change _ = ∑ i ∈ P.support, rename _ (map (Int.castRingHom E) (P.coeff i)) * C _
  rw [← Finset.sum_coe_sort P.support]
  symm
  apply Fintype.sum_of_injective inc hin
  · intro i hi
    have h : i.val ∉ P.support := fun hm => hi ⟨⟨i.val,hm⟩,Subtype.ext rfl⟩
    change rename _ (map (Int.castRingHom E) (P.coeff i.val)) * C _ = 0
    rw [notMem_support_iff.mp h, map_zero, map_zero, zero_mul]
  · intro i
    rfl

private theorem chartDen_size {h : ℕ} (k : Option (Fin h)) :
    circuitSize (affineChartDen (K := E) k) = 0 := by
  cases k with
  | none => exact circuitSize_C (σ := Fin h) (1 : E)
  | some j => exact circuitSize_X j

private theorem chartRename_size {h : ℕ} (a : MvPolynomial (Fin h) E) :
    circuitSize (rename some a) ≤ circuitSize a := by
  rw [rename_eq_aeval]
  exact circuitSize_projection_le (fun j => Sum.inl (some j)) a

/-- The circuit bound for the literal equation of Proposition 9.2, not just its
evaluation on the finite coefficient field. -/
theorem CurveAdvice.equations_circuitSize (v k s : ℕ) [Fintype (DegreeMonomial (Fin v) (k+1))]
    (advice : CurveAdvice E (parameterCount v k s)) (c : DegreeMonomial (Fin v) (k+1) → E)
    (B : ℕ) (i : Fin (parameterCount v k s)) :
    circuitSize (advice.equations (numberedTable E v k s) c
      (fun ν => digitExponent (k+2) ν.val) B i) ≤ adviceGateBudget v k s := by
  let h := parameterCount v k s
  let a := advice.scalar i
  let out := weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
    (fun j => a^((k+2)^j.val)) (Fin.last k) 0
  let den : MvPolynomial (Fin h) E := affineChartDen advice.chart
  let num : MvPolynomial (Fin h) E := affineChartNum advice.chart i
  let e (ν : DegreeMonomial (Fin v) (k+1)) := digitExponent (k+2) ν.val
  let offset := weightedOffset c advice.pins advice.pinValue e B a
  let term (j : advice.pins) : MvPolynomial (Fin h) E :=
    affineChartDen ((_root_.finSuccEquiv h) j.val) * C (a ^ residualExponent e B advice.pins (.inr j))
  have hout : circuitSize out ≤ tableGateBudget v (v+s+1) (k+1) := by
    simpa only [Fintype.card_fin] using circuitSize_weightedTable
      (n := k+1) (h := Fintype.card (Fin v)+s+1) (Fintype.equivFin _) (fun j => a^((k+2)^j.val))
      (Fin.last k) 0
  have hd : circuitSize den = 0 := chartDen_size _
  have hn : circuitSize num = 0 := chartDen_size _
  have hb : circuitSize (∑ j, term j) ≤ (h+1)*2 := by
    refine (HittingSet.circuitSize_finsetSum_le Finset.univ term 1 (fun j _ => ?_)).trans ?_
    · dsimp only [term]
      exact (circuitSize_binOp_le .mul ..).trans (by rw [chartDen_size, circuitSize_C])
    · rw [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right 2 (by simpa only [Fintype.card_fin] using advice.pins.card_le_univ)
  have ho := circuitSize_binOp_le .sub out (C offset)
  have hdo := circuitSize_binOp_le .mul den (out - C offset)
  have hrow := (chartRename_size _).trans (circuitSize_binOp_le .add (den*(out-C offset)) (∑ j, term j))
  have ht := circuitSize_binOp_le .mul (C (advice.target i)) den
  have hsub := (chartRename_size _).trans (circuitSize_binOp_le .sub num (C (advice.target i)*den))
  have hp := circuitSize_binOp_le .mul (X (none : Option (Fin h)))
    (rename some (num - C (advice.target i) * den))
  have hsum := circuitSize_binOp_le .add (rename some (den*(out-C offset) + ∑ j, term j))
    (X none * rename some (num - C (advice.target i)*den))
  rw [CurveAdvice.equations, affineEquation, affineSlice_weighted, numbered_weightedTable]
  change circuitSize (rename some (den*(out-C offset) + ∑ j, term j) +
    X none * rename some (num - C (advice.target i)*den)) ≤ _
  simp only [BinOp.apply, circuitSize_C, circuitSize_X, hd, hn] at ho hdo hrow ht hsub hp hsum
  unfold adviceGateBudget
  dsimp only [h] at *
  omega

end Branch

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0192x0
section


-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedClosure
section
/-!
# Variable numbering before the border construction

Bijective renaming reorders the coefficient space, including all nonsquarefree
monomials, and reuses precisely the original shared arithmetic gates. It
therefore commutes with degree-component closure at the same gate budget.
This gives the §9.2 input directly from the border hypothesis for the signed
polynomial in paired variables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {V W K : Type*} [Field K]

private noncomputable def pullIndex (e : V ≃ W) (d : ℕ) (i : DegreeMonomial W d) : DegreeMonomial V d :=
  ⟨i.val.mapDomain e.symm, (Finsupp.degree_mapDomain _ _).trans i.property⟩

private theorem pull_coeff (e : V ≃ W) (d : ℕ) (P : MvPolynomial V K) (i : DegreeMonomial W d) :
    coeffVector d (rename e P) i = coeffVector d P (pullIndex e d i) := by
  have he : (i.val.mapDomain e.symm).mapDomain e = i.val := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  change (rename e P).coeff i.val = P.coeff (i.val.mapDomain e.symm)
  simpa only [he] using coeff_rename_mapDomain e e.injective P (i.val.mapDomain e.symm)

/-- Reordering variables transports the affine image closure at the same gate count. -/
theorem geometricApprox_rename_equiv (e : V ≃ W) {d s : ℕ} {P : MvPolynomial V K}
    (h : geometricApprox d s P) : geometricApprox d s (rename e P) := by
  let f (i : DegreeMonomial W d) : MvPolynomial (DegreeMonomial V d) K := X (pullIndex e d i)
  have hc := imageClosure_polynomial h f
  unfold geometricApprox
  rw [show coeffVector d (rename e P) = (fun i => eval (coeffVector d P) (f i)) from
    funext fun i => (pull_coeff e d P i).trans (eval_X _).symm]
  refine imageClosure_mono ?_ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  let proj : VPVNP.Projection K V W := fun i => .inl (e i)
  have hp : proj.hom = (rename (R := K) e).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [VPVNP.Projection.hom]
    · intro i
      simp [VPVNP.Projection.hom, proj]
  exact ⟨m, hm, c.subst proj id, by
    rw [VPVNP.Circuit.project_polynomial, hp]
    exact funext fun i => (pull_coeff e d c.polynomial i).trans (eval_X _).symm⟩

/-- Bijective numbering gives equivalent degree-component border approximations. -/
theorem borderApprox_rename_equiv_iff (e : V ≃ W) (d s : ℕ) (P : MvPolynomial V K) :
    BorderApprox d s (rename e P) ↔ BorderApprox d s P := by
  unfold BorderApprox
  rw [map_rename]
  constructor
  · intro h
    have h' := geometricApprox_rename_equiv e.symm h
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using h'
  · exact geometricApprox_rename_equiv e

/-- The full numbered-table closure needed to specialize the signed family. -/
theorem numbered_signed_tableClosure {F : Type*} [Field F] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (h : BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1)))) :
    Int.castRingHom (AlgebraicClosure F) ∘ coeffVector (k+1) (rename e (Pstar (k+1))) ∈
      imageClosure (BranchSpecialization.polynomialImage
        (Branch.numberedTable (AlgebraicClosure F) (2*(k+1)) k s)) := by
  apply Branch.numbered_table_closure_of_borderApprox
  rw [map_rename, borderApprox_rename_equiv_iff]
  exact h

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReduction
section
/-! # One finite characteristic for all inputs to the border diagonal

The fixed tables are chosen before the length. The prime, their joint reduction
and the closure of the full signed coefficient vector are then chosen together.
In characteristic zero the prime may depend on the length. In positive
characteristic the field of fixed constants can be chosen once for all lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing BranchSpecialization

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- The common tuple of shortening and auxiliary table entries preserves every
integral relation. In particular it can specialize each cube identity at fixed widths. -/
def PreservesTables (G : PaidIdentity K D m) (aux : ι → K)
    {E : Type*} [Field E] (y : G.Entry ⊕ ι → E) : Prop :=
  ∀ f : MvPolynomial (G.Entry ⊕ ι) ℤ,
    eval₂Hom (Int.castRingHom K) (Sum.elim G.entry aux) f = 0 →
      eval₂Hom (Int.castRingHom E) y f = 0

/-- All degree coefficients of the signed family lie in the same numbered image closure.
The degree here is the positive length `k+1`. -/
def NumberedClosure (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) : Prop :=
  Int.castRingHom (AlgebraicClosure E) ∘ coeffVector (k+1) (rename ord (Pstar (k+1))) ∈
    imageClosure (polynomialImage (Branch.numberedTable (AlgebraicClosure E) (2*(k+1)) k s))

/-- At a fixed positive characteristic the finite reduction and its table values
are chosen before the length, the circuit, and its ground field. -/
theorem fixed_prime_tables (p : ℕ) [Fact p.Prime] [CharP K p] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
      PreservesTables G aux y ∧
      ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F p],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) → NumberedClosure E k s ord := by
  obtain ⟨E, fE, cE, finiteE, y, _, preserve⟩ := G.finiteFieldWith aux p
  refine ⟨E, fE, cE, finiteE, y, preserve, ?_⟩
  intro k s ord F _ _ hp
  apply numbered_signed_tableClosure
  apply borderSize_le_iff.mp
  rw [borderSize_intCast_eq (K := E) (F := F) p]
  exact borderSize_le_iff.mpr hp

/-- In characteristic zero one prime works for the fixed layouts and every
coordinate in the coefficient vector, with bounded residue degree and polynomial
prime bit length. The exclusion size and residue-degree bound precede the length. -/
theorem varying_prime_tables [CharZero K] (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ e B : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharZero F],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e ∧
          ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : G.Entry ⊕ ι → E),
            Nat.card E ≤ p^B ∧ PreservesTables G aux y ∧ NumberedClosure E k s ord := by
  obtain ⟨z,B,hz,reduce⟩ := G.goodReductionWith aux
  let e := Nat.clog 2 z.natAbs
  refine ⟨e,B,?_⟩
  intro k s ord F _ _ hp
  have numbered : BorderApprox (k+1) s (map (Int.castRingHom F) (rename ord (Pstar (k+1)))) := by
    rw [map_rename, borderApprox_rename_equiv_iff]
    exact hp
  obtain ⟨p,prime,bitBound,avoid,closure⟩ := ParseTable.exists_prime_preserving_tableClosure
    (rename ord (Pstar (k+1))) k s e z hz (Nat.le_pow_clog (by decide) _) numbered
  obtain ⟨E,fE,cE,finiteE,y,cardE,_,preserve⟩ := reduce p prime avoid
  refine ⟨p,prime,bitBound,E,fE,cE,finiteE,y,cardE,preserve,?_⟩
  unfold NumberedClosure
  rw [Branch.numberedTable_image]
  exact closure (AlgebraicClosure E)

/-- The reduced shortening has the original number of terms, the very same
placed networks, and the same strict saving. -/
noncomputable def reducedIdentity (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) : PaidIdentity E D m :=
  G.specializeWith aux y h

omit [Fintype ι] in
/-- Integral relations in just the auxiliary table block survive in the common reduction. -/
theorem preserves_aux (G : PaidIdentity K D m) (aux : ι → K) {E : Type*} [Field E]
    (y : G.Entry ⊕ ι → E) (h : PreservesTables G aux y) (f : MvPolynomial ι ℤ)
    (hf : eval₂Hom (Int.castRingHom K) aux f = 0) :
    eval₂Hom (Int.castRingHom E) (y ∘ Sum.inr) f = 0 := by
  have hr := h (rename (Sum.inr : ι → G.Entry ⊕ ι) f)
  simpa [eval₂Hom_rename, Function.comp_def, hf] using hr

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonField
section
/-! # Polynomial bit bounds for a common reduction of the whole signed diagonal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type}

/-- The common prime, finite field and scalar entries chosen before any live
or substituted pin in the diagonal program. -/
structure CommonField (G : PaidIdentity K D m) (aux : ι → K) (q k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) where
  /-- Characteristic of the finite computation. -/
  p : ℕ
  prime : p.Prime
  fixed : q = 0 ∨ p = q
  /-- Finite field containing the common scalar entries. -/
  E₀ : Type
  [field : Field E₀]
  [char_p : CharP E₀ p]
  [finite : Finite E₀]
  /-- Reduction of each fixed shortening and auxiliary table position. -/
  entry : G.Entry ⊕ ι → E₀
  preserves : PreservesTables G aux entry
  closure : NumberedClosure E₀ k s ord

attribute [instance] CommonField.field CommonField.char_p CommonField.finite

/-- One polynomial bounds the prime bit length, and one fixed exponent bounds
the residue field degree, for every length and every small circuit. The fields
in the border hypothesis may vary with the length. -/
theorem commonField_of_borderApprox [Fintype ι] (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ B A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ R : CommonField G aux q k s ord, Nat.card R.E₀ ≤ R.p ^ B ∧
          Nat.clog 2 R.p ≤ A * (2*(k+1)+s+1)^C := by
  rcases CharP.char_is_prime_or_zero K q with hq | rfl
  · let : Fact q.Prime := ⟨hq⟩
    obtain ⟨E, fE, cE, finiteE, y, hy, all⟩ := fixed_prime_tables.{u,v} q G aux
    refine ⟨Nat.card E, Nat.clog 2 q, 0, ?_⟩
    intro k s ord F _ _ hp
    let R : CommonField G aux q k s ord :=
      ⟨q,hq,Or.inr rfl,E,y,hy,all k s ord F hp⟩
    refine ⟨R, ?_, by simp [R]⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq.two_le _))
  · let := CharP.charP_to_charZero K
    obtain ⟨e,B,all⟩ := varying_prime_tables.{u,v} G aux
    obtain ⟨A,C,bound⟩ := ParseTable.exists_uniform_tablePrimeExponent_bound
    refine ⟨B,A*(e+1)^C,C,?_⟩
    intro k s ord F _ _
    let := CharP.charP_to_charZero F
    intro hp
    obtain ⟨p,prime,hpSize,E,fE,cE,finiteE,y,hcard,hy,hclosure⟩ := all k s ord F hp
    let R : CommonField G aux 0 k s ord :=
      ⟨p,prime,Or.inl rfl,E,y,hy,hclosure⟩
    refine ⟨R,hcard,?_⟩
    let M := 2*(k+1)+s+e
    have hexp := bound (Fin (2*(k+1))) k s e M (by simp [M]; omega) (by dsimp [M]; omega)
      (by dsimp [M]; omega) (by dsimp [M]; omega)
    change Nat.clog 2 p ≤ _
    calc
      Nat.clog 2 p ≤ ParseTable.tablePrimeExponent (Fin (2*(k+1))) k s e :=
        Nat.clog_le_of_le_pow hpSize
      _ ≤ A * (M+1)^C := hexp
      _ ≤ A * ((e+1)*(2*(k+1)+s+1))^C := by
        gcongr
        dsimp [M]
        nlinarith
      _ = _ := by rw [mul_pow]; ring

/-- The actual shortening over the chosen field. Its local tables read the first
block of the jointly chosen tuple, so later scalar extensions use those same values. -/
noncomputable def CommonField.shortening {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord) :
    PaidIdentity R.E₀ D m := reducedIdentity G aux R.entry R.preserves

/-- Specialization leaves each concrete placed network available for the fixed compiler. -/
theorem CommonField.shortening_network {G : PaidIdentity K D m} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} (R : CommonField G aux q k s ord)
    (a : Fin G.count) : R.shortening.net a = G.net a := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonBranch
section
/-! # The arithmetic branch of the signed family in the common coefficient field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Crossing Branch
open scoped Classical

variable {K : Type*} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}

/-- The entire signed target vector, using the variable numbering of the actual branch. -/
noncomputable abbrev signedTarget (E : Type*) [Field E] (k : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :=
  Int.castRingHom E ∘ coeffVector (k+1) (rename ord (Pstar (k+1)))

/-- The advised chart equations on the full signed universal table. -/
noncomputable def signedEquations (E : Type*) [Field E] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (advice : CurveAdvice E (pairedTableParameters (k+1) s)) :=
  let n := k+1
  letI := Fintype.ofFinite (DegreeMonomial (Fin (2*n)) n)
  advice.equations (numberedTable E (2*n) k s) (signedTarget E k ord)
    (pairedDegreeExponent n) ((n+1)^(2*n))

/-- The finite extension, scalar advice and actual nonsingular geometric branch
used for every query at this length. -/
structure AdvisedBranch (R : CommonField G aux q k s ord) where
  /-- Finite extension in which all the advised rows are defined. -/
  E : IntermediateField R.E₀ (AlgebraicClosure R.E₀)
  [finite : Finite E]
  /-- Chosen chart, slicing scalars, coordinate pins and displacement. -/
  advice : CurveAdvice E (pairedTableParameters (k+1) s)
  degree : ∀ i, (signedEquations E k s ord advice i).totalDegree ≤ 2*k+3
  /-- The nonsingular function-field branch through the prescribed coefficients. -/
  branch : GeometricBranch (numberedTable E (2*(k+1)) k s) (signedTarget E k ord)
    (fun i => genericRow (signedEquations E k s ord advice i))
  [finiteResidue : Finite (IsLocalRing.ResidueField branch.place)]

attribute [instance] AdvisedBranch.finite AdvisedBranch.finiteResidue

private theorem log_product_bound {a b c n : ℕ} (h : n ≤ a * max b 1 * max c 1) :
    Nat.clog 2 n ≤ Nat.clog 2 a + Nat.clog 2 b + Nat.clog 2 c := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, pow_add]
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ?_) ?_)
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow
  · exact max_le (Nat.le_pow_clog (by decide) _) Nat.one_le_two_pow

/-- The table closure from the common specialization supplies one finite branch.
Its field bit length costs only the initial constants and the two bounded
geometric choices. -/
theorem CommonField.exists_advisedBranch (R : CommonField G aux q k s ord) :
    ∃ chart : AdvisedBranch R, Nat.clog 2 (Nat.card chart.E) ≤
      Nat.clog 2 (Nat.card R.E₀) + pairedChoiceBitBudget (k+1) s := by
  let := Fintype.ofFinite R.E₀
  have hc := numbered_branch_of_tableClosure R.E₀ (AlgebraicClosure R.E₀)
    k s (rename ord (Pstar (k+1))) R.closure
  obtain ⟨E,hE,hcard,a,deg,b,hb⟩ := hc
  let chart : AdvisedBranch R := ⟨E,a,deg,b⟩
  refine ⟨chart,?_⟩
  have ht := log_product_bound hcard
  change Nat.clog 2 (Nat.card E) ≤ _
  rw [Nat.card_eq_fintype_card (α := R.E₀)]
  dsimp only [pairedChoiceBitBudget]
  rw [show 2*(k+1)-1 = 2*k+1 by omega, show 2*k+1+1 = 2*k+2 by omega, ← Nat.add_assoc]
  exact ht

/-- The same chosen entries, cast into the finite chart field, satisfy every
joint relation from the original shortening and cube. -/
theorem AdvisedBranch.preserves_tables {R : CommonField G aux q k s ord}
    (chart : AdvisedBranch R) :
    PreservesTables G aux (algebraMap R.E₀ chart.E ∘ R.entry) := by
  intro f hf
  have h := congrArg (algebraMap R.E₀ chart.E) (R.preserves f hf)
  rw [map_zero] at h
  have hc : (algebraMap R.E₀ chart.E).comp (Int.castRingHom R.E₀) =
      Int.castRingHom chart.E := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hc, Function.comp_def] using h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonAdvice
section
/-! # Joint finite table, chart and advice bounds before the live pin choice -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing MvPolynomial Branch VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- Scalar storage for the fixed tables and the advised chart rows, including
the output offset of each weighted row. One extra bit per field word allows a
positive word width. The chart index and its pinned-coordinate mask are counted
in the final summand. -/
noncomputable def chartBitBudget (u h fieldBits primeBits : ℕ) : ℕ :=
  primeBits + (u + h*(h+3)+1)*(fieldBits+1) + 2*(h+1)

private theorem field_clog_of_card {p B f : ℕ} (hf : f ≤ p^B) :
    Nat.clog 2 f ≤ Nat.clog 2 p * B := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact hf.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) B)

/-- For all lengths and every field of a fixed characteristic, a small border
circuit yields one common finite scalar field, one nonsingular arithmetic
branch and a polynomial bound for the scalar data, before any pin is selected. -/
theorem joint_advice_of_borderApprox (q : ℕ) [CharP K q]
    (G : PaidIdentity K D m) (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s : ℕ) (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
      (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
            (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) ≤ A*(2*(k+1)+s+2)^C := by
  obtain ⟨B,A,C,select⟩ := commonField_of_borderApprox.{u,v} q G aux
  obtain ⟨a,c,choice⟩ := uniform_paired_choice_bits
  let u := Fintype.card (G.Entry ⊕ ι)
  let prime (M : ℕ) := A*M^C
  let field (M : ℕ) := prime M * B + a*(M+1)^c
  let h (M : ℕ) := M*M + M^2*M^3
  let bound (M : ℕ) := chartBitBudget u (h M) (field M) (prime M)
  have hi := PolynomiallyBounded.id
  have hp : PolynomiallyBounded prime := (PolynomiallyBounded.const A).mul (hi.pow C)
  have hf : PolynomiallyBounded field :=
    (hp.mul (PolynomiallyBounded.const B)).add ((PolynomiallyBounded.const a).mul ((hi.add (PolynomiallyBounded.const 1)).pow c))
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have hb : PolynomiallyBounded bound :=
    (hp.add ((((PolynomiallyBounded.const u).add (hh.mul (hh.add (PolynomiallyBounded.const 3)))).add (PolynomiallyBounded.const 1)).mul
      (hf.add (PolynomiallyBounded.const 1)))).add ((PolynomiallyBounded.const 2).mul (hh.add (PolynomiallyBounded.const 1)))
  obtain ⟨a',c',upper⟩ := hb.exists_global_bound
  refine ⟨a',c',?_⟩
  intro k s ord F _ _ hp'
  obtain ⟨R,hbase,hprime⟩ := select k s ord F hp'
  obtain ⟨chart,he⟩ := R.exists_advisedBranch
  let M := 2*(k+1)+s+1
  have h₁ : pairedTableParameters (k+1) s ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    have hn : k+1 ≤ M := by dsimp [M]; omega
    have h2 : 2*(k+1) ≤ M := by dsimp [M]; omega
    change M*(2*(k+1)) + (k+1)^2*M^3 ≤ M*M + M^2*M^3
    gcongr
  have h₂ : Nat.clog 2 (Nat.card chart.E) ≤ field M := by
    refine he.trans (Nat.add_le_add ?_ (choice M (k+1) s (by dsimp [M]; omega) (by dsimp [M]; omega)))
    exact (field_clog_of_card hbase).trans (Nat.mul_le_mul_right _ hprime)
  refine ⟨R,chart,?_⟩
  calc
    _ ≤ bound M := by
      dsimp only [bound, chartBitBudget, u]
      gcongr
    _ ≤ _ := upper M

variable {a b h copies width : ℕ}

/-- The common finite chart field also realizes the fixed cube table identity,
at the exact same scalar addresses used in the diagonal tally. -/
theorem AdvisedBranch.cube_tables {G : PaidIdentity K D m}
    {x : Cube.TableEntry a b h copies width → K} (hx : Cube.ValidTables x)
    {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField G x q k s ord}
    (chart : AdvisedBranch R) :
    Cube.ValidTables (fun j => algebraMap R.E₀ chart.E (R.entry (Sum.inr j))) :=
  hx.specializeWith G (algebraMap R.E₀ chart.E ∘ R.entry) chart.preserves_tables

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueNumberedExpansion
section
/-!
# Relabeling the assigned terms of a substituted row

The production labels read by the physical network and the numbers read by the
residue evaluator index the same coefficient parameters. Numbering a complete
expansion preserves its weights and sends each exponent vector to the
correspondingly numbered exponent vector, including repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Branch ParseTable
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]
variable {E : Type*} [Field E]

/-- The numbered contraction used at the geometric branch is precisely the relabeling
of the signed diagonal's substituted polynomial. -/
theorem numberedSubstituted_eq_rename (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    numberedSubstituted E k s e layout pins = rename (numberedLabelEquiv e k s)
      (substituted E k s layout pins) := by
  have hm (μ : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :
      numberedMonomial e μ = degreeEquiv e (k+1) μ :=
    Subtype.ext (degreeEquiv_val e μ).symm
  simp only [numberedSubstituted, substituted, map_sum, map_prod, hm, numberedTable_reindex]

/-- Any assignment expansion of the physical row yields the same assignment
expansion on the numbered variables after mapping every multiplicity vector. -/
theorem numberedSubstituted_expand {Path : Type*} [Fintype Path] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (μ : Path → PairedParameters k s →₀ ℕ) (a : Path → E)
    (hex : substituted E k s layout pins = ∑ i, monomial (μ i) (a i)) :
    numberedSubstituted E k s e layout pins =
      ∑ i, monomial ((μ i).mapDomain (numberedLabelEquiv e k s)) (a i) := by
  rw [numberedSubstituted_eq_rename, hex, map_sum]
  simp only [rename_monomial]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueSignedBranch
section
/-!
# The boundary row for the signed family at a nonsingular arithmetic place

The power and nonzero pin are chosen at the branch before the physical
layouts, literals, and input pins. A place above the prescribed full table
coefficients supplies the Laurent specialization of every row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Prime-field scalar action used to read the finite residue field. -/
noncomputable local instance residueScalars : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Quantitative residue action on the signed physical contraction, using the actual
finite-field chart equations and the original regularity/nonunit conditions at the place. -/
theorem signed_branch_rows (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    ∃ u > 0, p^u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧
      ∃ Ω : Index β (Fin h) H → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : Index β (Fin h) H),
        ∑ j, pinEntry (entryWeight p B H (p^u) (pow_pos (Fact.out : p.Prime).pos u) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  intro h S H
  let ρ := branchLaurentExpansion p π hπ K
  let φ := ρ.comp (algebraMap E K)
  let v := ρ ∘ x
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  have hout (a) : 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order ∧
      (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 = algebraMap (ZMod p) (ResidueField V) (c a) := by
    have ha := completed_prime_output V p π hπ (c a) (hy a) (hc a)
    have hm := map_eval₂Hom (algebraMap E K) x ρ (numberedTable E _ k s a)
    change 0 ≤ (ρ (eval₂Hom (algebraMap E K) x _)).order ∧
      (ρ (eval₂Hom (algebraMap E K) x _)).coeff 0 = _ at ha
    rw [hm] at ha
    exact ha
  obtain ⟨_, u, hu, _, hbound, hfix, hΩ, ha⟩ := quantitative_residue_pins V p π hπ t ht h0 x hgen g hg hJ B L
  refine ⟨u, hu, hbound, hfix, _, hΩ, ?_⟩
  intro layout pins i
  exact numbered_signed_pinRow p k s e φ v B H L (p^u) (pow_pos (Fact.out : p.Prime).pos u)
    g _ ha layout pins hL (fun a => (hout a).1) (fun a => (hout a).2) i

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedTallies
section
/-! # Number the actual subtotal words in the same order as the arithmetic branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial ParseTable
open scoped BigOperators Classical

variable {Team Team' Param Param' Gadget E : Type*} [Fintype Team] [Fintype Team']
    [Fintype Param] [Fintype Param'] [Fintype Gadget] [Field E] {b : ℕ}

namespace Tally

/-- Relabel both arrays without changing any occurrence. The team map is the
physical row-major enumeration and the parameter map is the chosen numbering
of the actual grammar labels. -/
def renumber (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) : Tally Team' Param' Gadget b where
  powers i p j := t.powers (teams.symm i) (params.symm p) j
  counts i g := t.counts (teams.symm i) g

omit [Fintype Gadget] in
/-- Numbering sends the formal exponent through the ordinary domain map. -/
theorem renumber_exponents (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) :
    (t.renumber teams params).exponents = t.exponents.mapDomain params := by
  simp only [exponents, Finsupp.mapDomain_finsetSum, batchExponent, Finsupp.mapDomain_single]
  apply Fintype.sum_equiv teams.symm
  intro i
  apply Fintype.sum_equiv params.symm
  intro p
  simp only [renumber, Equiv.apply_symm_apply]
  rfl

omit [Fintype Param] [Fintype Param'] in
/-- Scalar multiplicities use the identical table-position alphabet. -/
theorem renumber_coefficient (teams : Team ≃ Team') (params : Param ≃ Param')
    (t : Tally Team Param Gadget b) (values : Gadget → E) :
    (t.renumber teams params).coefficient values = t.coefficient values := by
  unfold coefficient
  apply Finset.prod_congr rfl
  intro g _
  exact congrArg (fun a : ℕ => values g ^ a) (teams.symm.sum_comp (fun i => t.counts i g))

end Tally

/-- The physical expansion, in the exact team and parameter coordinates
required by the numbered signed branch and the native subtotal reader. -/
theorem numbered_tally_expansion {Pin Wire Proc Path : Type*}
    [Fintype Wire] [Fintype Proc] [Fintype Path] (k s : ℕ)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (teams : Team ≃ Team') (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) (values : Gadget → E)
    (t : Path → Tally Team (PairedParameters k s) Gadget b)
    (h : substituted E k s layout pins = ∑ j, monomial (t j).exponents ((t j).coefficient values)) :
    numberedSubstituted E k s ord layout pins =
      ∑ j, monomial ((t j).renumber teams (numberedLabelEquiv ord k s)).exponents
        (((t j).renumber teams (numberedLabelEquiv ord k s)).coefficient values) := by
  simp only [Tally.renumber_exponents, Tally.renumber_coefficient]
  exact numberedSubstituted_expand k s ord layout pins _ _ h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueBranchDiagonal
section
/-!
# Contradiction at the completed arithmetic branch

The fixed Frobenius power and distinguished nonzero pin are selected before
the choice of any processor program or input layout. At least one live column
then differs from the assignment evaluator with its extra unit branch. This
is the algebraic contradiction at the end of §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins ResidueBox Residue.JetRing Branch Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Every layout and term expansion, chosen after the distinguished pin, is
incompatible with the proposed column identity (11.3) for all live pins. -/
theorem branch_excludes_unit_evaluator (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    signed_branch_rows (Pin := Pin) (Wire := Wire) V p π hπ t ht h0 k s e x hgen g hg hJ B L hL hy hc
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ResidueGeometricBranch
section
/-!
# Applying the residue diagonal to the geometric branch of Proposition 9.2

The affine time coordinate and Jacobian are recovered from the generic
equations over `E(t)`. The discrete place provides its own uniformizer
and preserves the original prime-field boundary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResidueBox ResiduePins Residue.JetRing Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a nonzero pin acting on every signed row. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_rows (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ Ω : I → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : I),
        ∑ j, pinEntry (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  let F := DeformationField E
  let K := branch.L
  let V := branch.place
  let ψ := (algebraMap F K).comp (algebraMap (Polynomial E) F)
  let : Algebra (Polynomial E) K := ψ.toAlgebra
  let : IsScalarTower (Polynomial E) F K := .of_algebraMap_eq fun _ => rfl
  have he : ψ.comp Polynomial.C = algebraMap E K := by
    apply RingHom.ext
    intro a
    change algebraMap F K (algebraMap (Polynomial E) F (algebraMap E (Polynomial E) a)) = _
    rw [← IsScalarTower.algebraMap_apply E (Polynomial E) F, ← IsScalarTower.algebraMap_apply E F K]
  let : IsScalarTower E (Polynomial E) K := .of_algebraMap_eq fun a => (RingHom.congr_fun he a).symm
  let : CharP K p := charP_of_injective_ringHom (algebraMap E K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsDiscreteValuationRing V := branch.discrete
  let coeff : E →+* V := (algebraMap E K).codRestrict V.toSubring
    (finite_constants_regular (algebraMap E K) V)
  let : CharP V p := charP_of_injective_ringHom coeff.injective p
  let : CharP (ResidueField V) p := charP_of_injective_ringHom ((residue V).comp coeff).injective p
  let : Finite (ResidueField V) := inferInstanceAs (Finite (ResidueField branch.place))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hψ : Function.Injective ψ := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let t : Kˣ := Units.mk0 (ψ Polynomial.X) ((map_ne_zero_iff ψ hψ).mpr Polynomial.X_ne_zero)
  obtain ⟨hg,hJ⟩ := branch_affine_equations branch
  change ∀ i, eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (g i) = 0 at hg
  change eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (boxJacobian g) ≠ 0 at hJ
  rw [he] at hg hJ
  rw [eval_boxJacobian] at hJ
  apply signed_branch_rows V p π hπ t rfl branch.parameter_zero k s e
    branch.x branch.generates g hg hJ B L hL
  · exact fun i => (branch.outputs i).1
  · intro i
    have hc := (branch.outputs i).2
    change eval₂ (algebraMap E K) branch.x (numberedTable E _ k s i) -
      algebraMap E K ((Int.castRingHom E) ((rename e (Pstar (k+1))).coeff i.val)) ∈ V.nonunits at hc
    have hh (z : ℤ) : algebraMap E K (Int.castRingHom E z) =
        algebraMap (ZMod p) K (Int.castRingHom (ZMod p) z) := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap E K).comp (Int.castRingHom E))
        ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))) z
    simpa only [coeffVector, coeff_map, hh] using hc

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a distinguished nonzero pin. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_excludes_unit_evaluator (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    geometric_branch_rows (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0192x2
section


-- SOURCE OAI.Computability.BorderVNP.ResidueAdviceBudget
section
/-! # Uniform gate bound for the actual arithmetic-branch advice equations

Numbering the table coordinates and clearing its deformation parameter leaves a
degree-five bound, uniform in the advice field and the selected affine chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable

/-- A concrete common majorant for every arithmetic-branch advice equation. -/
theorem adviceGateBudget_le {v k s M : ℕ} (hv : v ≤ M) (hk : k ≤ M) (hs : s ≤ M) :
    adviceGateBudget v k s ≤ 64 * (M+1)^5 := by
  have hcount : parameterCount v k s ≤ (v+s+1)*v + (k+1)^2*(v+s+1)^3 := by
    simpa only [parameterCount, Fintype.card_fin] using parameter_count_le (Fin v) k s
  unfold adviceGateBudget tableGateBudget
  calc
    _ ≤ (k+1)*(v+s+1)*(2*v+3*((k+1)*(v+s+1)*(v+s+1))) +
        2*((v+s+1)*v + (k+1)^2*(v+s+1)^3 + 1) + 7 := by gcongr
    _ ≤ (M+1)*(M+M+1)*(2*M+3*((M+1)*(M+M+1)*(M+M+1))) +
        2*((M+M+1)*M + (M+1)^2*(M+M+1)^3 + 1) + 7 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Polynomial coordinate, degree and circuit-size parameters give polynomial advice
gate counts, with the same exponent five in their common majorant. -/
theorem polynomiallyBounded_adviceGateBudget {v k s : ℕ → ℕ}
    (hv : PolynomiallyBounded v) (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => adviceGateBudget (v n) (k n) (s n)) := by
  let h := ((hv.add hk).add hs).add (.const 1)
  apply ((PolynomiallyBounded.const 64).mul (h.pow 5)).of_le
  intro n
  exact adviceGateBudget_le (M := v n+k n+s n) (by omega) (by omega) (by omega)

end Branch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBranchScale
section
/-! # The selected arithmetic data fit the signed diagonal at the paper's scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Branch MvPolynomial
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]

/-- At every sufficiently large length a small circuit yields an advised branch
whose entire chart and fixed scalar data fit in an arbitrarily small fixed
fraction of one batch. This choice precedes all pin and routing choices. -/
theorem eventually_advised_branches (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k, k+1 = n → ∀ s ≤ stretch σ n,
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
        BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
          ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
            factor * chartBitBudget (Fintype.card (G.Entry ⊕ ι)) (pairedTableParameters (k+1) s)
              (Nat.clog 2 (Nat.card chart.E)) (Nat.clog 2 R.p) < stretch ρ n := by
  obtain ⟨A,C,select⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (factor*A*5^C) C] with n hbudget
  intro k hk s hs ord F _ _ hp
  obtain ⟨R,chart,hc⟩ := select k s ord F hp
  refine ⟨R,chart,?_⟩
  have hm : 2*(k+1)+s+2 ≤ 5*adviceScale σ ρ n := by
    unfold adviceScale
    omega
  calc
    _ ≤ factor*(A*(2*(k+1)+s+2)^C) := Nat.mul_le_mul_left factor hc
    _ ≤ factor*(A*(5*adviceScale σ ρ n)^C) := by gcongr
    _ = factor*A*5^C*adviceScale σ ρ n^C := by rw [mul_pow]; ring
    _ < _ := hbudget

/-- Every monomial from the chosen unary powers, including unrestricted choices,
fits this Section 11 degree bound. -/
def batchDegree (teams h r k : ℕ) : ℕ :=
  teams * h * (2 ^ Nat.clog 2 (r*(2*k+1)+1) - 1)

/-- This covers the full substituted row at every choice of external pins. -/
theorem processors_fit_degree (teams h r k : ℕ) (hh : 1 ≤ h) :
    Fintype.card (Fin teams × Fin r) * (2*k+1) ≤ batchDegree teams h r k := by
  have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
  have hbits : r*(2*k+1) ≤ 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by omega
  simp only [Fintype.card_prod, Fintype.card_fin, batchDegree]
  rw [Nat.mul_assoc teams r]
  exact (Nat.mul_le_mul_left teams hbits).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Binary length of the full degree bound depends logarithmically on both
replication counts, the number of parameters, and the parse degree. -/
theorem batchDegree_bits (teams h r k : ℕ) :
    Nat.clog 2 (batchDegree teams h r k + 1) ≤
      Nat.clog 2 (teams+1) + Nat.clog 2 (h+1) + Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
  let b := Nat.clog 2 (r*(2*k+1)+1)
  have z : r*(2*k+1)+1 ≤ (r+1)*(2*k+2) := by nlinarith
  have w : b ≤ Nat.clog 2 (r+1) + Nat.clog 2 (2*k+2) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact z.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc (Nat.clog 2 (teams+1) + _) _ _, pow_add, pow_add]
  have hb : 1 ≤ 2^b := Nat.one_le_two_pow
  calc
    batchDegree teams h r k + 1 ≤ (teams+1)*(h+1)*2^b := by
      change teams*h*(2^b-1)+1 ≤ _
      have hl := Nat.sub_le (2^b) 1
      nlinarith only [Nat.mul_le_mul_left (teams*h) hl, hb, Nat.zero_le (teams*2^b), Nat.zero_le (h*2^b)]
    _ ≤ _ := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
      (Nat.pow_le_pow_right (by decide) w)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReaderInputs
section
/-! # A common numerical bound for the inputs to the residue reader

The count of terms in a batch may be stretched-exponential. The reader
works with its binary length and with the polynomial-size table parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial VPVNP
open scoped Classical

universe u v

variable {K : Type v} [Field K] {D m : ℕ} {ι : Type} {G : PaidIdentity K D m}
variable {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
variable {R : CommonField G aux q k s ord}

/-- Sum of the degrees of the actual chosen deformation equations. -/
noncomputable def AdvisedBranch.degreeSum (chart : AdvisedBranch R) : ℕ :=
  ∑ i, (signedEquations chart.E k s ord chart.advice i).totalDegree

theorem AdvisedBranch.degreeSum_le (chart : AdvisedBranch R) :
    chart.degreeSum ≤ pairedTableParameters (k+1) s * (2*k+3) := by
  apply (Finset.sum_le_sum (fun i _ => chart.degree i)).trans_eq
  simp

private theorem clog_two_le (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- A ceiling for each input of the uniform finite-field matrix reader. -/
structure ReaderInputs [Fintype ι] (chart : AdvisedBranch R) (teams r multBits T : ℕ) : Prop where
  parameters : pairedTableParameters (k+1) s ≤ T
  degrees : Nat.clog 2 (chart.degreeSum + 1) ≤ T
  monomials : Nat.clog 2 (batchDegree teams (pairedTableParameters (k+1) s) r k + 1) ≤ T
  fieldBits : Nat.clog 2 (Nat.card chart.E) ≤ T
  gates : adviceGateBudget (2*(k+1)) k s ≤ T
  labels : Fintype.card (G.Entry ⊕ ι) ≤ T
  multiplicities : multBits ≤ T

/-- All seven reader inputs are bounded by one polynomial. The ceiling on the
batch count is logarithmic. The number of teams and the binary width of each
expanded multiplicity are separate parameters of the physical construction. -/
theorem common_reader_inputs [Fintype ι] (q : ℕ) [CharP K q] (G : PaidIdentity K D m)
    (aux : ι → K) :
    ∃ A C : ℕ, ∀ (k s teams r multBits M : ℕ), 2*(k+1)+s+1 ≤ M → teams ≤ M →
      Nat.clog 2 (r+1) ≤ M → multBits ≤ M →
      ∀ (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (F : Type u) [Field F] [CharP F q],
      BorderApprox (k+1) s (map (Int.castRingHom F) (Pstar (k+1))) →
        ∃ (R : CommonField G aux q k s ord) (chart : AdvisedBranch R),
          ReaderInputs chart teams r multBits (A*(M+1)^C) := by
  obtain ⟨A,C,chooseChart⟩ := joint_advice_of_borderApprox.{u,v} q G aux
  let u := Fintype.card (G.Entry ⊕ ι)
  let h (M : ℕ) := M*M + M^2*M^3
  let budget (M : ℕ) := h M + (h M*(M+3)+1) + (3*M+h M+4) + A*(M+1)^C + 64*(M+1)^5 + u + M
  have hi := PolynomiallyBounded.id
  have hh : PolynomiallyBounded h := (hi.mul hi).add ((hi.pow 2).mul (hi.pow 3))
  have degreeCost := (hh.mul (hi.add (.const 3))).add (.const 1)
  have bitCost := (((PolynomiallyBounded.const 3).mul hi).add hh).add (.const 4)
  have adviceCost := (PolynomiallyBounded.const A).mul ((hi.add (.const 1)).pow C)
  have gateCost := (PolynomiallyBounded.const 64).mul ((hi.add (.const 1)).pow 5)
  have hbudget : PolynomiallyBounded budget :=
    ((((((hh.add degreeCost).add bitCost).add adviceCost).add gateCost).add (.const u)).add hi)
  obtain ⟨A',C',uniform⟩ := hbudget.exists_global_bound
  refine ⟨A',C',?_⟩
  intro k s teams r mb M hM hteams hr hmb ord F _ _ hp
  obtain ⟨R,chart,hdata⟩ := chooseChart k s ord F hp
  have hn : k+1 ≤ M := by omega
  have hv : 2*(k+1) ≤ M := by omega
  let count := pairedTableParameters (k+1) s
  have hcount : count ≤ h M := by
    refine (pairedTableParameters_le ..).trans ?_
    change (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 ≤ M*M+M^2*M^3
    gcongr
  have hsum := (clog_two_le (chart.degreeSum+1)).trans
    (Nat.succ_le_succ (chart.degreeSum_le.trans (Nat.mul_le_mul hcount (show 2*k+3 ≤ M+3 by omega))))
  have hdeg := batchDegree_bits teams count r k
  have hmono : Nat.clog 2 (batchDegree teams count r k + 1) ≤ 3*M+h M+4 := by
    have ht := clog_two_le (teams+1)
    have hh := clog_two_le (count+1)
    have hk := clog_two_le (2*k+2)
    omega
  let f := Nat.clog 2 (Nat.card chart.E)
  have hfield : f ≤ A*(M+1)^C := by
    have hf : f ≤ chartBitBudget u count f (Nat.clog 2 R.p) := by
      unfold chartBitBudget
      nlinarith [Nat.zero_le ((u+count*(count+3))*f)]
    exact (hf.trans hdata).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) _))
  have hg := adviceGateBudget_le hv (show k ≤ M by omega) (show s ≤ M by omega)
  have hu := uniform M
  dsimp only [budget] at hu
  refine ⟨R,chart,⟨hcount.trans ?_,hsum.trans ?_,hmono.trans ?_,hfield.trans ?_,hg.trans ?_,?_,?_⟩⟩
  all_goals omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNative
section
/-!
# The physical program in the signed contraction

Fix one validator before choosing the processor length. Its prefix occupies
actual literal slots. The remaining slots may encode site descriptions,
residue advice, pin indices, links, or unused zero fields. The same eventual
length threshold covers every choice of these bits and every processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {Port State : Type} [DecidableEq Port] [Fintype Port] [Fintype State]

/-- Every site in the physical contraction uses the same literal code.
The processor threshold is chosen before the number of sites, link layout,
program data and live pin. The decoded runs include their own prefixes. -/
theorem eventually_native_contraction (input : Port) (u : ℕ) (hu : 1 ≤ u)
    (hclock : 2 * (u + 2) + 1 ≤ 100) (code : StackCode Port State)
    (negative : State → Bool) (start : State) :
    let program := TeamClocked.machine input u code negative start
    ∀ᶠ n : ℕ in atTop, ∀ (Pin Wire Proc : Type) [Fintype Wire] [Fintype Proc]
      (layout : Proc → Fin n → InputSlot Pin Wire)
      (tails : Proc → List (InputSlot Pin Wire)),
      (∀ s, List.ofFn (layout s) =
        (programPrefix program).map InputSlot.literal ++ tails s) →
      ∀ pins, signedContraction layout pins =
        ∑ links, ∏ s, TeamStack.paths code negative (n ^ u) start
          (StackCompiler.labeledInput input
            (programPrefix program ++ (tails s).map (InputSlot.read pins links))) := by
  intro program
  filter_upwards [TeamClocked.eventually_prefix_value input u hu hclock code negative start]
    with n compiled
  intro Pin Wire Proc _ _ layout tails hprefix pins
  refine Finset.sum_congr rfl fun links _ => Finset.prod_congr rfl fun s _ => ?_
  let word := fun j => (layout s j).read pins links
  have hraw : List.ofFn word = programPrefix program ++ (tails s).map (InputSlot.read pins links) := by
    change List.ofFn (InputSlot.read pins links ∘ layout s) = _
    rw [← List.map_ofFn, hprefix s, List.map_append, List.map_map]
    simp [InputSlot.read, Function.comp_def]
  have len := congrArg List.length hraw.symm
  rw [List.length_ofFn] at len
  have h := compiled ((tails s).map (InputSlot.read pins links)) len
  change signedCount word = _
  rw [← hraw] at h ⊢
  change signedCount (List.ofFn word).get = _ at h
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast,
    Fin.cast_eq_self] using h

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLayout
section
/-!
# Literal, pin and link positions of the border diagonal

The first field of each physical processor is the literal, beginning with the
same program. The extra field of team zero carries the matrix pin consecutively
across its processors. Exterior blocks join equal processor numbers in the
two teams. The interior communication layout can be supplied independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- An internal edge name belongs to one team. An exterior bit belongs to an
unordered team pair, one processor number, and one slot of its direct link. -/
abbrev Wire (R r link : ℕ) (Edge : Type) :=
  (Fin (R + 1) × Edge) ⊕ (Routing.Block (R + 1) × Fin r × Fin link)

/-- Both ends of a direct physical link name the same unordered block. -/
def blockOf (u v : Fin (R + 1)) (hne : u ≠ v) : Routing.Block (R + 1) :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

/-- The designated team reads the first `d` available pin bits in processor
order. All later slots and all other teams' pin fields are fixed zeros. -/
def pinSlot (d : ℕ) (u : Fin (R + 1)) (j : Fin r) (a : Fin t) : InputSlot (Fin d) (Wire R r link Edge) :=
  if u = 0 then
    let position := finProdFinEquiv (j, a)
    if h : position.val < d then .pin ⟨position.val, h⟩ else .literal false
  else .literal false

/-- Each supplied pin bit occurs at exactly its processor-field position in team zero. -/
theorem pinSlot_at (hfit : d ≤ r * t) (i : Fin d) :
    let p := finProdFinEquiv.symm (i.castLE hfit)
    pinSlot (Edge := Edge) (link := link) d (0 : Fin (R + 1)) p.1 p.2 = .pin i := by
  dsimp only
  simp [pinSlot, Nat.mod_add_div, i.isLt]

/-- The exterior slot is ordered by the rank of the other team among those
different from the current one, then by its direct-link bit. -/
def exteriorSlot (u : Fin (R + 1)) (j : Fin r) (offset : Fin (R * link)) :
    InputSlot (Fin d) (Wire R r link Edge) :=
  let ij := finProdFinEquiv.symm offset
  .link (.inr (blockOf u (u.succAbove ij.1) (u.ne_succAbove ij.1), j, ij.2))

/-- The tail following the program literal. It includes the remaining
literal values, live pin field, exterior blocks, interior links and padding. -/
def tail (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) : List (InputSlot (Fin d) (Wire R r link Edge)) :=
  (List.ofFn fun a => InputSlot.literal (tailBits u j a)) ++
    (List.ofFn fun a : Fin (R * link) => exteriorSlot u j a) ++
    (List.ofFn fun a : Fin (programBits.length + t) => pinSlot d u j a) ++
    (List.ofFn fun a => (interior j a).elim (.literal false) fun e => .link (.inl (u, e))) ++
    List.replicate pad (.literal false)

/-- The two literal-width fields use precisely their declared lengths. -/
theorem length_raw (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) :
    (programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad u j).length =
      2 * (programBits.length + t) + R * link + inner + pad := by
  simp [tail]
  omega

/-- Each of the `n` inputs is an actual slot, even if it is only fixed padding. -/
def slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  let pad := n - (2 * (programBits.length + t) + R * link + inner)
  let raw : List (InputSlot (Fin d) (Wire R r link Edge)) := programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad site.1 site.2
  have hr : raw.length = n := (length_raw ..).trans (Nat.add_sub_of_le fit)
  fun j => raw.get (j.cast hr.symm)

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.TeamContractionLayout
section


/-! # Independent team sums in the signed diagonal contraction

Every exterior variable is shared by the two endpoint teams. Interior variables have a
team coordinate, so at fixed exterior data the interior assignments can be summed
independently. The bit read at every site is the actual `Diagonal.Layout.slots` bit,
including the whole program, the literal tail, the live pin, clamped interior positions
and the final zero padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Diagonal Diagonal.Layout
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- All exterior wire indices, one variable per physical direct-link bit. -/
abbrev Exterior (R r link : ℕ) := Routing.Block (R+1) × Fin r × Fin link

/-- A concrete input layout for all teams and processors of a diagonal contraction. -/
structure Wiring (R r t d link inner n : ℕ) (Edge : Type) where
  /-- Literal prefix of the common validator. -/
  program : List Bool
  /-- Pinned or otherwise fixed remainder of each processor's literal. -/
  literal : Fin (R+1) → Fin r → Fin t → Bool
  /-- Actual interior wire read at a processor position, or the constant-zero clamp. -/
  interior : Fin r → Fin inner → Option Edge
  /-- The physical fields all fit before zero padding to the common processor length. -/
  fits : 2*(program.length+t) + R*link + inner ≤ n

variable (G : Wiring R r t d link inner n Edge)

/-- The manuscript's physical slot at each input bit of a processor. -/
def Wiring.slot (site : Fin (R+1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  Layout.slots G.program G.literal G.interior d link G.fits site

/-- Exterior and independently indexed team-local assignments combine to one assignment
on exactly the wires of the diagonal. -/
def assignments (ext : Exterior R r link → Bool) (int : Fin (R+1) → Edge → Bool) :
    Wire R r link Edge → Bool := Sum.elim (fun p => int p.1 p.2) ext

/-- Reindexing the full assignment as exterior bits followed by all independent team
interior bits is a bijection, including when a wire family is empty. -/
def assignmentEquiv : ((Exterior R r link → Bool) × (Fin (R+1) → Edge → Bool)) ≃
    (Wire R r link Edge → Bool) where
  toFun p := assignments p.1 p.2
  invFun f := (fun j => f (.inr j), fun u e => f (.inl (u,e)))
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

/-- Local input word, with the interior bits named solely in this team. -/
def Wiring.word (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : Fin n → Bool :=
  fun i => (G.slot (u,j) i).read pin (assignments ext (fun _ => int))

def exteriorBit (ext : Exterior R r link → Bool) (u : Fin (R+1)) (j : Fin r)
    (i : Fin (R*link)) : Bool :=
  let p := finProdFinEquiv.symm i
  ext (blockOf u (u.succAbove p.1) (u.ne_succAbove p.1),j,p.2)

def pinBit (pin : Fin d → Bool) (u : Fin (R+1)) (j : Fin r) {m : ℕ} (a : Fin m) : Bool :=
  if u = 0 then
    let p := finProdFinEquiv (j,a)
    if h : p.val < d then pin ⟨p.val,h⟩ else false
  else false

/-- Unmodified sequence of bits inspected by the finite processor table. -/
def Wiring.input (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (int : Edge → Bool)
    (u : Fin (R+1)) (j : Fin r) : List Bool :=
  G.program ++ List.ofFn (G.literal u j) ++ List.ofFn (exteriorBit ext u j) ++
    List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a) ++
    List.ofFn (fun i => (G.interior j i).elim false int) ++
    List.replicate (n-(2*(G.program.length+t)+R*link+inner)) false

/-- Reading the actual physical slots only uses the selected team's interior assignment.
Both endpoints of an exterior bit read the same global exterior variable. -/
theorem Wiring.read_bits (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (fun i => (G.slot (u,j) i).read pin (assignments ext int)) =
      G.input pin ext (int u) u j := by
  have hp (i : Fin (G.program.length+t)) : (pinSlot (Edge := Edge) (link := link) d u j i).read pin
      (assignments ext int) = pinBit pin u j i := by
    by_cases hu : u = 0
    · simp only [pinSlot,pinBit,hu,ite_true]; split <;> rfl
    · simp only [pinSlot,pinBit,hu,ite_false]; rfl
  have hi (i : Fin inner) : ((G.interior j i).elim (.literal false) (fun e => .link (.inl (u,e))) :
      InputSlot (Fin d) (Wire R r link Edge)).read pin (assignments ext int) =
      (G.interior j i).elim false (int u) := by cases G.interior j i <;> rfl
  have he (i : Fin (R*link)) : (exteriorSlot (Edge := Edge) (d := d) u j i).read pin (assignments ext int) =
      exteriorBit ext u j i := rfl
  have hl (b : Bool) : (InputSlot.literal b).read pin (assignments ext int) = b := rfl
  change List.ofFn (InputSlot.read pin (assignments ext int) ∘ G.slot (u,j)) = _
  rw [← List.map_ofFn, Wiring.slot, ofFn_slots, Layout.tail]
  simp only [List.map_append, List.map_ofFn, List.map_replicate, List.map_map,
    Function.comp_def, he, hp, hi, hl, Wiring.input, List.append_assoc]
  rw [show (fun b : Bool => b) = id from rfl, List.map_id]

/-- The local word agrees position by position with the globally wired query. -/
theorem Wiring.read_eq (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Fin (R+1) → Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    (fun i => (G.slot (u,j) i).read pin (assignments ext int)) = G.word pin ext (int u) u j := by
  apply List.ofFn_injective
  exact (G.read_bits pin ext int u j).trans (G.read_bits pin ext (fun _ => int u) u j).symm

variable [Fintype Edge]

/-- Integer value of one team of signed universal processors, after fixing the exterior
inputs and pin. Each physical interior link is summed once. -/
noncomputable def Wiring.value (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  ∑ int : Edge → Bool, ∏ j : Fin r, signedCount (G.word pin ext int u j)

/-- Expand the local signed coefficients using their actual canonical `n^100`-tick
witnesses. Distinct processor choices contribute separately even at equal terminal states. -/
theorem Wiring.value_eq_witnesses (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) :
    G.value pin ext u = ∑ int : Edge → Bool, ∑ witnesses : Fin r → Fin (n^100) → Bool,
      ∏ j : Fin r, signedWitness (G.word pin ext int u j) (witnesses j) := by
  simp only [Wiring.value,signedCount_eq_sum_witnesses,Fintype.prod_sum]

/-- Exact decomposition of the signed contraction over the paper's actual slot layout:
sum over shared exterior assignments of the product of the independently summed teams. -/
theorem Wiring.contraction_eq (pin : Fin d → Bool) :
    signedContraction G.slot pin = ∑ ext, ∏ u, G.value pin ext u := by
  classical
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Wire R r link Edge → Bool =>
    ∏ proc, signedCount (fun j => (G.slot proc j).read pin links)
  have reindex : signedContraction G.slot pin = ∑ p, total (E p) := by
    unfold signedContraction
    apply Finset.sum_equiv E.symm (by simp)
    intro p _
    rw [E.apply_symm_apply]
  rw [reindex, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, G.value pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, signedCount (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro j _
  exact congrArg signedCount (G.read_eq pin ext ints u j)

end TeamContraction

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0211
section


-- SOURCE OAI.Computability.BorderVNP.FiniteTeamContraction
section
/-! # Field-valued processor teams with the physical diagonal wiring

The live contraction uses the manuscript's literal prefix, private and shared
link positions, and its zero-clamped slots. The same physical assignment can
be read as the ports of the repeated batch network. On each accepting native
trace, field weights also survive the unique extension to the checked team
history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Diagonal Crossing Packing Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]
variable {R r t d link inner n : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge)

/-- The value of the physical field processors in one team at fixed exterior data. -/
noncomputable def fieldValue [Fintype Edge] (F : Type*) [Field F] [Fintype F]
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (team : Fin (R+1)) : F :=
  ∑ int : Edge → Bool, ∏ j : Fin r, FPath.U F (G.word pin ext int team j)

/-- The actual physical contraction over all shared and interior bits. -/
noncomputable def fieldContraction [Fintype Edge] (F : Type*) [Field F] [Fintype F] (pin : Fin d → Bool) : F :=
  ∑ links : Layout.Wire R r link Edge → Bool, ∏ proc : Fin (R+1) × Fin r,
    FPath.U F (fun i => (G.slot proc i).read pin links)

/-- Reindex the physical assignments by shared bits and independent teams. -/
theorem fieldContraction_eq [Fintype Edge] (pin : Fin d → Bool) :
    fieldContraction G F pin = ∑ ext, ∏ team, fieldValue G F pin ext team := by
  let E := assignmentEquiv (R := R) (r := r) (link := link) (Edge := Edge)
  let total := fun links : Layout.Wire R r link Edge → Bool =>
    ∏ proc, FPath.U F (fun j => (G.slot proc j).read pin links)
  rw [show fieldContraction G F pin = ∑ p, total (E p) from (E.sum_comp total).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ext _
  rw [show (∏ u, fieldValue G F pin ext u) = ∑ ints : Fin (R+1) → Edge → Bool,
      ∏ u, ∏ j, FPath.U F (G.word pin ext (ints u) u j) from Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro ints _
  dsimp only [total]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => congrArg (FPath.U F) (G.read_eq pin ext ints u j)

/-- Insert each physical processor word into the corresponding nested pack ports. -/
def packInputs {P : Type} {bits : P → ℕ} (b K : ℕ) : (h : ℕ) →
    (PackPorts Unit b K h → Ports bits) → Ports (packWidth bits b K h)
  | 0, word, p => word (p.1,()) p.2
  | h+1, word, p => packInputs b K h (fun i => word (p.1,i)) p.2

/-- Each original processor reads its own word after the nesting of parallel copies. -/
theorem copyPorts_packInputs {P : Type} {bits : P → ℕ} (b K h : ℕ)
    (words : PackPorts Unit b K h → Ports bits) (i : PackPorts Unit b K h) :
    FiniteDiagonal.copyPorts b K h (packInputs b K h words) i = words i := by
  induction h with
  | zero => rfl
  | succ h ih => exact ih (fun j => words (i.1,j)) i.2

/-- Reindex the actual live wiring into precisely the team copies of the packed
network. Subsequent substitution can now use its original terminal order. -/
theorem fieldContraction_eq_live [Fintype Edge] (b K h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (pin : Fin d → Bool) :
    fieldContraction G F pin = FiniteDiagonal.live (F := F) (n := n) (r := r) (b := b) (K := K) h
      (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  unfold fieldContraction FiniteDiagonal.live
  apply Finset.sum_congr (by ext z; simp)
  intro links _
  rw [Fintype.prod_prod_type]
  simp only [copyPorts_packInputs,FiniteDiagonal.tensorPower]
  exact (e.prod_comp (fun team => ∏ j, FPath.U F (fun i => (G.slot (team,j) i).read pin links))).symm

variable {K Q : Type} [Fintype K] [DecidableEq K] [Fintype Q]

/-- A fixed finite-field validator evaluated on each literal processor word. The
common threshold is independent of the team count, shared wires, and all bit values. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (weight : Q → F) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (FieldStack.clockedMachine input u C weight start) →
      ∀ pin ext int team j, FPath.U F (G.word pin ext int team j) =
        FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [FieldStack.eventually_prefix_value input u hu clock C weight start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have hl : List.ofFn word = raw := G.read_bits pin ext (fun _ => int) team j
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw := hl.trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg,← hraw] at hc
  change FPath.U F word = FieldStack.paths C weight (n^u) start (StackCompiler.labeledInput input raw)
  rw [← hl]
  simpa only [FPath.U_eq_paths,List.ofFn_get,List.length_ofFn,List.get_ofFn,Fin.cast_cast,Fin.cast_eq_self] using hc

variable {w : ℕ} {S : Type*}

/-- The native field sum records a factor for each chronological processor event. -/
noncomputable def nativeValue (M : MachineInput w S) (b : Bounds r M.inputSize) (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (NativePath M b.ticks b.burst b.privateClock)
  ∑ p : NativePath M b.ticks b.burst b.privateClock, (p.val.map weight).prod

/-- Field sum over the independently checked histories, with the actual block boundaries. -/
noncomputable def historyValue (M : MachineInput w S) (b : Bounds r M.inputSize) (place : Placement b w)
    (weight : TeamRAM.Event w → F) : F :=
  letI := Fintype.ofFinite (CheckedHistory M b place)
  ∑ t : CheckedHistory M b place, t.val.weight weight

omit [Fintype F] in
/-- Each path has exactly one checked history and preserves its field product. -/
theorem historyValue_eq_native (M : MachineInput w S) (b : Bounds r M.inputSize)
    (place : Placement b w) (weight : TeamRAM.Event w → F) :
    historyValue M b place weight = nativeValue M b weight := by
  unfold historyValue nativeValue
  apply Finset.sum_equiv (pathEquivHistory M b place).symm (by simp)
  intro t _
  exact t.property.1.weight_eq weight

end FieldTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLayoutFieldContraction
section
/-! # Finite-field evaluation of the full physical layout

A finite field accumulator on a fixed processor table multiplies the actual
local factors of each path. At every sufficiently large processor length the
sum over shared links can therefore be computed from the product-weighted
paths on the complete physical words. Substitution into a packed network uses
those same words at the original batch ports and expands into its actual cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP RAMTape UniversalMachine Filter Crossing Packing TeamContraction FieldTeam
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The one compiled literal realizes the finite-field product-weighted validator on
the complete wiring. Its threshold is independent of the assignments, geometry and
number of teams, and the factors may be arbitrary elements of the finite field. -/
theorem eventually_field_product_contraction {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
    (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (factor terminal : Q → F) (start : Q) :
    let P := FieldStack.clockedMachine input u (FieldStack.productCode C factor)
      (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix P → ∀ pin,
      fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
        ∑ int : Edge → Bool, ∏ j : Fin r,
          FieldStack.productPaths C factor terminal (n^u) start
            (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  intro P
  filter_upwards [FieldTeam.eventually_site_value input u hu clock (FieldStack.productCode C factor)
    (FieldStack.productOutput factor terminal) (start,Fintype.equivFin F 1)] with n atLength
  intro R r t d link inner Edge _ G hG pin
  rw [fieldContraction_eq]
  apply Finset.sum_congr rfl
  intro ext _
  apply Finset.prod_congr rfl
  intro team _
  unfold fieldValue
  apply Finset.sum_congr rfl
  intro int _
  apply Finset.prod_congr rfl
  intro j _
  simpa only [FieldStack.productCode_value,one_mul] using
    atLength _ _ _ _ _ _ _ G hG pin ext int team j

/-- The field value of a real layout, with the original team order, equals the
sum over the independently assigned cell interiors of the adaptively packed network. -/
theorem field_contraction_eq_cells {R r t d link inner n D b K : ℕ}
    {Edge Cell : Type} [Fintype Edge] [Fintype Cell] [DecidableEq Cell]
    (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (B : ValuedPack F D (fun _ : Fin r × Fin n => 1))
    (computes : ∀ x, B.tensor x = FiniteDiagonal.tensorPower F n r x)
    (h : ℕ) (e : PackPorts Unit b K h ≃ Fin (R+1))
    (select : ∀ l (child : Fin K → ValuedPack F D (packWidth (fun _ : Fin r × Fin n => 1) b K l)),
      Shortening.History (parallelPacks child)) :
    let H := packHistory (unshortened B b K 0) (fun l child => replacementProfiles (select l child)) h
    ∀ (cells : (i : H.Index) → (H.term i).1.Site → Cell)
      (pos : Cell → {x : EuclideanSpace ℝ (Fin D) // ‖x‖ ≤ 1}),
      fieldContraction G F pin = ∑ links : Layout.Wire R r link Edge → Bool, ∑ i : H.Index,
        let p := H.term i
        (p.1.cellNetwork (cells i) pos).value (p.1.cellTables (cells i) pos p.2)
          (packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links)) := by
  intro H cells pos
  rw [fieldContraction_eq_live G b K h e pin]
  have expansion := FiniteDiagonal.live_eq_cell_expansion (Wire := Layout.Wire R r link Edge)
    B computes h select
    (fun links => packInputs b K h (fun team proc _ => (G.slot (e team,proc.1) proc.2).read pin links))
    cells pos
  exact expansion.trans (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

/-- Replacing checked histories by actual native RAM traces preserves the full
field-valued contraction, including factors outside the prime subfield. -/
theorem field_contraction_eq_native_values {R r t d link inner n w : ℕ}
    {Edge : Type} [Fintype Edge] {S : Type*} (G : Wiring R r t d link inner n Edge)
    (pin : Fin d → Bool)
    (M : (Exterior R r link → Bool) → Fin (R+1) → MachineInput w S)
    (b : ∀ ext team, Bounds r (M ext team).inputSize)
    (place : ∀ ext team, Placement (b ext team) w)
    (weight : (Exterior R r link → Bool) → Fin (R+1) → TeamRAM.Event w → F)
    (localHistories : ∀ ext team, fieldValue G F pin ext team =
      FieldTeam.historyValue (M ext team) (b ext team) (place ext team) (weight ext team)) :
    fieldContraction G F pin = ∑ ext : Exterior R r link → Bool, ∏ team : Fin (R+1),
      FieldTeam.nativeValue (M ext team) (b ext team) (weight ext team) := by
  rw [fieldContraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ =>
    (localHistories ext team).trans (FieldTeam.historyValue_eq_native ..)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedRead
section
/-! # Exact prior site reads after a public combining step

Every bit of an old incident cable belongs to one ordered band. An unselected
band uses the retained cable. A selected band uses the hook at the old site's
end, with the source chosen at a self-loop as in the cut tensor. The original
external port words are read at their old sites. These reassembled words are
the complete inputs to the inherited field and tagged tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev out := output e p bin perm positive first q
noncomputable abbrev cut := (partition p.layout bin perm m).selected
noncomputable abbrev bands := layout p.layout bin perm m

/-- An incident cable of the old site; loops carry a single local argument. -/
abbrev Incident {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {z : N.Edge // N.src z = v ∨ N.dst z = v}

/-- The live successor cable carrying one band at the old site. On a cut
self-loop the old table selects its source hook. -/
noncomputable def oldBandWire (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    Incident (out e p bin perm positive first q).layout (.inl v) :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if hs : p.layout.src z.val = v then
      ⟨.inl (.inl ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl hs)⟩
    else
      ⟨.inl (.inr ⟨(z.val,b),h⟩),Or.inl (congrArg Sum.inl (z.property.resolve_left hs))⟩
  else ⟨.inr (.inl ⟨(z.val,b),h⟩),z.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩

/-- All three physical cable kinds have exactly the width of the old band. -/
theorem oldBandWire_width (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    (out e p bin perm positive first q).layout.width (oldBandWire e p bin perm positive first q v z b).val =
      (bands (m := m) p bin perm).width (z.val,b) := by
  unfold oldBandWire
  split
  · split <;> rfl
  · rfl

/-- Physical bit word of one band as read by the old site in the true cut table. -/
noncomputable def oldBandWord (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) : Bool :=
  if h : (z.val,b) ∈ cut (m := m) p bin perm then
    if _hs : p.layout.src z.val = v then y (.inl (.inl ⟨(z.val,b),h⟩)) k
    else y (.inl (.inr ⟨(z.val,b),h⟩)) k
  else y (.inr (.inl ⟨(z.val,b),h⟩)) k

set_option backward.isDefEq.respectTransparency false in
/-- A public incident-cable read at the ordered band ordinal gives its correct bit. -/
theorem oldBandWord_read (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldBandWord e p bin perm positive first q y v z b k =
      y (oldBandWire e p bin perm positive first q v z b).val
        (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
  let G := (out e p bin perm positive first q).layout
  let c := oldBandWire e p bin perm positive first q v z b
  have same {edge : G.Edge} (he : c.val = edge) (l : Fin (G.width edge)) (hl : l.val = k.val) :
      y edge l = y c.val (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k) := by
    subst edge
    exact congrArg (y c.val) (Fin.ext hl)
  unfold oldBandWord
  split
  · rename_i h
    split
    · rename_i hs
      exact same (edge := .inl (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_left hs]) k rfl
    · rename_i hs
      exact same (edge := .inl (.inr ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_left h,dite_eq_right hs]) k rfl
  · rename_i h
    exact same (edge := .inr (.inl ⟨(z.val,b),h⟩)) (by simp only [c,oldBandWire,dite_eq_right h]) k rfl

/-- Reassembled word of an old incident cable, at the original local bit indices. -/
noncomputable def oldWireWords (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (k : Fin (p.layout.width z.val)) : Bool :=
  let b := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
  oldBandWord e p bin perm positive first q y v z b.1 b.2

/-- Original local exterior port words, with their unchanged physical lane order. -/
def oldPortWords (x : Ports bits) (v : p.layout.Site) (z : {u : P // p.layout.attach u = v}) :
    Fin (bits z.val) → Bool := x z.val

/-- Staging the band at its old ordinal recovers the whole word expected by the
prior table. This includes all retained pieces, selected hooks and zero-width rows. -/
theorem oldWireWords_at (y : (out e p bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)
    (k : Fin ((bands (m := m) p bin perm).width (z.val,b))) :
    oldWireWords e p bin perm positive first q y v z ((p.layout.bandOrder (label p.layout bin perm m) z.val b) k).val =
      oldBandWord e p bin perm positive first q y v z b k := by
  let g := fun t : Σ i, Fin ((bands (m := m) p bin perm).width (z.val,i)) =>
    oldBandWord e p bin perm positive first q y v z t.1 t.2
  exact congrArg g ((p.layout.bandIndex (label p.layout bin perm m) z.val).symm_apply_apply ⟨b,k⟩)

noncomputable abbrev inserted :=
  (partition p.layout bin perm m).parallel (seedNetwork e (blocks p.layout bin perm m)
    (p := pieces (m := m) p bin perm) (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q)

set_option backward.isDefEq.respectTransparency false in
/-- At an inherited site, the old local row is reconstructed identically for any
type of table entries and any tables installed inside the selected cut. -/
theorem sewn_table_read {R : Type*} (table : p.layout.Tables R)
    (inner : (inserted e p bin perm positive q).Tables R) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let B := bands (m := m) p bin perm
    let S := cut (m := m) p bin perm
    (out e p bin perm positive first q).layout.read ((B.cut S).sewTables (inserted e p bin perm positive q)
      (B.cutTables S (p.layout.bandTables (label p.layout bin perm m) table)) inner) y x (.inl v) =
        table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) := by
  apply congrArg (fun f => table v f (oldPortWords p x v))
  funext z k
  dsimp only [oldWireWords, oldBandWord, Network.bandTables, Network.cutTables, Network.sewTables, Network.read, cut, bands]
  have hsrc (b : Band D) : (layout p.layout bin perm m).src (z.val,b) = p.layout.src z.val := rfl
  simp only [dite_apply,hsrc]
  congr!

/-- Exact factor at any inherited physical site of the field-valued sewn output. -/
theorem old_table_read (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    (out e p bin perm positive first q).layout.read (out e p bin perm positive first q).table y x (.inl v) =
      p.table v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q p.table _ y x v

open Diagonal.CellEntries

/-- The genuine tagged round uses the old table, preserving the complete gadget and
parameter record at each inherited site on every assignment of the successor wires. -/
theorem old_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (out e p bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := ⟨p.layout,tags⟩
    let next := roundTags src bin perm e position positive first q
    next.layout.read next.table y x (.inl v) =
      tags v (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) :=
  sewn_table_read e p bin perm positive first q tags _ y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInheritedWidths
section
/-! # Cable and external port widths at an inherited site

Each band of an incident input cable has its own physical wire in the combining
output. For a selected loop the old table reads the source hook, so the second
hook can increase the total physical width. Every external port keeps its width
and its inherited attachment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width of the distinct cables incident at a site, counting a loop once. -/
noncomputable def incidentWidth (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ c : Incident N v, N.width c.val

/-- Total width of the external ports attached to a site. -/
noncomputable def portWidth [Fintype P] (N : Network D P bits) (v : N.Site) : ℕ :=
  ∑ t : {t : P // N.attach t = v}, bits t.val

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- A retained wire or a chosen hook remembers both the original cable and its band. -/
theorem oldBandWire_injective :
    Function.Injective (fun s : Incident p.layout v × Band D =>
      oldBandWire e p bin perm positive first q v s.1 s.2) := by
  let G := (output e p bin perm positive first q).layout
  let recover : G.Edge → Option (p.layout.Edge × Band D) :=
    Sum.elim (Sum.elim (fun z => some z.val) (fun z => some z.val))
      (Sum.elim (fun z => some z.val) (fun _ => none))
  have decodes (c : Incident p.layout v) (b : Band D) :
      recover (oldBandWire e p bin perm positive first q v c b).val = some (c.val,b) := by
    unfold oldBandWire
    split
    · split <;> rfl
    · rfl
  rintro ⟨c,b⟩ ⟨c',b'⟩ h
  have hpair := Option.some.inj ((decodes c b).symm.trans
    ((congrArg (fun z : Incident G (.inl v) => recover z.val) h).trans (decodes c' b')))
  have hb : b = b' := congrArg Prod.snd hpair
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) hb

/-- The physical cables at the inherited site contain all incident input bits. -/
theorem output_incidentWidth_le : incidentWidth p.layout v ≤
    incidentWidth (output e p bin perm positive first q).layout (.inl v) := by
  let bandWidth (s : Incident p.layout v × Band D) :=
    (layout p.layout bin perm m).width (s.1.val,s.2)
  have sumWidth : (∑ s, bandWidth s) = incidentWidth p.layout v := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => p.layout.sum_bands_width (label p.layout bin perm m) c.val
  rw [← sumWidth]
  exact Finset.sum_le_sum_of_injOn _ (oldBandWire_injective e p bin perm positive first q v).injOn
    (Finset.subset_univ _) (fun s _ => (oldBandWire_width e p bin perm positive first q v s.1 s.2).symm.le)
    (fun _ _ _ => Nat.zero_le _)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedAddresses
section
/-! # Stable order of the incidence words staged at a retained site

Regard each site as a virtual cell with zero staging. Its one shared word
for every loop comes first. All nonloop endpoints and attached ports follow
in the existing public endpoint order. The word starts are therefore
exactly the canonical outputs of the cell address pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The total length of the virtual site's canonical incoming array. -/
noncomputable def incoming := guessedSize N id v + suppliedSize N id v

/-- An exterior port word attached to the specified fine site. -/
abbrev Attached := {u : P // N.attach u = v}

/-- Start of a cable in the virtual site's incoming array, counting each self-loop once. -/
noncomputable def wireStart (z : Incident N v) : ℕ := wireBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ z

/-- Start of an attached exterior port in the same virtual array. -/
noncomputable def portStart (u : Attached N v) : ℕ := portBase N id v edgeID portID (fun _ => 0) ⟨v,rfl⟩ u

/-- Each physical input lane of a fine site's own tensor table. -/
abbrev InputLane := (Σ z : Incident N v, Fin (N.width z.val)) ⊕ (Σ u : Attached N v, Fin (bits u.val))

abbrev GroupLane := (Σ z : N.InsideEdge id v, Fin (N.width z.val)) ⊕
  (Σ u : Supplied N id v, Fin (suppliedWidth N id v u))

noncomputable def group : InputLane N v ≃ GroupLane N v where
  toFun
    | .inr ⟨u,k⟩ => .inr ⟨.inr u,k⟩
    | .inl ⟨z,k⟩ =>
      if h : N.src z.val = N.dst z.val then
        .inl ⟨⟨z.val,by rcases z.property with h'|h' <;> simp_all⟩,k⟩
      else .inr ⟨.inl ⟨⟨z.val,h⟩,z.property⟩,k⟩
  invFun
    | .inl ⟨z,k⟩ => .inl ⟨⟨z.val,.inl z.property.1⟩,k⟩
    | .inr ⟨.inl u,k⟩ => .inl ⟨⟨u.val.val,u.property⟩,k⟩
    | .inr ⟨.inr u,k⟩ => .inr ⟨u,k⟩
  left_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      by_cases h : N.src z.val = N.dst z.val <;> simp only [h,dite_true,dite_false]
    · rfl
  right_inv := by
    rintro (⟨z,k⟩ | ⟨u,k⟩)
    · dsimp only
      have h : N.src z.val = N.dst z.val := z.property.1.trans z.property.2.symm
      simp only [h,dite_true]
    · rcases u with u | u
      · dsimp only
        have h : N.src u.val.val ≠ N.dst u.val.val := u.val.property
        simp only [h,dite_false]
      · rfl

/-- Address bijection in the canonical physical order, including zero-width rows. -/
noncomputable def sourceOrder : InputLane N v ≃ Fin (incoming N v) :=
  (group N v).trans ((Equiv.sumCongr
    (CellSlabs.ordinal (guessedRow N id v edgeID) (fun z => N.width z.val))
    (CellSlabs.ordinal (suppliedRow N id v edgeID portID) (suppliedWidth N id v))).trans finSumFinEquiv)

omit [Fintype P] in
private theorem external_zero : externalBase N id v (fun _ => 0) = guessedSize N id v := by
  simp [externalBase,siteSize]

/-- The cable address computed by the virtual-cell view is the stable ordered lane. -/
theorem wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    (sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val = wireStart N edgeID portID v z+k.val := by
  by_cases h : N.src z.val = N.dst z.val
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply]
    rfl
  · simp [sourceOrder,group,h,wireStart,wireBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
    rfl

/-- An attached port's ordinal follows the same external base used by the public lookup. -/
theorem portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    (sourceOrder N edgeID portID v (.inr ⟨u,k⟩)).val = portStart N edgeID portID v u+k.val := by
  simp [sourceOrder,group,portStart,portBase,Equiv.trans_apply,external_zero,Nat.add_assoc]
  rfl

/-- End of every cable row, also when no lane is present to witness its fit. -/
theorem wireEnd_le (z : Incident N v) : wireStart N edgeID portID v z+N.width z.val ≤ incoming N v := by
  unfold wireStart wireBase
  split
  · exact (CellSlabs.end_le_capacity _ _ _).trans (Nat.le_add_right _ _)
  · rw [external_zero,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- End of every attached port row, including zero-width ports. -/
theorem portEnd_le (u : Attached N v) : portStart N edgeID portID v u+bits u.val ≤ incoming N v := by
  rw [portStart,portBase,external_zero,Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedRelabel
section
/-! # Incidence addresses in an injectively named singleton cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses

open scoped Classical

variable {D s m n : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (v : N.Site)

def loops : N.InsideEdge siteID (siteID v) ≃ N.InsideEdge id v :=
  Equiv.subtypeEquivRight fun e => by simp

private def boundary : Boundary N siteID (siteID v) ≃ Boundary N id v where
  toFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  invFun e := ⟨⟨e.val.val,by simpa using e.val.property⟩,by simpa using e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def supplied : Supplied N siteID (siteID v) ≃ Supplied N id v :=
  Equiv.sumCongr (boundary N siteID v) (Equiv.subtypeEquivRight fun p => by simp)

private theorem supplied_width (u : Supplied N siteID (siteID v)) :
    suppliedWidth N id v (supplied N siteID v u) = suppliedWidth N siteID (siteID v) u := by
  cases u <;> rfl

private theorem supplied_row (u : Supplied N siteID (siteID v)) :
    suppliedRow N id v edgeID portID (supplied N siteID v u) =
    suppliedRow N siteID (siteID v) edgeID portID u := by
  rcases u with e | p
  · by_cases hs : N.src e.val.val = v <;> simp [supplied,suppliedRow,endRow,boundary,hs]
  · rfl

private theorem sum_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (f : A → ℕ) (g : B → ℕ) (h : ∀ x, f x = g (π x)) :
    ∑ x ∈ @Finset.univ A a, f x = ∑ y ∈ @Finset.univ B b, g y :=
  @Fintype.sum_equiv _ _ ℕ a b _ π f g h

/-- Relabeling a singleton cell by its public site slot preserves its total loop width. -/
theorem guessed_relabel : guessedSize N siteID (siteID v) = guessedSize N id v := by
  unfold guessedSize
  exact sum_equiv (loops N siteID v) (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl)

/-- Relabeling the site preserves the total of all nonloop incident and attached words. -/
theorem supplied_relabel [Fintype P] : suppliedSize N siteID (siteID v) = suppliedSize N id v := by
  unfold suppliedSize
  exact sum_equiv (supplied N siteID v) (suppliedWidth N siteID (siteID v)) (suppliedWidth N id v)
    fun u => (supplied_width N siteID v u).symm

private theorem start_equiv {A B : Type*} {a : Fintype A} {b : Fintype B}
    (π : A ≃ B) (r : A ↪ ℕ) (t : B ↪ ℕ) (f : A → ℕ) (g : B → ℕ)
    (hr : ∀ x, t (π x) = r x) (hw : ∀ x, g (π x) = f x) (x : A) :
    @CellSlabs.start _ a r f x = @CellSlabs.start _ b t g (π x) := by
  apply @Fintype.sum_equiv _ _ ℕ a b _ π
  intro y
  simp only [hr,hw]

/-- Cable bases computed with static site-row names agree with the intrinsic site's address. -/
theorem wire_relabel [Fintype P] (z : Incident N v) :
    wireBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ z =
    wireStart N edgeID portID v z := by
  by_cases h : N.src z.val = N.dst z.val
  · simp only [wireBase,wireStart,h,id_eq,dite_true]
    exact start_equiv (loops N siteID v) (guessedRow N siteID (siteID v) edgeID) (guessedRow N id v edgeID)
      (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) (fun _ => rfl) _
  · simp only [wireBase,wireStart,Function.Embedding.apply_eq_iff_eq,h,id_eq,dite_false,externalBase,
      siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
    congr 1
    apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

/-- Exterior port bases computed using static site rows agree with the intrinsic addresses. -/
theorem port_relabel [Fintype P] (p : Attached N v) :
    portBase N siteID (siteID v) edgeID portID (fun _ => 0) ⟨v,rfl⟩ p =
    portStart N edgeID portID v p := by
  simp only [portStart,portBase,externalBase,siteSize,Finset.sum_const_zero,Nat.add_zero,guessed_relabel]
  congr 1
  apply start_equiv (supplied N siteID v) _ _ _ _ (supplied_row N siteID edgeID portID v) (supplied_width N siteID v)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedSingletons
section
/-! # Enumerating the singleton slots in a declaration row

At a fixed grouping coordinate and a fixed orientation of the row, a
candidate supplies independent source and destination labels on the other
coordinates. It is a singleton exactly when the reconstructed labels share
a coordinate. Every accepted pair has a consecutive interval of bit offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks width : ℕ}

/-- Number of source and destination candidates for one orientation of a row. -/
def singlePairTrials (n d : ℕ) : ℕ := d^n * d^n

/-- The counter first splits into independent numeric labels, each then read
in little-endian base `d`. -/
def singleOtherLabels (n d : ℕ) : Fin (singlePairTrials n d) ≃ Label n d × Label n d :=
  finProdFinEquiv.symm.trans (finFunctionFinEquiv.symm.prodCongr finFunctionFinEquiv.symm)

/-- Source is the quotient by the label count and destination is its remainder. -/
theorem singleOtherLabels_values (t : Fin (singlePairTrials n d)) (j : Fin n) :
    ((singleOtherLabels n d t).1 j).val = t.val / d^n / d^j.val % d ∧
    ((singleOtherLabels n d t).2 j).val = t.val % d^n / d^j.val % d :=
  ⟨rfl, rfl⟩

def fixedLabel (i : Fin (n+1)) (a : Fin d) :
    Label n d ≃ {x : Label (n+1) d // x i = a} where
  toFun u := ⟨i.insertNth (α := fun _ => Fin d) a u, Fin.insertNth_apply_same (α := fun _ => Fin d) i a u⟩
  invFun x := i.removeNth x.val
  left_inv u := Fin.removeNth_insertNth (α := fun _ => Fin d) i a u
  right_inv x := Subtype.ext ((Fin.insertNth_eq_iff (α := fun _ => Fin d)).mpr ⟨x.property.symm,rfl⟩)

/-- Reconstruct the two whole labels by inserting the specified source and
destination symbols at the grouping coordinate. -/
def singleOrderedPairs (i : Fin (n+1)) (a b : Fin d) : Fin (singlePairTrials n d) ≃
    {x : Label (n+1) d × Label (n+1) d // x.1 i = a ∧ x.2 i = b} :=
  (singleOtherLabels n d).trans (((fixedLabel i a).prodCongr (fixedLabel i b)).trans
    Equiv.subtypeProdEquivProd.symm)

/-- Keep the reconstructed labels if they agree in some coordinate. -/
def singleTrialValid (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) : Prop :=
  ¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠ (singleOrderedPairs i a b t).val.2 j

instance (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    Decidable (singleTrialValid i a b t) :=
  inferInstanceAs (Decidable (¬∀ j, (singleOrderedPairs i a b t).val.1 j ≠
    (singleOrderedPairs i a b t).val.2 j))

/-- At distinct grouping symbols the shared symbol must be found among the
other coordinates. On a diagonal row every candidate passes this test. -/
theorem singleTrialValid_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    singleTrialValid i a b t ↔ a = b ∨
      ∃ j, (singleOtherLabels n d t).1 j = (singleOtherLabels n d t).2 j := by
  change (¬∀ j, i.insertNth (α := fun _ => Fin d) a (singleOtherLabels n d t).1 j ≠
    i.insertNth (α := fun _ => Fin d) b (singleOtherLabels n d t).2 j) ↔ _
  rw [Fin.forall_iff_succAbove i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, not_and_or, not_not,
    not_forall]

/-- The candidates that pass the pair test, each repeated over the available
physical bit offsets in that pair. -/
abbrev SingleScan (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :=
  {t : Fin (singlePairTrials n d) // singleTrialValid i a b t} × Fin (blocks*width)

/-- Exact enumeration of the singleton slots belonging to one orientation
of the row. The bit index is carried unchanged. -/
def singleOrderedEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    SingleScan blocks width i a b ≃
      {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} where
  toFun u :=
    let p := singleOrderedPairs i a b u.1.val
    ⟨(⟨p.val,u.1.property⟩,u.2),p.property⟩
  invFun z :=
    let p := (⟨z.val.1.val,z.property⟩ : {x : Label (n+1) d × Label (n+1) d //
      x.1 i = a ∧ x.2 i = b})
    (⟨(singleOrderedPairs i a b).symm p, by
      unfold singleTrialValid
      rw [Equiv.apply_symm_apply]
      exact z.val.1.property⟩, z.val.2)
  left_inv u := Prod.ext (Subtype.ext ((singleOrderedPairs i a b).symm_apply_apply u.1.val)) rfl
  right_inv z := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- The executable ordered scan emits the accepted singleton at its given offset. -/
def singleTrial (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) : Option (SingleSlot n d blocks width) :=
  if h : singleTrialValid i a b t then some (singleOrderedEquiv blocks width i a b (⟨t,h⟩,bit)).val
  else none

/-- Reading a candidate yields the specified physical bit exactly when both
whole labels and the unchanged bit offset match. -/
theorem singleTrial_some_iff (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d))
    (bit : Fin (blocks*width)) (z : SingleSlot n d blocks width) :
    singleTrial i a b t bit = some z ↔ (singleOrderedPairs i a b t).val = z.1.val ∧ bit = z.2 := by
  unfold singleTrial
  split
  · rw [Option.some.injEq]
    change (⟨_,_⟩,bit) = z ↔ _
    rw [Prod.ext_iff, Subtype.ext_iff]
  · rename_i h
    constructor
    · intro he
      contradiction
    · rintro ⟨he,_⟩
      exact (h (by unfold singleTrialValid; rw [he]; exact z.1.property)).elim

theorem singleRow_iff (i : Fin (n+1)) (a b : Fin d) (z : SingleSlot n d blocks width) :
    itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b ↔
    (z.1.val.1 i = a ∧ z.1.val.2 i = b) ∨ (z.1.val.1 i = b ∧ z.1.val.2 i = a) :=
  Sym2.eq_iff

/-- An off-diagonal unordered row receives exactly two disjoint ordered
enumerations. The inverse selects the orientation from the source symbol. -/
def singleStrictRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    SingleScan blocks width i a b ⊕ SingleScan blocks width i b a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} :=
  (Equiv.sumCongr (singleOrderedEquiv blocks width i a b) (singleOrderedEquiv blocks width i b a)).trans
    { toFun := fun
        | .inl z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inl z.property)⟩
        | .inr z => ⟨z.val,(singleRow_iff i a b z.val).mpr (.inr z.property)⟩
      invFun := fun z => if h : z.val.1.val.1 i = a then
        .inl ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_right
          (fun h' => hab (h.symm.trans h'.1))⟩
        else .inr ⟨z.val, ((singleRow_iff i a b z.val).mp z.property).resolve_left
          (fun h' => h h'.1)⟩
      left_inv := by
        rintro (z | z)
        · simp only [dite_eq_left z.property.1]
        · have h : z.val.1.val.1 i ≠ a := fun h => hab (h.symm.trans z.property.1)
          simp only [dite_eq_right h]
      right_inv := by
        intro z
        by_cases h : z.val.1.val.1 i = a
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h] }

/-- On a diagonal row a single ordered scan enumerates each physical singleton
exactly once, with no duplication from swapping two identical symbols. -/
def singleDiagRowEquiv (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    SingleScan blocks width i a a ≃
      {z : SingleSlot n d blocks width // itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} :=
  (singleOrderedEquiv blocks width i a a).trans (Equiv.subtypeEquivRight fun z => by
    rw [singleRow_iff, or_self])

private theorem singleScan_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    Fintype.card (SingleScan blocks width i a b) ≤ singlePairTrials n d * (blocks*width) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_right
  simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)

/-- For a strict unordered row, two ordered scans suffice, even if every
candidate pair passes. -/
theorem singleStrictRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a b : Fin d) (hab : a ≠ b) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a b} ≤
        2 * (singlePairTrials n d * (blocks*width)) := by
  rw [← Fintype.card_congr (singleStrictRowEquiv blocks width i a b hab), Fintype.card_sum, two_mul]
  exact Nat.add_le_add (singleScan_card_le blocks width i a b) (singleScan_card_le blocks width i b a)

/-- The diagonal row requires only one ordered scan. -/
theorem singleDiagRow_card_le (blocks width : ℕ) (i : Fin (n+1)) (a : Fin d) :
    Fintype.card {z : SingleSlot n d blocks width //
      itemRow i (.inr z : Item n d blocks width) = Sym2.mk a a} ≤ singlePairTrials n d * (blocks*width) := by
  rw [← Fintype.card_congr (singleDiagRowEquiv blocks width i a)]
  exact singleScan_card_le blocks width i a a

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPackets
section
/-! # Enumerating the packets assigned to a single unordered row

Fixing the two symbols at the grouping coordinate leaves one pair of symbols
at each other coordinate, an orientation, and a block. A numeric counter scans
those fields in mixed radix. Its only rejected counters have an equal or
decreasing symbol pair. Thus the scan cost uses just the remaining coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Number of counter positions scanned for one strict symbol row. -/
def packetTrials (n d blocks : ℕ) : ℕ := (d*d)^n * 2 * blocks

variable {n d blocks : ℕ}

/-- The explicit mixed-radix fields. The block is least significant, followed
by the orientation bit and the pairs at the other coordinates in order. -/
def packetDigits (n d blocks : ℕ) : Fin (packetTrials n d blocks) ≃
    ((Fin n → Fin d × Fin d) × Bool) × Fin blocks :=
  let pairs : Fin ((d*d)^n) ≃ (Fin n → Fin d × Fin d) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv.symm)
  finProdFinEquiv.symm.trans
    ((finProdFinEquiv.symm.trans (pairs.prodCongr finTwoEquiv)).prodCongr (Equiv.refl _))

/-- Validity is checked on just the remaining coordinates. -/
def packetTrialValid (t : Fin (packetTrials n d blocks)) : Prop :=
  ∀ j, ((packetDigits n d blocks t).1.1 j).1 < ((packetDigits n d blocks t).1.1 j).2

instance (t : Fin (packetTrials n d blocks)) : Decidable (packetTrialValid t) :=
  inferInstanceAs (Decidable (∀ j, ((packetDigits n d blocks t).1.1 j).1 <
    ((packetDigits n d blocks t).1.1 j).2))

/-- The arithmetic readout for every field of the counter. -/
theorem packetDigits_values (t : Fin (packetTrials n d blocks)) :
    let x := packetDigits n d blocks t
    x.2.val = t.val % blocks ∧
    x.1.2 = decide (t.val / blocks % 2 = 1) ∧
    ∀ j : Fin n, let v := t.val / blocks / 2 / (d*d)^j.val % (d*d)
                 (x.1.1 j).1.val = v / d ∧ (x.1.1 j).2.val = v % d := by
  refine ⟨rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
  change ((_ : Fin 2) == 1) = _
  rw [Bool.eq_iff_iff]
  simp [Fin.ext_iff, Fin.modNat, Fin.divNat]

/-- Valid counter positions correspond bijectively to packets whose grouping
coordinate is the designated strict pair. The inverse removes that coordinate
and encodes the remaining digits. -/
def packetRowEquiv (i : Fin (n+1)) (s : Symbols d) :
    {t : Fin (packetTrials n d blocks) // packetTrialValid t} ≃
      {p : Packet n d blocks // p.1.1 i = s} where
  toFun t :=
    let x := packetDigits n d blocks t.val
    ⟨((i.insertNth (α := fun _ => Symbols d) s (fun j => ⟨x.1.1 j, t.property j⟩), x.1.2), x.2),
      by simp only [Fin.insertNth_apply_same]⟩
  invFun p :=
    let x := (((fun j => (p.val.1.1 (i.succAbove j)).val), p.val.1.2), p.val.2)
    ⟨(packetDigits n d blocks).symm x, by
      intro j
      simp only [Equiv.apply_symm_apply]
      exact (p.val.1.1 (i.succAbove j)).property⟩
  left_inv t := by
    apply Subtype.ext
    apply (packetDigits n d blocks).injective
    simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_succAbove]
  right_inv p := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    change i.insertNth (α := fun _ => Symbols d) s (i.removeNth p.val.1.1) = p.val.1.1
    exact (Fin.insertNth_eq_iff (α := fun _ => Symbols d)).mpr ⟨p.property.symm, rfl⟩

/-- The executable owned-row scan skips precisely the invalid digits. -/
def packetTrial (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    Option (Packet n d blocks) :=
  if h : packetTrialValid t then some (packetRowEquiv i s ⟨t,h⟩).val else none

/-- An unordered row test on a packet is the same as comparing its increasing
coordinate pair with the row's increasing representative. -/
theorem packet_itemRow_eq_iff {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 ↔ p.1.1 i = s := by
  change Sym2.mk _ _ = Sym2.mk _ _ ↔ _
  rw [Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h₁,h₂⟩)
    · exact Subtype.ext (Prod.ext h.1 h.2)
    · have h := (p.1.1 i).property
      rw [h₁, h₂] at h
      exact (s.property.not_gt h).elim
  · intro h
    exact Or.inl ⟨congrArg (fun v : Symbols d => v.val.1) h,
      congrArg (fun v : Symbols d => v.val.2) h⟩

/-- The scan returns each physical packet assigned to this row exactly once
and emits no packet from a different row. -/
theorem packetTrial_exactly_once {width : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (p : Packet n d blocks) :
    (∃! t, packetTrial i s t = some p) ↔
      itemRow i (.inl p : Item n d blocks width) = Sym2.mk s.val.1 s.val.2 := by
  rw [packet_itemRow_eq_iff]
  constructor
  · rintro ⟨t,ht,_⟩
    unfold packetTrial at ht
    split at ht
    · exact (Option.some.inj ht) ▸ (packetRowEquiv i s ⟨t,‹_›⟩).property
    · contradiction
  · intro hp
    let u := (packetRowEquiv (blocks := blocks) i s).symm ⟨p,hp⟩
    have hu : packetRowEquiv i s u = ⟨p,hp⟩ := Equiv.apply_symm_apply ..
    refine ⟨u.val, ?_, ?_⟩
    · simp only [packetTrial, dite_eq_left u.property, hu]
    · intro t ht
      unfold packetTrial at ht
      split at ht
      · rename_i hv
        have he : packetRowEquiv i s ⟨t,hv⟩ = packetRowEquiv i s u :=
          hu ▸ Subtype.ext (Option.some.inj ht)
        exact congrArg Subtype.val ((packetRowEquiv i s).injective he)
      · contradiction

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketRank
section
/-! # Stable packet ordinals in the global bank

The address is independent of which symbol row or team discovers a packet.
Each coordinate contributes its increasing pair in base `d²`; orientation
and block number are the two final fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Global packet index in the row-major cube, orientation and block bank. -/
def packetIndex (p : Packet n d blocks) : ℕ :=
  ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    p.1.2.toNat) * blocks + p.2.val

private theorem rank_tail (t : Fin (packetTrials n d blocks)) :
    (finFunctionFinEquiv (fun j => finProdFinEquiv ((packetDigits n d blocks t).1.1 j))).val =
      t.val / blocks / 2 := by
  let code := (finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1
  have he (j : Fin n) : finProdFinEquiv ((packetDigits n d blocks t).1.1 j) =
      finFunctionFinEquiv.symm code j := Equiv.apply_symm_apply ..
  rw [funext he, Equiv.apply_symm_apply]
  rfl

/-- Arithmetic address computed on a packet trial. -/
def trialPacketIndex (d place blocks lo hi trial : ℕ) : ℕ :=
  (insertDigit (d*d) place (lo*d+hi) (trial / blocks / 2) * 2 +
    trial / blocks % 2) * blocks + trial % blocks

/-- Reading the index on a valid local trial produces the same global index
as directly reading the resulting physical packet. -/
theorem trialPacketIndex_eq (i : Fin (n+1)) (s : Symbols d)
    (t : {t : Fin (packetTrials n d blocks) // packetTrialValid t}) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val.val =
      packetIndex (packetRowEquiv i s t).val := by
  let x := packetDigits n d blocks t.val
  let p := (packetRowEquiv i s t).val
  have codes : (fun j => finProdFinEquiv (p.1.1 j).val) =
      i.insertNth (α := fun _ => Fin (d*d)) (finProdFinEquiv s.val)
        (fun j => finProdFinEquiv (x.1.1 j)) := by
    apply Fin.eq_insertNth_iff.mpr
    exact ⟨by simp [p, packetRowEquiv], by ext j; simp [p, packetRowEquiv, Fin.removeNth, x]⟩
  have orientation : x.1.2.toNat = t.val.val / blocks % 2 := by
    rw [(packetDigits_values t.val).2.1]
    have hr := Nat.mod_lt (t.val.val / blocks) (by decide : 0 < 2)
    by_cases h : t.val.val / blocks % 2 = 1
    · simp [h]
    · simp [h]; omega
  change _ = ((finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)).val * 2 +
    x.1.2.toNat) * blocks + x.2.val
  rw [codes, rank_insertNth, rank_tail, orientation, (packetDigits_values t.val).1]
  simp [trialPacketIndex, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Different packets always have distinct canonical indices, including when
the traversals see the same packet from two incident symbols. -/
theorem packetIndex_injective : Function.Injective (@packetIndex n d blocks) := by
  let encode (p : Packet n d blocks) : Fin ((d*d)^(n+1)*2*blocks) :=
    finProdFinEquiv (finProdFinEquiv (finFunctionFinEquiv
      (fun j => finProdFinEquiv (p.1.1 j).val), finTwoEquiv.symm p.1.2), p.2)
  have val (p : Packet n d blocks) : (encode p).val = packetIndex p := by
    have h (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
    simp only [encode, finProdFinEquiv, Equiv.coe_fn_mk, h, packetIndex]
    ring
  intro p q eqn
  have he : encode p = encode q := Fin.ext ((val p).trans (eqn.trans (val q).symm))
  have parts := finProdFinEquiv.injective he
  have fields := finProdFinEquiv.injective (congrArg Prod.fst parts)
  have hblock : p.2 = q.2 := congrArg (fun x : Fin ((d*d)^(n+1)*2) × Fin blocks => x.2) parts
  have horient : p.1.2 = q.1.2 := finTwoEquiv.symm.injective (congrArg (fun x : Fin ((d*d)^(n+1)) × Fin 2 => x.2) fields)
  refine Prod.ext (Prod.ext (funext fun j => Subtype.ext ?_) horient) hblock
  exact finProdFinEquiv.injective (congrFun (finFunctionFinEquiv.injective (congrArg Prod.fst fields)) j)

/-- Every candidate address, including a rejected one, fits in the padded
global packet bank. Thus a single interval allocation covers the entire scan. -/
theorem trialPacketIndex_lt (i : Fin (n+1)) (s : Symbols d) (t : Fin (packetTrials n d blocks)) :
    trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val <
      (d*d)^(n+1)*2*blocks := by
  let low := finProdFinEquiv.symm t
  let upper := finProdFinEquiv.symm low.1
  let full : Fin ((d*d)^(n+1)) := finFunctionFinEquiv (i.insertNth (α := fun _ => Fin (d*d))
    (finProdFinEquiv s.val) (finFunctionFinEquiv.symm upper.1))
  let addr := finProdFinEquiv (finProdFinEquiv (full, upper.2), low.2)
  have hf : full.val = insertDigit (d*d) ((d*d)^i.val) (s.val.1.val*d+s.val.2.val)
      (t.val/blocks/2) := by
    dsimp only [full]
    rw [rank_insertNth, Equiv.apply_symm_apply]
    change insertDigit _ _ (s.val.2.val + d*s.val.1.val) _ = _
    rw [show s.val.2.val + d*s.val.1.val = s.val.1.val*d+s.val.2.val by ring]
    rfl
  have eqn : addr.val = trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val := by
    change t.val%blocks + blocks*(t.val/blocks%2 + 2*full.val) = _
    rw [hf]
    unfold trialPacketIndex
    ring
  exact eqn ▸ addr.isLt

/-- A bounded packet-bank interval supplies the word bound for address
preparation on every local counter, independently of the grouping row. -/
theorem trialPacketBase_lt {w stride base : ℕ} (i : Fin (n+1)) (s : Symbols d)
    (t : Fin (packetTrials n d blocks)) (hs : 0 < stride)
    (allocation : base + (d*d)^(n+1)*2*blocks*stride ≤ 2^w) :
    base + trialPacketIndex d ((d*d)^i.val) blocks s.val.1.val s.val.2.val t.val * stride < 2^w :=
  (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (trialPacketIndex_lt i s t) hs) _).trans_le allocation

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedPacketCount
section
/-! # The closed selector length of a symbol row

Fixing the increasing symbol pair removes precisely one cube coordinate.
Every remaining coordinate contributes one of the two-element symbol sets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

variable {n d blocks : ℕ}

/-- Number of increasing coordinate pairs of alphabet symbols. -/
theorem card_symbols (d : ℕ) : Fintype.card (Symbols d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin]
    using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin d)))

private def fixedPackets (i : Fin (n+1)) (s : Symbols d) :
    (((Fin n → Symbols d) × Bool) × Fin blocks) ≃ {p : Packet n d blocks // p.1.1 i = s} where
  toFun x := ⟨((i.insertNth (α := fun _ => Symbols d) s x.1.1, x.1.2),x.2), by simp⟩
  invFun p := ((i.removeNth p.val.1.1,p.val.1.2),p.val.2)
  left_inv x := by simp only [Fin.removeNth_insertNth]
  right_inv p := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact Fin.insertNth_eq_iff.mpr ⟨p.property.symm,rfl⟩

/-- The strict row contains exactly one packet for each combination of other
coordinate pairs, orientation and block. -/
theorem card_packets_row (i : Fin (n+1)) (s : Symbols d) :
    Fintype.card {p : Packet n d blocks // p.1.1 i = s} = 2*blocks*(d.choose 2)^n := by
  rw [← Fintype.card_congr (fixedPackets i s)]
  simp [card_symbols, Nat.mul_comm, Nat.mul_assoc]

/-- The exact selector prefix in each off-diagonal row; its length is independent
of the selected packet summands and the grouping coordinate. -/
theorem strict_rowSelectorBits (K h : ℕ) (i : Fin (n+1)) (s : Symbols d) :
    rowSelectorBits n d blocks K h i (Sym2.mk s.val.1 s.val.2) =
      2*blocks*(d.choose 2)^n * VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  unfold rowSelectorBits
  simp_rw [packet_itemRow_eq_iff i s]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_packets_row]
  rfl

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedScanBudget
section
/-! # Charging the owned-row scanner to its physical packets and singleton bits

Every counter position costs its address preparation and branch overhead. The
callback is charged only at accepted positions. For packets the padded scan is
within a dimension-dependent factor of the physical row. For singletons the
outer scan has at most the squared label count of candidates and the inner bit
loop costs a constant per actual bit in the oriented row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

open Finset

variable {n d blocks : ℕ}

private theorem pairSquare (k : ℕ) : (k+2)*(k+2) ≤ 4*((k+2).choose 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (k+2+1)*(k+2+1) ≤ 4*((k+2+1).choose 2)
    rw [Nat.choose_succ_succ' (k+2) 1, Nat.choose_one_right]
    nlinarith

/-- At most four padded trials per strict symbol choice are needed in each
free coordinate. The orientation and block fields are already exact. -/
theorem packetTrials_le_four_pow_card (i : Fin (n+1)) (pair : Symbols d) :
    packetTrials n d blocks ≤ 4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} := by
  have hd : 2 ≤ d := by
    have h := pair.property
    have hb := pair.val.2.isLt
    change pair.val.1.val < pair.val.2.val at h
    omega
  have hpair := pairSquare (d-2)
  rw [Nat.sub_add_cancel hd] at hpair
  rw [packetTrials, card_packets_row]
  calc
    _ ≤ (4*d.choose 2)^n * 2 * blocks :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpair _))
    _ = _ := by rw [mul_pow]; ring

/-- Two independent tail labels range over at most the square of the full
product-label count. -/
theorem singlePairTrials_le_labels_sq (n d : ℕ) (hd : 0 < d) :
    singlePairTrials n d ≤ (d^(n+1))^2 := by
  have h : d^n ≤ d^(n+1) := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right _ hd
  simpa only [singlePairTrials, pow_two] using Nat.mul_le_mul h h

/-- Split the variable-cost sum in the native `rowLoop_run` allowance into
one charge per counter and the callback sum over exactly the emitted counters. -/
theorem rowLoop_sum_le (N prep : ℕ) (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (valid : Fin N → Prop) [DecidablePred valid] (he : ∀ t : Fin N, emit t.val = true ↔ valid t) :
    (∑ t ∈ range N, (prep+3 + if emit t then cost t else 1)) ≤
      N*(prep+4) + ∑ t : {t : Fin N // valid t}, cost t.val.val := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ t : Fin N, (prep+4 + if valid t then cost t.val else 0) := by
      apply sum_le_sum
      intro t _
      by_cases h : valid t
      · simp only [(he t).mpr h, ite_true, h]
        omega
      · have hf : emit t.val = false := Bool.eq_false_iff.mpr ((he t).not.mpr h)
        simp [h,hf]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_subtype_eq_sum_filter]
      simp

/-- The complete packet row loop, including its final guard, pays for the
actual callback at each uniquely represented packet. -/
theorem packet_rowLoop_budget (i : Fin (n+1)) (pair : Symbols d) (prep : ℕ)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (packetTrials n d blocks), emit t.val = true ↔ packetTrialValid t) :
    (∑ t ∈ range (packetTrials n d blocks), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      4^n * Fintype.card {p : Packet n d blocks // p.1.1 i = pair} * (prep+4) +
        (∑ p : {p : Packet n d blocks // p.1.1 i = pair}, cost ((packetRowEquiv i pair).symm p).val.val) + 1 := by
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost packetTrialValid he).trans ?_
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (packetTrials_le_four_pow_card i pair)
  · exact ((packetRowEquiv i pair).symm.sum_comp (fun t => cost t.val.val)).symm.le

/-- The inner bit loops at accepted pairs contribute exactly one copy of the
per-bit allowance for each singleton slot in the oriented physical row. -/
theorem singleScan_bit_sum (blocks width perBit : ℕ) (i : Fin (n+1)) (a b : Fin d) :
    (∑ _t : {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}, blocks*width*perBit) =
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * perBit := by
  rw [← Fintype.card_congr (singleOrderedEquiv blocks width i a b), Fintype.card_prod, Fintype.card_fin]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc]

/-- For a singleton pair the bit loop uses two initial/final ticks and at
most `callback+2` per bit. Failed pairs incur only the outer scan overhead.
The last tick is the final row guard. -/
theorem single_rowLoop_budget (blocks width prep callback : ℕ) (i : Fin (n+1)) (a b : Fin d)
    (emit : ℕ → Bool) (cost : ℕ → ℕ)
    (he : ∀ t : Fin (singlePairTrials n d), emit t.val = true ↔ singleTrialValid i a b t)
    (hc : ∀ t : Fin (singlePairTrials n d), singleTrialValid i a b t →
      cost t.val ≤ 2 + blocks*width*(callback+2)) :
    (∑ t ∈ range (singlePairTrials n d), (prep+3 + if emit t then cost t else 1)) + 1 ≤
      (d^(n+1))^2 * (prep+6) +
        Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} *
          (callback+2) + 1 := by
  let T := {t : Fin (singlePairTrials n d) // singleTrialValid i a b t}
  have hT : Fintype.card T ≤ singlePairTrials n d := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (singleTrialValid i a b)
  have charge : (∑ t : T, cost t.val.val) ≤
      singlePairTrials n d * 2 +
      Fintype.card {z : SingleSlot n d blocks width // z.1.val.1 i = a ∧ z.1.val.2 i = b} * (callback+2) := by
    calc
      _ ≤ ∑ _t : T, (2 + blocks*width*(callback+2)) := sum_le_sum fun t _ => hc _ t.property
      _ = _ + _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add (by simpa using Nat.mul_le_mul_right 2 hT)
        (singleScan_bit_sum blocks width (callback+2) i a b).le
  apply Nat.add_le_add_right
  refine (rowLoop_sum_le _ prep emit cost (singleTrialValid i a b) he).trans ?_
  calc
    _ ≤ singlePairTrials n d * (prep+4) + _ := Nat.add_le_add_left charge _
    _ = singlePairTrials n d * (prep+6) + _ := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _
      (singlePairTrials_le_labels_sq n d (Nat.zero_lt_of_lt a.isLt))) _

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalDeclarationBudget
section
/-! # The physical communication budget for the declared cut

The singleton bits are enumerated once for each ordered label pair and each
padded offset. Packet contributions come from the widths of the edges of the
selected ordinary summand. Identifying the two finite sums with the loads of
Section 8.2 applies (8.1) to the concrete least minimizing coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical BigOperators

/-- Counting the individual retained bit slots that change the coordinate
is exactly the singleton load defined by counting destinations per source. -/
theorem singleSlot_cross_sum (n d blocks width : ℕ) (j : Fin (n+1)) :
    (∑ z : SingleSlot n d blocks width, (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) =
      singletonLoad n d blocks width j := by
  let single (p : Label (n+1) d × Label (n+1) d) := ¬∀ i, p.1 i ≠ p.2 i
  let cost (p : Label (n+1) d × Label (n+1) d) := (blocks*width) * (decide (p.1 j ≠ p.2 j)).toNat
  change (∑ z : {p // single p} × Fin (blocks*width), (decide (z.1.val.1 j ≠ z.1.val.2 j)).toNat) = _
  rw [Fintype.sum_prod_type]
  change (∑ p : {p // single p}, ∑ _ : Fin (blocks*width), (decide (p.val.1 j ≠ p.val.2 j)).toNat) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ z : {p // single p}, cost z.val) = _
  rw [← Finset.sum_subtype (p := single) (Finset.univ.filter single) (fun _ => by simp) cost,
    Finset.sum_filter, Fintype.sum_prod_type]
  unfold singletonLoad
  apply Finset.sum_congr rfl
  intro u _
  have hc : ((singletons u).filter fun v => u j ≠ v j).card =
      ∑ v ∈ singletons u, if u j ≠ v j then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun v : Label (n+1) d => u j ≠ v j) (singletons u)).symm
  rw [hc, Finset.mul_sum, singletons, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  change (if single (u,v) then cost (u,v) else 0) =
    (if ∃ i, v i = u i then blocks*width*(if u j ≠ v j then 1 else 0) else 0)
  have hs : single (u,v) ↔ ∃ i, v i = u i := by simp [single, eq_comm]
  by_cases ha : single (u,v)
  · rw [ite_eq_left ha, ite_eq_left (hs.mp ha)]
    by_cases he : u j = v j <;> simp [cost, he]
  · rw [ite_eq_right ha, ite_eq_right (mt hs.mpr ha)]

variable {n d blocks K h : ℕ}

/-- The width computed by the physical declaration is the sum of the actual
selected edge load and the retained singleton load. -/
theorem cutWidth_eq_load (b s : ℕ) (select : Packet n d blocks → Selector n K h) (j : Fin (n+1)) :
    (cutWidth b s select j : ℝ) =
      edgeLoad (fun p e => (payload (onEdge s) (select p).2 e : ℝ)) j + singletonLoad n d blocks (h*b) j := by
  unfold cutWidth
  rw [Fintype.sum_sum_type]
  simp only [crossCount, singleSlot_cross_sum, edgeLoad, Nat.cast_add, Nat.cast_sum]

/-- Equation (8.1) for the grouping coordinate in the unique passing physical
declaration, including one fixed selector encoding per packet. -/
theorem chosen_coordinate_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ)) :
    (cutWidth b s select (chosen b s select) : ℝ) +
        ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
      padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := coordinate_budget n d blocks (h*b) hd hη
    (fun p e => (payload (onEdge s) (select p).2 e : ℝ))
    (fun _ => (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ))
    (fun p => hwidth (select p).2) (fun _ => hsel)
  rw [← cutWidth_eq_load b s select i] at hi
  have hm : cutWidth b s select (chosen b s select) ≤ cutWidth b s select i := firstMinimum_le _ i
  exact (add_le_add_left (Nat.cast_le.mpr hm) _).trans hi

/-- Every field admits arbitrarily large block widths and ordinary antipodal
packet identities whose true selectors satisfy the physical declaration budget
for every positive alphabet size and every block count. -/
theorem exists_identity_with_chosen_budget (F : Type*) [Field F] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h ∧
      ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
        (cutWidth b s select (chosen b s select) : ℝ) +
          ∑ _p : Packet n d blocks, (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
        padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hident, hsel, hw⟩ := antipodal_wire_identity F n B η hη
  exact ⟨b, h, K, s, hB, hb, hK, hident,
    fun _ _ hd select => chosen_coordinate_budget b s select hd hη.le hw hsel⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalScheduleBudget
section
/-! # Bound on the lengths actually read from the broadcast

Each pair reserves its selector prefix followed by its crossing words.
For a passing raw broadcast their sum is bounded by equation (8.1).
The bound concerns the decoded fields used for the physical schedule.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP VPVNP.MotifBase
open scoped Classical

variable {n d blocks K h : ℕ}

/-- The sum of reserved row lengths agrees exactly with the selected cut
and the single selector word used by each packet. -/
theorem reserved_sum (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (hp : passesLengths b s select D) :
    (∑ r, (D.2 r D.1 + rowSelectorBits n d blocks K h D.1 r)) =
      cutWidth b s select (chosen b s select) +
        Fintype.card (Packet n d blocks)*MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h := by
  obtain rfl := (passesLengths_iff _ _ _ _).mp hp
  simp only [Finset.sum_add_distrib, sum_pair_lengths, sum_rowSelectorBits]

/-- At the advertised grouping coordinate, the total number of bits reserved
by the passing broadcast obeys the paper's communication bound. -/
theorem broadcast_schedule_budget (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (hwidth : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
      2*2^n*Real.sqrt (n+1)*(h*b : ℕ))
    (hsel : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ))
    (raw : Broadcast n d (declarationCap n d blocks b h s)) (hp : passesBroadcast b s select raw) :
    ∃ i : Fin (n+1), readCode _ raw.1 = i.val ∧
      ((∑ r, (readCode _ (raw.2 r i) + rowSelectorBits n d blocks K h i r) : ℕ) : ℝ) ≤
        padded n d blocks (h*b)*(2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i,hi,hD⟩ := hp
  refine ⟨i,hi,?_⟩
  rw [reserved_sum _ _ _ (i,fun r j => readCode _ (raw.2 r j)) hD]
  simpa only [Nat.cast_add,Nat.cast_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    chosen_coordinate_budget b s select hd hη hwidth hsel

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeGroupRawExact
section
/-! # Exact raw-wire charge of a symbol group

Every ordered label pair has the same padded width. A wire with both ends in a
group contributes once. This gives the inclusion-exclusion count used by the
public group-weight program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Count the padded ordered wires with at least one endpoint in the group. -/
theorem groupRaw_eq {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s = S * d^n * (2*d^(n+1) - d^n) := by
  let inside := fun u : Label (n+1) d => u i = s
  let A := univ.filter inside
  let B := univ.filter fun u => ¬inside u
  have ha : A.card = d^n := card_fixed_symbol i s
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have hab : d^n + B.card = d^(n+1) := by
    simpa only [← ha, A, B, card_univ, hc] using card_filter_add_card_filter_not (s := univ) inside
  let ends := fun u : Label (n+1) d => ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0
  have hA : (∑ u ∈ A, ends u) = A.card * (d^(n+1)*S) := by
    have h u (hu : u ∈ A) : ends u = d^(n+1)*S := by
      have hi : u i = s := (mem_filter.mp hu).2
      simp [ends,hi,hc]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  have hB : (∑ u ∈ B, ends u) = B.card * (d^n*S) := by
    have h u (hu : u ∈ B) : ends u = d^n*S := by
      have hi : u i ≠ s := (mem_filter.mp hu).2
      simp only [ends,hi,false_or]
      rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_fixed_symbol]
    simp only [sum_congr rfl h, sum_const, nsmul_eq_mul, Nat.cast_id]
  change ∑ u, ends u = _
  rw [← sum_filter_add_sum_filter_not univ inside ends, hA, hB, ha,
    show 2*d^(n+1)-d^n = d^(n+1)+B.card by omega]
  ring

namespace Physical

variable {n d blocks width : ℕ}

private abbrev Pieces (n d blocks width : ℕ) :=
  (Packet n d blocks × (Vertex n × Fin width)) ⊕ SingleSlot n d blocks width

private def pieceRow (i : Fin (n+1)) : Pieces n d blocks width → Sym2 (Fin d)
  | .inl (p, _, _) => itemRow i (.inl p : Item n d blocks width)
  | .inr z => itemRow i (.inr z)

private theorem slot_meets (i : Fin (n+1)) (s : Fin d) (a : Pieces n d blocks width) :
    let z := (splitSlot n d blocks width).symm a
    (z.1.1 i = s ∨ z.1.2 i = s) ↔ s ∈ pieceRow i a := by
  rcases a with ⟨p,v,j⟩ | z
  · change _ ↔ s ∈ Sym2.mk (p.1.1 i).val.1 (p.1.1 i).val.2
    rw [Sym2.mem_iff]
    let corner := Fin.cons (α := fun _ : Fin (n+1) => Bool) p.1.2 (fun k => finTwoEquiv (v k))
    change ((if corner i then (p.1.1 i).val.2 else (p.1.1 i).val.1) = s ∨
      (if corner i then (p.1.1 i).val.1 else (p.1.1 i).val.2) = s) ↔ _
    cases corner i <;> simp [eq_comm,or_comm]
  · change (z.1.val.1 i = s ∨ z.1.val.2 i = s) ↔ s ∈ Sym2.mk (z.1.val.1 i) (z.1.val.2 i)
    simp [Sym2.mem_iff,eq_comm]

/-- The charge in the actual packet and singleton inventory equals the incidence
count of the original padded slots. Each incident packet contributes all its
antipodal words and each incident singleton contributes one bit. -/
theorem item_raw_eq_groupRaw (i : Fin (n+1)) (s : Fin d) :
    (∑ p : Packet n d blocks, if s ∈ itemRow i (.inl p : Item n d blocks width)
        then 2^n*width else 0) +
      (∑ z : SingleSlot n d blocks width, if s ∈ itemRow i (.inr z) then 1 else 0) =
    groupRaw (blocks*width) i s := by
  let w := fun z : Slot n d blocks width => if z.1.1 i = s ∨ z.1.2 i = s then 1 else 0
  let f := fun a : Pieces n d blocks width => if s ∈ pieceRow i a then 1 else 0
  have eq : ∑ a, f a = ∑ z, w z :=
    Fintype.sum_equiv (splitSlot n d blocks width).symm f w fun a => by
      simp only [f,w,slot_meets]
  have hf : ∑ a, f a = _ := Fintype.sum_sum_type f
  rw [hf, Fintype.sum_prod_type (fun a : Packet n d blocks × (Vertex n × Fin width) => f (.inl a))] at eq
  have hw (uv : Label (n+1) d × Label (n+1) d) :
      (∑ j : Fin (blocks*width), w (uv,j)) = if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0 := by
    by_cases h : uv.1 i = s ∨ uv.2 i = s <;> simp [w,h]
  have hp (p : Packet n d blocks) :
      (∑ v : Vertex n × Fin width, f (.inl (p,v))) =
        if s ∈ itemRow i (.inl p : Item n d blocks width) then 2^n*width else 0 := by
    by_cases h : s ∈ itemRow i (.inl p : Item n d blocks width) <;>
      simp [f,pieceRow,h,Vertex]
  rw [Fintype.sum_prod_type w] at eq
  simp_rw [hp,hw] at eq
  rw [Fintype.sum_prod_type (fun uv : Label (n+1) d × Label (n+1) d =>
    if uv.1 i = s ∨ uv.2 i = s then blocks*width else 0)] at eq
  exact eq

end Physical

end Cube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedVertexModel
section
/-! # Numbering exactly the packet vertices incident at one group

For one packet and one of its two grouping symbols, the selected cube bit
is fixed. Insert this bit into the little-endian rank of the remaining
coordinates. Division and remainder recover the local rank and all physical
vertex numbers in that group occur exactly once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.VertexIndex

variable {n d blocks : ℕ}

/-- Little-endian index of the binary cube vertex. -/
def number {a : ℕ} : Vertex a ≃ Fin (2^a) := finFunctionFinEquiv

/-- Bit read from a product-alphabet label's little-endian word. -/
theorem digit_number {a b : ℕ} (u : Label a b) (i : Fin a) :
    (finFunctionFinEquiv u).val / b^i.val % b = (u i).val :=
  congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) i)

/-- Insert one digit at the binary place `scale`, preserving the other digits. -/
def insertBit (scale bit k : ℕ) := scale*(2*(k/scale)+bit) + k%scale

/-- Delete the binary digit at the given place. -/
def removeBit (scale k : ℕ) := scale*(k/scale/2) + k%scale

/-- The upper or lower alphabet symbol at the chosen grouping coordinate. -/
def groupSymbol (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) : Fin d :=
  if high then (p.1.1 i).val.2 else (p.1.1 i).val.1

/-- Reversing a packet flips just the first coordinate's grouping bit. -/
def ownerBit (i : Fin (n+1)) (orientation high : Bool) : Bool :=
  if i = 0 then xor high orientation else high

theorem vertex_iff (p : Packet n d blocks) (v : Vertex (n+1)) (i : Fin (n+1)) (high : Bool) :
    vertexLabel p v i = groupSymbol p i high ↔ finTwoEquiv (v i) = ownerBit i p.1.2 high := by
  have h := (p.1.1 i).property.ne
  by_cases hi : i = 0
  · subst i
    cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v 0) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hor, hv, h, h.symm]
  · cases high <;> cases hor : p.1.2 <;> cases hv : finTwoEquiv (v i) <;>
      simp [vertexLabel, cornerBits, groupSymbol, ownerBit, hi, hv, h, h.symm]

theorem bool_injective : Function.Injective Bool.toNat := by decide

theorem bit_toNat (v : Fin 2) : (finTwoEquiv v).toNat = v.val := by fin_cases v <;> rfl

private theorem mixed_lt {scale high low top : ℕ} (hl : low < scale) (hh : high < top) :
    scale*high + low < scale*top := by
  calc
    _ < scale*high+scale := Nat.add_lt_add_left hl _
    _ = scale*(high+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem high_count (i : Fin (n+1)) : 2^i.val * 2^(n-i.val) = 2^n := by
  rw [← pow_add, Nat.add_sub_of_le (by omega : i.val ≤ n)]

/-- Inserting one bit preserves the full-vertex index bound. -/
theorem insert_lt (i : Fin (n+1)) (bit : Bool) (k : Fin (2^n)) :
    insertBit (2^i.val) bit.toNat k.val < 2^(n+1) := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hk : k.val / 2^i.val < 2^(n-i.val) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    simpa only [mul_comm (2^(n-i.val)), high_count i] using k.isLt)
  have hh : 2*(k.val/2^i.val)+bit.toNat < 2*(2^(n-i.val)) := by have := bit.toNat_le; omega
  calc
    _ < 2^i.val * (2 * (2^(n-i.val))) := mixed_lt (Nat.mod_lt _ hs) hh
    _ = _ := by rw [mul_left_comm, high_count, pow_succ']

theorem remove_lt (i : Fin (n+1)) (v : Fin (2^(n+1))) : removeBit (2^i.val) v.val < 2^n := by
  have hs : 0 < 2^i.val := pow_pos (by decide) _
  have hh : v.val / 2^i.val < 2*(2^(n-i.val)) := (Nat.div_lt_iff_lt_mul hs).mpr (by
    rw [mul_assoc, mul_comm (2^(n-i.val)), high_count, ← pow_succ']; exact v.isLt)
  exact (mixed_lt (Nat.mod_lt v.val hs) (show v.val / 2^i.val / 2 < 2^(n-i.val) by omega)).trans_eq
    (high_count i)

theorem insert_digit {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    insertBit s b.toNat k / s % 2 = b.toNat := by
  simp only [insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by have := b.toNat_le; omega)

theorem remove_insert {s : ℕ} (hs : 0 < s) (b : Bool) (k : ℕ) :
    removeBit s (insertBit s b.toNat k) = k := by
  simp only [removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs), add_zero,
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (show b.toNat < 2 by have := b.toNat_le; omega),
    Nat.mul_add_mod, Nat.mod_mod, Nat.div_add_mod]

theorem insert_remove {s v : ℕ} (hs : 0 < s) {b : ℕ} (h : v/s % 2 = b) :
    insertBit s b (removeBit s v) = v := by
  simp only [← h, removeBit, insertBit, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt _ hs),
    add_zero, Nat.div_add_mod, Nat.mul_add_mod, Nat.mod_mod]

/-- The native integer loop index enumerates precisely the vertices of the
packet incident at one specified symbol of the grouping coordinate. -/
def owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) :
    Fin (2^n) ≃ {v : Vertex (n+1) // vertexLabel p v i = groupSymbol p i high} where
  toFun k :=
    let b := ownerBit i p.1.2 high
    let x : Fin (2^(n+1)) := ⟨insertBit (2^i.val) b.toNat k.val, insert_lt i b k⟩
    ⟨number.symm x, (vertex_iff p _ i high).mpr (by
      apply bool_injective
      rw [bit_toNat (number.symm x i), ← digit_number (b := 2) (number.symm x) i, show finFunctionFinEquiv (number.symm x) = x from number.apply_symm_apply x]
      exact insert_digit (pow_pos (by decide) _) _ _)⟩
  invFun v := ⟨removeBit (2^i.val) (number v.val).val, remove_lt i _⟩
  left_inv k := Fin.ext (by
    dsimp only
    rw [number.apply_symm_apply]
    exact remove_insert (pow_pos (by decide) _) _ _)
  right_inv v := by
    apply Subtype.ext
    apply number.injective
    simp only [number.apply_symm_apply]
    apply Fin.ext
    apply insert_remove (pow_pos (by decide) _)
    rw [show number v.val = finFunctionFinEquiv v.val from rfl, digit_number (b := 2) v.val i, ← bit_toNat (v.val i),
      (vertex_iff ..).mp v.property]

/-- The inserted index is the actual table ordinal of the owned vertex. -/
theorem number_owned (p : Packet n d blocks) (i : Fin (n+1)) (high : Bool) (k : Fin (2^n)) :
    (number ((owned p i high k).val)).val = insertBit (2^i.val) (ownerBit i p.1.2 high).toNat k.val :=
  congrArg Fin.val (number.apply_symm_apply _)

end Cube.Physical.VertexIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPadding
section
/-! # Embedding a profile's actual crossing cables into the padded packet layout

For a fixed pack at the end of an epoch path the local grid absorbs all
within-cell edges. The remaining oriented cables are taken in their public
order. The balancing inequality supplies enough slots in every pair of product
labels, and their occupied intervals recover exactly the public bit assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing
open scoped Classical

variable {D m n d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- Source cell of a surviving, oriented crossing cable. -/
abbrev crossSrc (e : N.CrossingEdge cell) : Cell := cell (N.src e.val)

/-- Destination cell of a surviving, oriented crossing cable. -/
abbrev crossDst (e : N.CrossingEdge cell) : Cell := cell (N.dst e.val)

/-- Public bit width of the surviving cable. -/
abbrev crossWidth (e : N.CrossingEdge cell) : ℕ := N.width e.val

/-- Number the crossing cables without changing any within-cable bit ordinal. -/
def numberedBits (ord : N.CrossingEdge cell ≃ Fin m) :
    LiveBit N cell ≃ ((i : Fin m) × Fin (crossWidth N cell (ord.symm i))) :=
  Equiv.sigmaCongr ord fun e => finCongr (by rw [ord.symm_apply_apply])

/-- Embed each actual crossing bit in its interval. The interval's bin is the
ordered pair of the two cells' public product labels. -/
def packedSlotEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ blocks*bc) :
    LiveBit N cell ↪ Slot n d blocks bc :=
  (numberedBits N cell ord).toEmbedding.trans (slotEmbedding _ _ blocks bc cap)

/-- The endpoint labels and exact interval offset of every real bit on the
chosen profile path. Distinct bits remain distinct even if their labels agree. -/
theorem packedSlot_address (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
    let s := packedSlotEmbedding N cell ord label blocks bc cap ⟨e,j⟩
    s.1 = (label (crossSrc N cell e),label (crossDst N cell e)) ∧
      s.2.val = intervalStart u (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  let u := cablePair ord (crossSrc N cell) (crossDst N cell) label
  let y := numberedBits N cell ord ⟨e,j⟩
  have he := slotEmbedding_address u (crossWidth N cell ∘ ord.symm) blocks bc cap y.1 y.2
  have hf : u y.1 = (label (crossSrc N cell e),label (crossDst N cell e)) := by
    change (label (crossSrc N cell (ord.symm (ord e))),label (crossDst N cell (ord.symm (ord e)))) = _
    rw [ord.symm_apply_apply]
  exact ⟨he.1.trans hf, he.2⟩

/-- The unused physical slots of each label pair are precisely the tail
beginning at its total live width. -/
theorem mem_range_packedSlot_iff (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) (blocks bc : ℕ) (cap)
    (u : Label (n+1) d × Label (n+1) d) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (packedSlotEmbedding N cell ord label blocks bc cap) ↔
      j.val < load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) u := by
  let E := numberedBits N cell ord
  let s := slotEmbedding _ _ blocks bc cap
  have h : Set.range (s ∘ E) = Set.range s := E.surjective.range_comp s
  change (u,j) ∈ Set.range (s ∘ E) ↔ _
  rw [h]
  exact mem_range_slotEmbedding_iff ..

variable [Fintype Cell] [DecidableEq Cell]

/-- The capacity follows from the actual bit-load inequalities at the chosen
cells, and uses the same block-rounded width as the paper. -/
noncomputable def balancedPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (label : Cell → Label (n+1) d) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ} (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
      u v) label ≤ 4*W/(Z : ℝ)^2) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc Z) bc :=
  packedSlotEmbedding N cell ord label _ _ (load_le_blocks ord (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) label (fun e => e.property) hW hb hZ balanced)

omit [Fintype Cell] [DecidableEq Cell] in
/-- A physical packet assignment reconstructs a single bit on each crossing
wire. Conversely, each crossing assignment has exactly one padded completion
satisfying the pins. -/
theorem existsUnique_padded {blocks bc : ℕ} (e : LiveBit N cell ↪ Slot n d blocks bc)
    (w : N.CrossingAssignment cell) :
    ∃! a : Slot n d blocks bc → Bool, (∀ s ∉ Set.range e, a s = false) ∧ ∀ b, a (e b) = w b.1 b.2 := by
  let v (b : LiveBit N cell) := w b.1 b.2
  refine ⟨zeroExtend e v, ⟨fun s hs => zeroExtend_unused e v hs, fun b => zeroExtend_image e v b⟩, ?_⟩
  intro a ha
  have h : a ∘ e = v := funext ha.2
  simpa only [← h] using (zeroExtend_of_pinned e a ha.1).symm

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end
end

