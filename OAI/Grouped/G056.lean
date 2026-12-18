module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G031
public import OAI.Fused.B0376x0
public import OAI.Grouped.G053
public import OAI.Fused.B0364
public import OAI.Grouped.G034
public import OAI.Grouped.G012
public import OAI.Grouped.G009
public import OAI.Grouped.G023
public import OAI.Grouped.G055
public import OAI.Grouped.G046
public import OAI.Fused.B0076x4
public import OAI.Grouped.G051
public import OAI.Compact.P120
public import OAI.Fused.B0324
public import OAI.Grouped.G021
public import OAI.Compact.P044
public import OAI.Compact.P051
public import OAI.Grouped.G033
public import OAI.Grouped.G047
public import OAI.Grouped.G041
public import OAI.Fused.B0342x1
public import OAI.Grouped.G030
public import OAI.Grouped.G037
public import Mathlib.Data.List.Forall2
public import OAI.Grouped.G052
public import OAI.Grouped.G050
public import OAI.Fused.W0091
public import OAI.Fused.W0057
public import OAI.Fused.B0358
public import OAI.Fused.B0321x0
public import OAI.Grouped.G045
public import OAI.Grouped.G039
public import OAI.Fused.W0082
public import OAI.Grouped.G048
public import OAI.Grouped.G044

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalCheckedCellReport
section


/-! # Exact positive signed weight on the unique checked cell report bit string -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports VPVNP.TapeWord
open scoped Classical




/-- Count words as delivered by the physical count-first report bank. -/
def countPart {g d : ℕ} (v : Fin g → Fin d → Bool) : List Bool := (List.ofFn fun i => List.ofFn (v i)).flatten

@[simp] theorem countPart_length {g d : ℕ} (v : Fin g → Fin d → Bool) : (countPart v).length = g*d := by
  simp [countPart,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const]

theorem countPart_injective {g d : ℕ} : Function.Injective (@countPart g d) := by
  intro a b eqn
  let m := fun i => (lookup (countPart a) i).toNat
  have ha : literalBitsAt m 0 (countPart a) := by simpa [m] using bank_words [] (countPart a)
  have hb : literalBitsAt m 0 (countPart b) := eqn ▸ ha
  funext i j
  have e := (count_bits m 0 a ha i j).symm.trans (count_bits m 0 b hb i j)
  cases ha : a i j <;> cases hb : b i j <;> simp_all

/-- Actual checked report chosen by a fixed core: exact row counts followed
by the copied original weighted-source choices. -/
noncomputable def canonicalTail (obs : List (Bool × Option ℕ)) (g d : ℕ) (pre : List Bool) (bs : List Bundle) : List Bool :=
  countPart (observationCounts obs g d) ++ useTape pre bs

theorem append_checked {D : Directory} (extra : List Record) (wire : ∀ r ∈ extra, Wiring r)
    (bank : ℕ → Bool) (os : List (Bool × Option ℕ)) :
    (appendRows D extra).guardedObservations bank = some os ↔
      D.guardedObservations bank = some os ∧ ∀ r ∈ extra, r.Valid D.boxes bank := by
  have eq : (appendRows D extra).occurrences=D.occurrences := by
    rw [← Directory.blocks_visits,← Directory.blocks_visits,append_blocks _ _ wire]
  simp only [Directory.guarded_some,appendRows,List.forall_mem_append]
  change ((_ ∧ _) ∧ (appendRows D extra).observations bank=some os) ↔ ((_ ∧ _) ∧ _)
  have ho : (appendRows D extra).observations bank=D.observations bank := by unfold Directory.observations; rw [eq]
  rw [ho]
  tauto

/-- Conditional on a fixed passing core, the actual typed packet has integer
weight one on its unique report spelling and zero on every other spelling. -/
theorem checked_report_weight {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts = countFields pre.length l.gadgets l.countWidth)
    (seen : D.guardedObservations (lookup (pre++c.bits)) = some obs)
    (core : ∀ b ∈ bs, b.CorePass pre)
    (width : (c.bundles.map ReportBundle.useCount).sum = (bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) =
      if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  let uses := c.bundles.flatMap fun b => List.ofFn b.uses
  have unsigned' : (appendRows D extra).SignFree := unsigned
  have huse : uses.length=(bs.map Bundle.useBits).sum := by
    simp only [uses,List.length_flatMap,List.length_ofFn]
    exact width
  have useIff : (∀ r ∈ extra, r.Valid D.boxes bank) ↔ uses=useTape pre bs := by
    have result := supplements_iff_useTape pre (countPart c.counts) uses bs D.boxes core huse
    rw [countPart_length] at result
    simpa only [List.append_assoc,ReportCell.bits,bank,extra,countPart,uses] using result
  have check : (∃ os, (appendRows D extra).guardedObservations bank = some os ∧
      countsValid bank (appendRows D extra).reportedCounts os) ↔ c.bits=canonicalTail obs l.gadgets l.countWidth pre bs := by
    constructor
    · rintro ⟨os,pass,counts⟩
      obtain ⟨orig,extraPass⟩ := (append_checked extra (supplements_wiring _ _) bank os).mp pass
      have eq := Option.some.inj (seen.symm.trans orig)
      subst os
      change countsValid bank D.reportedCounts obs at counts
      rw [layout] at counts
      have digit := (c.checkedCounts pre obs range fit).mp counts
      exact congrArg₂ List.append (congrArg countPart digit) (useIff.mp extraPass)
    · intro spell
      have parts := List.append_inj (show countPart c.counts ++ uses =
        countPart (observationCounts obs l.gadgets l.countWidth) ++ useTape pre bs from spell)
        (by rw [countPart_length,countPart_length])
      refine ⟨obs,(append_checked extra (supplements_wiring _ _) bank obs).mpr ⟨seen,useIff.mpr parts.2⟩,?_⟩
      change countsValid bank D.reportedCounts obs
      rw [layout]
      exact (c.checkedCounts pre obs range fit).mpr (countPart_injective parts.1)
  change (appendRows D extra).weight bank = if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0
  rw [unsigned'.weight_guarded]
  exact if_congr check rfl rfl

/-- On a failing original core every count and use spelling is rejected by
the same positive native checker. -/
theorem checked_report_absent {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (unsigned : D.SignFree)
    (none_ : D.guardedObservations (lookup (pre++c.bits)) = none) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) = 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  have h : (appendRows D extra).SignFree := unsigned
  change (appendRows D extra).weight bank = 0
  rw [h.weight_guarded]
  apply ite_eq_right
  rintro ⟨os,pass,_⟩
  have orig := ((append_checked extra (supplements_wiring _ _) bank os).mp pass).1
  have absurd : none = some os := none_.symm.trans orig
  cases absurd

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalCheckedCellNative
section


/-! # Unique real report and auxiliary return tape for one fixed passing cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout}

/-- Feeding a finite native choice vector to the true decoder reconstructs
exactly that vector in the cell's count-and-use report section. -/
theorem ReportCell.finiteTape_bits (c : ReportCell l) (x : Fin c.tailWidth → Bool) :
    (c.withTape (lookup (List.ofFn x)) 0).bits = List.ofFn x := by
  rw [ReportCell.withTape_bits,reportSlice]
  apply congrArg List.ofFn
  funext i
  simpa only [List.append_nil,Nat.zero_add] using CellSparse.lookup_prefix x [] i

private theorem exists_spelling {xs : List Bool} {n : ℕ} (h : xs.length=n) :
    ∃ x : Fin n → Bool, List.ofFn x=xs := by
  subst n
  exact ⟨xs.get,by simp⟩

/-- The original report vector and the genuine residual bytecode choices
are both forced. Every surviving native choice has positive sign. This
statement classifies every candidate tape, including all malformed reports. -/
theorem fixed_native_cell {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle)
    (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts=countFields (privateWires+boundary.length) l.gadgets l.countWidth)
    (seen : ∀ t, D.guardedObservations (lookup (List.ofFn g ++ boundary ++ t))=some obs)
    (core : ∀ b ∈ bs, b.CorePass (List.ofFn g ++ boundary))
    (width : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let pre := List.ofFn g ++ boundary
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∃ u : List Bool, ∀ (x : Fin c.tailWidth → Bool) (tail : List Bool) (sg : Bool),
      Copied.Accepted result w order g (boundary++List.ofFn x) tail sg ↔
        List.ofFn x=canonicalTail obs l.gadgets l.countWidth pre bs ∧ tail=u ∧ sg=false := by
  let pre := List.ofFn g ++ boundary
  let start := privateWires+boundary.length+l.gadgets*l.countWidth
  let extra := supplements start bs
  let result := appendRows D extra
  let correct := canonicalTail obs l.gadgets l.countWidth pre bs
  let tails := fun x : Fin c.tailWidth → Bool => Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have clen : correct.length=c.tailWidth := by
    simp only [correct,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,width]
  have actualUnsigned : result.SignFree := unsigned
  have fits := append_profile profile extra (supplements_wiring start bs)
  have accept (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool) :
      Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ (t,sg) ∈ tails x :=
    Compact.typed_native_assignment result _ _ positiveWord fits (clock x) g t sg
  have weight (x : Fin c.tailWidth → Bool) : ((tails x).card : ℤ) = if List.ofFn x=correct then 1 else 0 := by
    let row := c.withTape (lookup (List.ofFn x)) 0
    have bits : row.bits=List.ofFn x := c.finiteTape_bits x
    have widths : (row.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum := by
      simpa only [row,ReportCell.withTape,tapeBundles_useCount] using width
    have obs0 : D.guardedObservations (lookup (pre++row.bits)) = some obs := seen row.bits
    have h := checked_report_weight row D pre bs obs unsigned (plen ▸ layout) obs0 core widths range fit
    dsimp only at h
    rw [plen,bits] at h
    rw [unsigned_card result actualUnsigned]
    simpa only [pre,List.append_assoc,correct,result,extra,start] using h
  obtain ⟨x₀,hx₀⟩ := exists_spelling clen
  have size : (tails x₀).card=1 := by
    have he := weight x₀
    rw [ite_eq_left_iff.mpr (by intro no; exact False.elim (no hx₀))] at he
    exact_mod_cast he
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp size
  have huMem : u ∈ tails x₀ := by simp [hu]
  have plus : u.2=false := unsigned_positive result actualUnsigned [] (List.ofFn g) (boundary++List.ofFn x₀) u.1 u.2 huMem
  refine ⟨u.1,fun x t sg => ?_⟩
  change Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ List.ofFn x=correct ∧ t=u.1 ∧ sg=false
  rw [accept]
  by_cases hx : List.ofFn x=correct
  · have ex : x=x₀ := List.ofFn_injective (hx.trans hx₀.symm)
    subst x
    rw [hu,Finset.mem_singleton]
    simp only [hx₀,true_and]
    constructor
    · rintro rfl
      exact ⟨rfl,plus⟩
    · rintro ⟨rfl,hsg⟩
      exact Prod.ext rfl (hsg.trans plus.symm)
  · have eq := weight x
    simp only [hx,ite_false] at eq
    have empty : tails x=∅ := Finset.card_eq_zero.mp (show (tails x).card=0 by exact_mod_cast eq)
    simp [empty,hx]

/-- A failing fixed core has no accepted native report or residual choice tape.
This excludes every positive and negative return without a cancellation argument. -/
theorem fixed_native_absent {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle) (unsigned : D.SignFree)
    (absent : ∀ t, D.guardedObservations (lookup (List.ofFn g++boundary++t))=none)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∀ (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool),
      ¬ Copied.Accepted result w order g (boundary++List.ofFn x) t sg := by
  let pre := List.ofFn g++boundary
  let extra := supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs
  let result := appendRows D extra
  dsimp only
  intro x t sg accepted
  let row := c.withTape (lookup (List.ofFn x)) 0
  have bits : row.bits=List.ofFn x := c.finiteTape_bits x
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have weight := checked_report_absent row D pre bs unsigned (absent row.bits)
  dsimp only at weight
  rw [plen,bits,List.append_assoc] at weight
  have sign : result.SignFree := unsigned
  let T := Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have size : (T.card : ℤ)=0 := (unsigned_card result sign [] (List.ofFn g) (boundary++List.ofFn x)).trans weight
  have empty := Finset.card_eq_zero.mp (show T.card=0 by exact_mod_cast size)
  have mem : (t,sg) ∈ T := (Compact.typed_native_assignment result _ _ positiveWord
    (append_profile profile extra (supplements_wiring _ _)) (clock x) g t sg).mp accepted
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P082
section


-- ORIGINAL MODULE OAI.Fused.B0298x1
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
section
/-! # Counting all scalar occurrences on an assigned packet path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries
open scoped BigOperators Classical

set_option synthInstance.maxSize 1000

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    [Fintype Cell] [DecidableEq Cell] {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {N : Network D P bits} {cell : N.Site → Cell}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
    (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (words : PowerWords Team Param Gadget B N tags) (label : Cell → Label (n+1) d)
    (team : Fin d → Team)

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] in
/-- On any actual path, a cube vertex selects exactly one local table
position. The public owner of this vertex can depend on the entire selector. -/
theorem pathExtra_count_le_one (a : Path N cell n d blocks b h K s)
    (v : Packet n d blocks × Vertex (n+1)) (g : Gadget) :
    (counters (pathExtra (Param := Param) pos a v)).2 g ≤ 1 := by
  let selected := pos v.1 (Cube.Tally.packetEntry D b s (a.2.2.2.1 v.1) v.2 (a.2.2.1 v.1) (a.2.2.2.2 v.1))
  change (Finsupp.single selected (1:ℕ)) g ≤ 1
  classical
  by_cases h : selected = g <;> simp [h]

omit [Fintype Cell] in
/-- Every global scalar multiplicity fits the total expanded host payload
plus one table use for each packet vertex, independent of owner and field. -/
theorem pathTally_count_le {payload : N.Site → ℕ} (ht : PayloadBound tags payload)
    (a : Path N cell n d blocks b h K s) (g : Gadget) :
    (∑ t, (pathTally slot tags x pos words label team a).counts t g) ≤
      (∑ v, payload v) + Fintype.card (Packet n d blocks × Vertex (n+1)) :=
  words.counts_le_payload (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) ht (pathExtra_count_le_one pos a) g

end Cube.Physical

namespace Diagonal.Tally

open scoped BigOperators Classical

/-- Numbering teams and parameter labels for the entry reader preserves each
scalar's exact total multiplicity. -/
theorem sum_renumber_counts {T U P Q G : Type*} [Fintype T] [Fintype U]
    {b : ℕ} (teams : T ≃ U) (params : P ≃ Q) (t : Tally T P G b) (g : G) :
    (∑ u, (t.renumber teams params).counts u g) = ∑ v, t.counts v g :=
  Fintype.sum_equiv teams.symm _ _ (fun _ => rfl)

end Diagonal.Tally

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedGadgetBounds
section
/-! # Multiplicities on the numbered paths of equation (11.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Assigned

open Crossing Packing _root_.OAI.Computability.BorderVNP.Cube Branch
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D n d b h K s exp k size : ℕ} {Team Team' Gadget History Hidden Pin : Type}
    [Fintype Team] [Fintype Team']
    {Port : History → Type} {width : (q : History) → Port q → ℕ}
    (N : (q : History) → Network D (Port q) (width q))
    (packet : ∀ q, PacketPlacement Team n d b h K (N q))
    (tags : ∀ q, Hidden → Tracked Team (PairedParameters k size) Gadget exp (N q))
    (pin : Pin → ∀ q, Ports (width q)) (pos : TableEntry n b h K s → Gadget)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (teams : Team ≃ Team')

/-- The scalar word read at any numbered, fully assigned term is bounded
by the expanded payload of that same stored history and the vertices of its
own cube packets. The fine hidden choice changes the values within these
records, while the bound accounts for every original scalar use. -/
theorem numbered_counts_le (payload : ∀ q, (N q).Site → ℕ)
    (bound : ∀ q z, PayloadBound (tags q z).tags (payload q))
    (i : Pin) (a : Path N packet tags pin pos i) (g : Gadget) :
    (∑ t, (numbered N packet tags pin pos ord teams i a).counts t g) ≤
      (∑ v, payload a.1 v) + Fintype.card (Packet n d (packet a.1).blocks × Vertex (n+1)) := by
  rw [numbered,Tally.sum_renumber_counts]
  let p := packet a.1
  let t := tags a.1 a.2.1
  let run := a.2.2.val
  exact Physical.pathTally_count_le p.slot t.tags (pin i a.1) (fun _ => pos) t.words
    p.label (p.team run.2.2.2.1) (bound a.1 a.2.1) run g

end Diagonal.CellEntries.Assigned

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0077
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
section
/-! # One signed clock window on the physical team sequence before the stretch is chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing Cover Epoch PackedHistoryCircuit.Normalized TeamScales
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock

variable {D m : ℕ} [NeZero D] {L : Type*} [Field L] {e : PaidIdentity L D m} {S : SiteSchedule e}
    {a extra : ℕ} (s : EpochScales S a extra)

/-- The five signed phase windows at the actual team count and per-team batch size.
Each window is shared by all substitutions and profile branches at that length. -/
noncomputable def EpochScales.signedWindows (degree K fixed F H n r : ℕ) : PhaseCharges :=
  let R := teams s.α s.τ (epochCopies S) n
  let ξ := (s.τ:ℝ)/5
  uniformWindows r R (exterior ξ r n) ⌈publicWork a s.α r n R⌉₊
    ⌈localWork a degree s.α ξ r n R⌉₊ K fixed F H

/-- Choose the allowed interval of processor exponents before the candidate circuit or
the public geometry branches are supplied. It pays every phase of the signed evaluator
at the same physical length, batch size and team count. -/
theorem EpochScales.signed_clock_range (degree K fixed F H : ℕ) (ha : 1 ≤ a) :
    ∃ ν : ℝ, 0 < ν ∧ AdmissibleRange ν (fun n r =>
      let c := s.signedWindows degree K fixed F H n r
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ((s.τ:ℝ)/5) r n) := by
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  obtain ⟨ν,pos,windows⟩ := eventually_uniformWindows a degree K fixed F H ha hα.le s.alpha_cube
    (by positivity : 0 < (s.τ:ℝ)/5) (by linarith [s.tau_small,s.alpha_small])
  refine ⟨ν,pos,?_⟩
  filter_upwards [windows,eventually_many_teams hα (s.τ:ℝ) (epochCopies_pos S) 1,eventually_ge_atTop 1]
    with n fit enough hn
  intro r hr cap
  exact fit r _ hr enough cap (teams_le (epochCopies_pos S) hn ht.le s.copy_rate)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSourceWindows
section
/-! # The measured signed source on the selected physical team and grid parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock BorderVNP.Cube
open scoped Classical

variable {F : Type} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The genuine source emitter includes the two sorted packet sections after the
routing and control columns. Bounding its interpreter therefore pays their full
word widths, even when most entries are padding. The finish scan may process a
different number of report words on this history. -/
theorem signed_emitted_and_report_words {p d gates pins cables route cells original controls field w reportWords : ℕ}
    {budget : ℝ} (width : 1≤w) (bits : 1≤field)
    (finish : (w+1)*reportWords≤⌈budget⌉₊) :
    let output := cables*3+(route+((cells+(original+cells))+(controls+CellPacketGeometry.Total p d)))
    (GeometryAdviceRate.ticks gates pins output field w : ℝ) ≤ budget →
    (w+1)*max (2^p+2^d) reportWords ≤ ⌈budget⌉₊ ∧ output ≤ ⌈budget⌉₊ := by
  intro output geometry
  have cost : GeometryAdviceRate.ticks gates pins output field w ≤ ⌈budget⌉₊ := by
    exact_mod_cast geometry.trans (Nat.le_ceil budget)
  have columns : CellPacketGeometry.Total p d ≤ output :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  obtain ⟨words,out⟩ := geometrySubarrays_le (k:=gates) (u:=pins) width bits columns
  refine ⟨?_,out.trans cost⟩
  rcases le_total (2^p+2^d) reportWords with h | h
  · simpa only [max_eq_right h] using finish
  · simpa only [max_eq_left h] using words.trans cost

/-- At the chosen grid depth, actual team count, physical word width and stretched
batch, the measured source charges fit the very windows used by the positive
continuation. The public report field can have the sparse scanner's actual size.
The threshold precedes the substituted pin, every public receipt and all reader data. -/
theorem JointSchedule.eventually_signed_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree bits rowFactor fixed emitted H : ℕ) (exponent : E+2 ≤ degree) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let w := b.physical.word n
    let ξ := (s.τ:ℝ)/5
    let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
    let M := max ((epochGrowth S extra)^epochs s.τ n) R
    let Z := Routing.labelCount a s.α n
    let X := exterior ξ r n
    let P := RoutingISA.Evaluator.publicWork a s.α r n R
    let windows := s.signedWindows degree (512*(a+bits+1)) fixed emitted H n r
    ∀ (words k pins outputs field entries cells bundles core powers rectangle reader : ℕ)
        (l : LabelIndex.Layout) (mem : ℕ → ℕ) (weights : GroupWeights.Layout) (teams : TeamNative.Layout)
        (header : HeaderDecode.Layout),
      let geo := GeometryAdviceRate.ticks k pins outputs field w
      let costs := phaseCharges core geo fixed R V entries cells bundles
        (descriptorTicks l mem (Z-1) a weights teams) (declarationTicks header (a-1) bits) l.cableCount (Z^2+X+1)
        emitted H w words powers X rectangle reader
      1+l.cells+l.cableCount+l.deliveryCount ≤ rowFactor*(V+1)*(M+1) → l.labels=Z → 1≤Z →
      weights.cells=l.cells → teams.groups=weights.groups → teams.r+1≤weights.groups → weights.groups≤l.labels →
      header.d=weights.groups → header.a=a → header.cw≤w → header.rw≤w →
      (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → entries≤R*V → cells≤outputs → bundles≤outputs →
      powers≤r*logWidth r n → rectangle+reader≤r →
      core≤2048*(X+(R+1)^3+(l.deliveryCount+weights.groups.choose 2)+r+1) →
      costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
        costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 ≤ (s.τ:ℝ) := by exact_mod_cast s.tau_pos.le
  have phases := eventually_measuredSourceWindows hα hτ (by linarith [s.tau_small,s.alpha_small] : (s.τ:ℝ)/5 ≤ 1)
    a degree bits rowFactor 1 fixed emitted H s.alpha_cube s.alpha_small.le (by omega) (epochGrowth S extra)
    (epochCopies S) (epochGrowth_bounds S extra).1 (epochCopies_pos S) s.growth.le s.copy_rate
  filter_upwards [phases,b.eventually_lengths 0,eventually_ge_atTop 1] with n all lengths pos
  intro r R w ξ V M Z X P windows words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header geo costs rows labels alphabet cellsEq groups team groupCount dEq axes cw rw wordCharge
    out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  have same := (b.sizes pos).1
  have rr : 1 ≤ r := stretch_one ..
  have rM : R ≤ max ((epochGrowth S extra)^epochs s.τ n) (TeamScales.teams s.α s.τ (epochCopies S) n) :=
    same.le.trans (le_max_right ..)
  have cap : (V:ℝ) ≤ (1:ℕ)*r*(n:ℝ)^(9/10:ℝ) := by
    simpa only [Nat.cast_one,one_mul] using lengths.cover.2.2.2.1
  have wordFit : w ≤ logWidth r n^degree := Nat.pow_le_pow_right (GeometryAdviceRate.indexWidths rr pos).1 exponent
  have actual := all r R V (Z-1) w words k pins outputs field entries cells bundles core powers rectangle reader
    l mem weights teams header rr (Nat.succ_pos _) rM cap (by simpa only [←same] using rows) labels (by omega)
    cellsEq groups team groupCount dEq axes cw rw wordFit wordCharge out paid privateRows cellFit bundlesFit powerFit readerFit coreFit
  change _ ≤ (uniformWindows r R X _ _ _ fixed emitted H).core ∧ _ at actual
  simpa only [costs,windows,EpochScales.signedWindows,←same] using actual

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativePositiveSupport
section
/-! # Joint reachability of the complete pre-call stage on the signed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim box lanes selectors symbols n w R : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
local notation "groups" => scheduleGroups dim (Tally.selectorWidth dim selectors lanes)
local notation "args" => signedInputs id (TeamRows.ownedGroups dim box lanes selectors symbols)

/-- Every genuinely accepting evaluation has a complete returning pin and public
preparation. This extraction is independent of the evaluator clock or reader value. -/
noncomputable def prefixOfBody (U : PinStart gen n w)
    (body : Returns (signedBody id) U.pub (install gen n U.routines) U.bank U.memory) : U.Prefix id := by
  let mac := install gen n U.routines
  let parts := (evaluateReturnEquiv U.pub mac epochPlacement groups args signedOccurrences U.bank U.memory U.pins).symm body
  let pin := U.pins parts.1
  let rest := (expansionReturnEquiv U.pub mac pin.val.2.1 pin.val.2.2 epochPlacement groups args signedOccurrences).symm parts.2.1
  exact ⟨parts.1,rest.1⟩

/-- On the joint support any complete local preparation can be used in a full
tuple of genuine preparations at the same exterior. Its report need not agree
with the later private checker or the broadcast subtotal. -/
theorem jointSupport_extend (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (localPrefix : (U u).Prefix id) :
    ∃ all : (v : Fin (R+1)) → (U v).Prefix id, all u=localPrefix := by
  classical
  exact ⟨Function.update (fun v => (supported v).some) u localPrefix,Function.update_self ..⟩

/-- The upper-bound hypothesis for the actual argument return can be established
by considering it in a full tuple on the same supported exterior. -/
theorem jointSupport_extend_arguments (U : Fin (R+1) → PinStart gen n w) (supported : jointSupport id U)
    (u : Fin (R+1)) (b : Fin (U u).guessWidth → Bool) :
    let T := U u
    let mac := install gen n T.routines
    ∀ pre : Returns (beforeRoute epochPlacement groups) T.pub mac (T.pins b).val.2.1 (T.pins b).val.2.2,
    ∀ routeRun : Returns route T.pub mac pre.val.2.1 pre.val.2.2,
    ∀ input : Returns args T.pub mac routeRun.val.2.1 routeRun.val.2.2,
      ∃ all : (v : Fin (R+1)) → (U v).Prefix id,
        (all u).2.val.1 = pre.val.1++(routeRun.val.1++input.val.1) ∧
        (all u).2.val.2=input.val.2 := by
  intro T mac pre routeRun input
  let tail := routeRun.property.seq input.property
  have full := (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program,groups]) (b := [route,args])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mpr (pre.property.seq tail)
  let joinedPrefix : T.Prefix id := ⟨b,⟨(pre.val.1++(routeRun.val.1++input.val.1),input.val.2),full⟩⟩
  obtain ⟨all,eqn⟩ := jointSupport_extend id U supported u joinedPrefix
  exact ⟨all,eqn ▸ rfl,eqn ▸ rfl⟩

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube PackedHistoryCircuit

variable {dim box lanes selectors symbols R r t d link inner n w : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- A team with no complete pre-call prefix contributes zero to the positive signed
product for every cutoff. The proof extracts the prefix from any accepted machine path.
It does not require a cost bound on malformed received packet bytes. -/
theorem positiveMasked_zero_of_prefix_empty (u : Fin (R+1)) (ticks burst clock : ℕ)
    (U : PinStart gen n w) (trace : List (TeamRAM.Event w)) (z : Bank w) (saved : Memory w) :
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    Runs (pub u) mac JointHeader.bootHeader (reg u) (processorMemory F w) trace z saved →
    f.Stable (readings z) → (saved f.dst).val ≠ 0 →
    U.pub=pub u → U.routines=mac → U.bank=Function.update z 10 (saved f.dst) → U.memory=saved →
    ¬ Nonempty (U.Prefix id) → positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u=0 := by
  intro ad F f boot stable positive publicEq routines start memory empty
  by_cases tag : modeTag (w := w) G args pin ext u=0
  · exact ite_eq_left tag
  rw [positiveMaskedNativeValue,ite_eq_right tag]
  let M := processorMachine (signedProgram id) (pub u) mac (reg u) F
  have impossible : IsEmpty (NativePath M ticks burst clock) := by
    constructor
    intro path
    obtain ⟨⟨v,mv,run⟩,_⟩ := (signedProgram_execute_iff id).mp path.property.1
    obtain ⟨z',mz,first,head,_,initial,copy⟩ := Runs.seq_iff.mp boot
    obtain ⟨bs,_,body⟩ := (evaluation_startup_iff f (signedBody id) initial copy stable positive).mp run
    apply empty
    apply Nonempty.intro ∘ U.prefixOfBody id
    refine ⟨(bs,v,mv),?_⟩
    rw [publicEq,routines,start,memory,←siteLibrary_installed gen n]
    exact body
  change nativeValue M ticks burst clock=0
  simp [nativeValue]

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeBootPinStart
section
/-! # The booted signed evaluator before authenticating its shared exterior

The header and each team's pin substitution are available immediately after
the physical copy. The records below can therefore be chosen on every
positive exterior before asking whether all teams reach their private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical

section Boot

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (gen : Fragment IO) (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w)
    (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (u : Fin (R+1))

local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "ad" => args u
local notation3 (prettyPrint := false) "loc" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase

/-- Actual incoming RAM, header trace and complete pin-return dictionary of one team. -/
structure BootedPinStart where
  /-- Trace of the executed scalar and packet startup and the common-header copy. -/
  trace : List (TeamRAM.Event w)
  /-- Registers after the copy. -/
  out : Bank w
  /-- Memory after the copy. -/
  memory : Memory w
  /-- Execution begins at the actual tape and native initial registers. -/
  boot : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out memory
  /-- Copy registers identify the physical partner and source. -/
  stable : (f).Stable (readings out)
  /-- The first copied word selects evaluation. -/
  positive : (memory (f).dst).val ≠ 0
  /-- The physical mask selects the positive branch. -/
  tagged : modeTag (w := w) G args pin ext u ≠ 0
  /-- The native dispatch prefix's addresses fit the processor word. -/
  frameFit : (pub u 0).val+15 < 2^w
  /-- Pin choices and all native pin returns correspond in both directions. -/
  pins : (Fin (loc).guessWidth → Bool) ≃
    Pins.Return (pub u) (install gen n mac) (Function.update out 10 (memory (f).dst)) memory
  /-- Each pin's actual prepared memory, trace spelling and cost. -/
  outputs : PositivePinOutputs loc pins

variable {gen G pub reg args pin ext u}
variable (B : BootedPinStart gen G pub reg args pin ext u)

/-- The pre-call pin state on the original shared exterior. -/
noncomputable def BootedPinStart.start : PinStart gen n w :=
  ⟨pub u,mac,Function.update B.out 10 (B.memory (f).dst),B.memory,(loc).guessWidth,B.pins⟩

/-- Actual ticks spent at entry to the positive evaluation branch. -/
def BootedPinStart.used : ℕ := traceCost B.trace+2

variable {dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ)

/-- A missing complete pre-call preparation makes this team's native value zero at
every cutoff, including on corrupt exterior payloads. -/
theorem BootedPinStart.zero_of_empty (ticks burst clock : ℕ) (empty : ¬ Nonempty (B.start.Prefix id)) :
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin ticks burst clock ext u = 0 :=
  positiveMasked_zero_of_prefix_empty id gen G pub reg args pin ext u ticks burst clock B.start
    B.trace B.out B.memory B.boot B.stable B.positive rfl rfl rfl rfl empty

/-- On a jointly reachable exterior the same startup determines the bounded
value of the physically certified team. -/
theorem BootedPinStart.team_value (limit burst : ℕ) (small : B.used ≤ limit)
    (cap : TeamScales.width n (1/2) ≤ burst)
    (C : PositiveContinuation id gen n (pub u) mac B.start.bank B.memory B.pins B.used limit) :
    let team := C.team burst cap B.frameFit
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) ext u =
      boundedValue (signedBody id) team.pub (install gen n team.routines) team.bank team.memory
        (team.limit-team.used) team.burst (n^25) :=
  positiveMasked_at_boot id gen G pub reg args pin ext u limit burst cap B.trace B.out B.memory
    B.boot B.stable B.positive B.tagged small B.frameFit B.pins C

variable (gen G pub reg args pin ext u)

/-- Construct the actual pre-call state from the executed packet boot. Reads
the mode bit from its copied word and preserves the same returned registers,
memory, and authentic pin guesses for subsequent history decoding. -/
theorem bootedPinStart_of_header {packet : ReferencePacket w d} {offset : ℕ} (tail : List Bool)
    (ready : (ad).Fitted G u packet (pub u) offset) (loops : LoopFits w loc)
    (tag : modeTag (w := w) G args pin ext u ≠ 0) (trace : List (TeamRAM.Event w))
    (out : Bank w) (mem : Memory w)
    (run : Runs (pub u) mac bootHeader (reg u) (processorMemory F w) trace out mem)
    (paid : traceCost trace ≤ jointBudget (ad).advice.count w+(f).readTicks)
    (header : BootHeaderState F f (ad).advice packet (pub u) (true::tail) out mem) :
    ∃ B : BootedPinStart gen G pub reg args pin ext u,
      B.used ≤ jointBudget (ad).advice.count w+(f).readTicks+2 ∧
      B.trace=trace ∧ B.out=out ∧ B.memory=mem := by
  have front := ready.physical.frame
  have endAddr := ready.physical.out
  change (pub u 0).val+31 ≤ (args u).dst at front
  change (args u).dst+(args u).header < 2^w at endAddr
  have regFit : readings (pub u) 0+24 < 2^w := by change (pub u 0).val+24 < 2^w; omega
  have one : 1 < 2^w := by change (pub u 0).val+24 < 2^w at regFit; omega
  have bit := header.header ⟨0,by simp⟩
  change mem ((f).dst+0) = DiagonalResidueRAM.word w 1 at bit
  have positive : (mem (f).dst).val ≠ 0 := by
    rw [Nat.add_zero] at bit
    rw [bit]
    change 1 % 2^w ≠ 0
    rw [Nat.mod_eq_of_lt one]
    decide
  obtain ⟨stride,count,width,_⟩ := ready.pinRoom
  obtain ⟨pins,outputs⟩ := preparePins_exact loc (pub u) (install gen n mac) mem (Function.update out 10 (mem (f).dst))
    header.frame.pins regFit (show 0 < (loc).teams by change 0 < R+1; omega) stride count width loops
  exact ⟨⟨trace,out,mem,run,header.registers,positive,tag,by change (pub u 0).val+24 < 2^w at regFit; omega,
    pins,outputs⟩,Nat.add_le_add_right paid 2,rfl,rfl,rfl⟩

end Boot

section Installed

variable {dim box lanes selectors symbols R r w d link n ec a : ℕ}

/-- Run the actual startup for a shared positive header on the complete
physical exterior. The remaining link bits are unrestricted. Both the
pre-call pin state and the typed packet refer to this same native trace. -/
theorem bootedPinStart_of_common (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (ext : Exterior R r link → Bool) (u : Fin (R+1))
    (tail : List Bool) (length : (true::tail).length=L.header)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length) :
    let P := (withStartup (signedBody id)).program
    let G := wiringWith physical P (data.withPacket packet) d link n ec fit
    let ad := args u
    let f := G.transferFrame u ad.header ad.dst
    let loc := G.pinLayout u ad.ibase ad.hbase ad.starbase
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let pub := data.publicWords
    ad.header=L.header → ad.Fitted G u (packet u) (pub u) (adviceOffsetWith physical r 32 64 w n) →
    LoopFits w loc → modeTag (w := w) G args pin ext u ≠ 0 →
    (pub u 0).val+112 ≤ ad.dst →
    (ad.advice.dst+(packet u).bits.length ≤ ad.dst ∨ ad.dst+ad.header ≤ ad.advice.dst) →
    ∃ B : BootedPinStart gen G pub data.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (packet u) (pub u) (true::tail) B.out B.memory := by
  intro P G ad f loc F pub size ready loops tag frameBefore apart
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  obtain ⟨es,z,mz,run,cost,_,post⟩ := packet_header_runCommonWith physical P data packet link n ec fit u pin
    L (true::tail) length ext common ad.ibase ad.hbase ad.starbase ad.dst (pub u) mac (data.registers u) ad.advice
    (size ▸ ready.operands) (size ▸ ready.physical) (size ▸ ready.gather) ready.extended ready.literalOffset
    ready.packet ready.reference frameBefore (size ▸ apart)
  rw [←size] at cost post
  obtain ⟨B,paid,_,hout,hmem⟩ := bootedPinStart_of_header gen G pub data.registers args pin ext u tail
    ready loops tag es z mz run cost post
  exact ⟨B,paid,hout ▸ hmem ▸ post⟩

end Installed

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReturnInputs
section
/-! # The retained input of a returned geometry computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction

/-- Change proven-equal machine inputs without transporting the event list,
final bank or final memory. -/
def Returns.changeInputs {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (publicWords : p=q) (macros : a=b) (registers : s=t) (memory : m=n) :
    Returns c q b t n :=
  ⟨ret.val,by subst q b t n; exact ret.property⟩

/-- The observations used by every later call are the very original ones. -/
theorem Returns.changeInputs_val {w : ℕ} {c : Code} {p q : Arg → Word w} {a b : TeamOpcode.Macros w 8}
    {s t : Bank w} {m n : Memory w} (ret : Returns c p a s m)
    (pub : p=q) (mac : a=b) (bank : s=t) (ram : m=n) :
    (ret.changeInputs pub mac bank ram).val=ret.val := rfl

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM RoutingISA.Evaluator RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type}
    {G H : Wiring R r t d link inner n Edge} (u : Fin (R+1))
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool)

/-- A team’s substituted pin width only uses its index and the fixed pin count. -/
theorem Wiring.pinLayout_guessWidth_at (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    (G.pinLayout u i₀ h₀ s₀).guessWidth=(H.pinLayout u i₁ h₁ s₁).guessWidth := rfl

/-- The literal, exterior and supplied pin bits form the initial memory.
The three later scratch addresses may be chosen independently on both sides. -/
theorem Wiring.processorMemory_at (same : G=H) (i₀ h₀ s₀ i₁ h₁ s₁ : ℕ) :
    let fields := G.processorFields u pin ext i₀ h₀ s₀
    RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header) =
      processorMemory (H.processorFields u pin ext i₁ h₁ s₁) w := by
  subst H
  rfl

end TeamContraction

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The installed evaluator uses the same native routines at the raw startup
and at the pin continuation, independently of the chosen boot witness. -/
theorem BootedPinStart.installed_routines_at {R r t d link inner n w : ℕ} {Edge : Type}
    {gen : Fragment IO} {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u) :
    install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) =
      install gen n B.start.routines := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedPinLibrary
section
/-! # The installed library of a returned native pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)} (B : BootedPinStart gen G pub reg args pin ext u)

/-- The installed instruction routines are fixed before any guesses are read. -/
theorem BootedPinStart.start_routines :
    B.start.routines = TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n) := rfl

/-- Identify the installed library by its routines without expanding the instructions. -/
theorem BootedPinStart.installed_routines :
    install gen n B.start.routines = install gen n (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) :=
  B.installed_routines_at.symm

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedRawPin
section
/-! # The raw substituted row at all the booted signed pin returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open RoutingISA RoutingISA.Pins RoutingISA.Evaluator VPVNP.BurstRAM CellMacro.Generator ProcessorSlots
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ib hb sb : Fin (R+1) → ℕ)

/-- A raw row is guessed by the lead team. The others have an empty local
guess and physically write zero on their entire inactive substitution array. -/
theorem Wiring.substitution_jointGuess (raw : Fin d → Bool) (u : Fin (R+1)) (m : Memory w) :
    let L := G.pinLayout u (ib u) (hb u) (sb u)
    SubstitutionAt L (extendGuess ((G.jointGuess ib hb sb).symm raw u)) m ↔
      SubstitutionAt L (extendGuess raw) m := by
  intro L
  by_cases lead : u=0
  · subst u
    rfl
  · have inactive (i : ℕ) : ¬ L.active i := fun h => lead (Fin.ext h.1)
    simp only [SubstitutionAt,ite_eq_right (inactive _)]

variable {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin d → Bool} {ext : Exterior R r link → Bool}
    (B : ∀ u, BootedPinStart gen G pub reg args col ext u)

local notation3 (prettyPrint := false) "sub" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "live" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "ref" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "layout" => fun u => G.pinLayout u ((args u).ibase) ((args u).hbase) ((args u).starbase)
local notation3 (prettyPrint := false) "digits" => (G.jointGuess sub live ref).symm

/-- The original raw row of (11.2) is physically present at the exact pin
returns in the joint exterior prefix decomposition. The calling column is
independent of these substituted row bits. -/
theorem ProcessorSlots.BootedPinStart.raw_substitution (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) :
    SubstitutionAt (layout u) (extendGuess raw) ((B u).pins (digits raw u)).val.2.2 := by
  apply (G.substitution_jointGuess sub live ref raw u _).mp
  rw [((B u).outputs (digits raw u)).2.2.2.2]
  intro i hi
  exact preparedMemory_substitute (layout u) _ _ apart le_rfl hi

/-- The immutable raw row survives the actual geometry return at every booted
team when its scratch region starts after the two pin arrays. -/
theorem ProcessorSlots.BootedPinStart.raw_geometry (raw : Fin d → Bool) (u : Fin (R+1))
    (apart : Separated (layout u)) {fresh dest clock o : ℕ} {outputs : Fin o → ℕ}
    {trace : List (TeamRAM.Event w)} {last : Bank w} {mem : Memory w} :
    let chosen := (B u).pins (digits raw u)
    PackedHistoryCircuit.GeometryReturn (pub u) (RoutingISA.CompactMachine.install gen n (B u).start.routines)
      chosen.val.2.1 chosen.val.2.2 fresh dest clock outputs trace last mem →
    (layout u).ibase+(layout u).count ≤ fresh → SubstitutionAt (layout u) (extendGuess raw) mem := by
  intro chosen returned upper
  exact Diagonal.ExternalSew.substitution_geometry (BootedPinStart.raw_substitution G B raw u apart) returned upper

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalParsedProfileReturn
section
/-! # Geometry returns forced by a jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r link : ℕ} {L : WireLayout (R+1) r link} {hdr : List Bool}

/-- All copied broadcast bits equal the parsed header on this exterior, for
arbitrary relay and payload wires. -/
theorem HeaderExterior.broadcast_eq (ext : HeaderExterior L hdr) (len : hdr.length = L.header) (b : Block (R+1)) :
    (L.exteriorEquiv ext.val).broadcast b = headerBits hdr len := by
  funext j
  have whole := ext.property b
  change List.ofFn ((L.exteriorEquiv ext.val).broadcast b) = hdr at whole
  have entry := List.getElem_of_eq (i := j.val) whole (by simp)
  simpa only [List.getElem_ofFn, headerBits] using entry

namespace ProcessorSlots
open RoutingISA.CompactMachine PackedHistoryCircuit

variable {t d inner n w axes box lanes selectors symbols : ℕ} {Edge : Type}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub reg args pin ext u)

/-- The genuine pin and preparation at this booted team contain a returning
execution of the installed guarded geometry, starting at its actual time-zero RAM. -/
theorem BootedPinStart.profileOfPrefix (p : B.start.Prefix id) :
    let ad := args u
    let fields := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let native := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
    Nonempty (Returns (withStartup pinGeometry) (pub u) native (reg u) (processorMemory fields w)) := by
  intro ad fields native
  have run : Runs (pub u) (install gen n native) bootHeader (reg u) (processorMemory fields w)
      B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  have geometry := profile_from_preparation (G.transferFrame u ad.header ad.dst) run B.stable B.positive
    B.pins p.1 p.2
  rw [←siteLibrary_installed gen n] at geometry
  exact geometry

end ProcessorSlots
end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedPublicationReturn
section
/-! # The geometry and directory prefix tested by signed declaration guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing CellMacro.Generator BorderVNP.Cube JointHeader


variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub mac bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Publish the authenticated geometry at the actual start of a recorded
preparation. The resulting prefix has empty choice stream, even if the
unchecked declaration or later report will be rejected. -/
theorem pinnedPublicationRun {dim bits : ℕ} (v : Fin k → Bool)
    (p : Returns (beforeRoute epochPlacement (scheduleGroups dim bits)) pub mac (pins v).val.2.1 (pins v).val.2.2)
    {publication : List (TeamRAM.Event w)} {dest : Bank w} {memory : Memory w}
    (publish : Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 publication dest memory) :
    ∃ es, Runs pub mac (.seq epochPlacement Directory.ISA.program)
      (pins v).val.2.1 (pins v).val.2.2 es dest memory ∧ es.flatMap TeamRAM.Event.choices=[] := by
  obtain ⟨z,m,gs,_,_,geometry,_⟩ := Runs.seq_iff.mp ((before_iff dim bits).mp p.property)
  obtain ⟨state,none,_⟩ := profile_at_pin_return f boot stable positive pins pinChoices profile readChoices v
    ⟨(gs,z,m),geometry⟩
  obtain ⟨z',m',es,ds,eq,slot,directory⟩ := Runs.seq_iff.mp publish
  change (profile v).val.2 = (z,m) at state
  rw [state] at slot
  refine ⟨(gs++es)++ds,(geometry.seq slot).seq directory,?_⟩
  have silent : publication.flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr (fun a ha => (publish.unsigned_events (by decide) a ha).1)
  simpa only [eq, List.flatMap_append, none, List.nil_append] using silent

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBroadcastGuards
section
/-! # Raw declaration checks on a signed pre-call path at its published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

include P room boot stable positive pinChoices readChoices in
/-- A complete pinned native preparation on an arbitrary raw cube broadcast
passes the physical range, minimum and load checks at its actual published
slotted writer, even if the remaining private tests fail. -/
theorem prepared_raw_guards (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v)
    {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ j < ar.publicBase, readings selected j=readings published j) ∧
      capacities (weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings selected)) := by
  let stages := (visitsEquiv table pub mac (pinRun v).val.2.1 (pinRun v).val.2.2).symm prep
  obtain ⟨_,run,silent⟩ := pinnedPublicationRun f boot stable positive pinRun pinChoices profile readChoices v
    stages.profile directory
  exact raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room run silent stages.profile

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointBootedSupport
section
/-! # The signed processor on the actual jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))

/-- At every positive shared exterior the header observed on the fixed physical
block starts with the evaluation bit. Every other block supplies these same
digits, including on exteriors which later fail a route or directory check. -/
theorem positive_common_boot_header (hw : 0 < w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (ext : Exterior R r link → Bool) (positive : PositiveExterior G args pin w ext) :
    ∃ tail : List Bool, observed L ext fixed=true::tail ∧
      ∃ length : (true::tail).length=L.header,
        ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length := by
  obtain ⟨equal,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (positive u).2) (positive 0).1 fixed
  cases shape : observed L ext fixed with
  | nil => simp [shape] at tag
  | cons v tail =>
    have on : v=true := Option.some.inj (show some v=some true by simpa only [shape,List.head?_cons] using tag)
    subst v
    have length := (congrArg List.length shape).symm.trans (observed_length ..)
    refine ⟨tail,rfl,length,fun b => (equal b).trans ?_⟩
    have digits := observed_bits L ext fixed
    let get := fun s : {l : List Bool // l.length=L.header} => headerBits s.val s.property
    exact digits.symm.trans (congrArg get (Subtype.ext shape : (⟨_,observed_length L ext fixed⟩ : {l : List Bool // l.length=L.header}) = ⟨_,length⟩))

section Installed

variable {dim box lanes selectors symbols a ec : ℕ}

/-- Execute and retain the true boot and pin dictionary on every startup-admitted
exterior, before deciding whether all teams can reach the private call. The stored
header is exactly the original block's observed bits, with no canonicality
requirement on any payload or unused link position. -/
theorem exists_joint_booted_starts (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0 < w) :
    let G := wiringWith physical (withStartup (signedBody id)).program (data.withPacket packet) d link n ec fit
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).header=L.header) →
    (∀ u, (args u).Fitted G u (packet u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, LoopFits w (loc u)) → (∀ u, (data.publicWords u 0).val+112 ≤ (args u).dst) →
    (∀ u, (args u).advice.dst+(packet u).bits.length ≤ (args u).dst ∨
      (args u).dst+(args u).header ≤ (args u).advice.dst) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G data.publicWords data.registers args pin x.val u,
      ∀ x u, (B x u).used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
        BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
          (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) (B x u).out (B x u).memory := by
  intro G frame loc size ready loops front apart
  have result (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G data.publicWords data.registers args pin x.val u,
        B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
          BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
            (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) B.out B.memory := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw size
      (fun u => (data.publicWords u 0).val) (fun u => (ready u).physical) x.val x.property
    rw [same]
    exact bootedPinStart_of_common physical id gen data packet fit args pin L x.val u tail length header
      (size u) (ready u) (loops u) (x.property u).1 (front u) (apart u)
  exact ⟨fun x u => (result x u).choose,fun x u => (result x u).choose_spec⟩

end Installed

namespace BootedPinStart

variable {dim box lanes selectors symbols : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- The real positive masked contribution of a shared input vanishes when
even one team cannot complete its pre-call preparation. -/
theorem product_zero (limit burst clock : ℕ) (ext : Exterior R r link → Bool)
    (agrees : PositiveExterior G args pin w ext)
    (outside : ¬ PinStart.preCallSupport (fun x u => (B x u).start) id ext) :
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst clock ext u)=0 := by
  apply PinStart.product_zero_off_support (fun x u => (B x u).start) ext agrees outside
  exact fun u h => (B ⟨ext,agrees⟩ u).zero_of_empty id limit burst clock h

local notation "active" => PinStart.preCallSupport (fun x u => BootedPinStart.start (B x u)) id
local notation "X" => {ext // PositiveExterior G args pin w ext ∧ active ext}

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) (u : Fin (R+1)),
      let boot := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n))
        boot.start.bank boot.memory boot.pins boot.used limit)

/-- Use the calibrated continuation only after the tuple of physical prefixes
establishes joint reachability. All earlier pin states and traces are retained. -/
noncomputable def supportedTeam (x : X) (u : Fin (R+1)) : PositiveTeam id gen n w :=
  (next x u).team burst cap (B ⟨x.val,x.property.1⟩ u).frameFit

/-- The supported team has the original booted registers, memory and pin dictionary. -/
theorem supportedTeam_start (x : X) (u : Fin (R+1)) :
    (supportedTeam id B limit burst cap next x u).start = (B ⟨x.val,x.property.1⟩ u).start := rfl

/-- The true signed positive branch, with its exact remaining clock after
bootstrap, on each shared exterior used by the private decoder. -/
theorem supportedTeam_value (paid : ∀ x u, (B x u).used ≤ limit) (x : X) (u : Fin (R+1)) :
    let T := supportedTeam id B limit burst cap next x u
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory
        (T.limit-T.used) T.burst (n^25) :=
  (B ⟨x.val,x.property.1⟩ u).team_value id limit burst (paid _ u) cap (next x u)

end BootedPinStart
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0079
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTape
section
/-! # The wired polynomial row on the histories of the physical bit-frame machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance batchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

/-- Original routed box table on the actual initial state, chosen before
the input program's private literal values are installed. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.val.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The physical sewn layout on this particular public computation history.
It retains the actual cable-row ordering and saved frame data. -/
noncomputable abbrev network (q : (packHistory bottom M.epoch T).Index) :=
  enrichedSewnLayout (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed q

/-- All true private parameters, unary uses and gadget positions read on
the public state's actual sewn network. -/
noncomputable def tags (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    Tracked (Port (EnrichedOuter.fan S) (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network p fit position free count M bottom installed q) :=
  enrichedSewnTerm (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos (base p fit W position bottom installed) hg q z

/-- The full sum over the compiler's enriched histories, including every
field assignment and both copies of the original private cable coordinates. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) pin z) :
    substituted E k s (SewnTape.wiring p fit free pins).slot pin = ∑ q : (packHistory bottom M.epoch T).Index,
      ∑ z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position,
        ((tags p fit W position free count M bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_groups count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_enriched_sewn (SewnTape.wiring p fit free pins)
    axes gridDepth order position count M bottom installed y hy pos (base p fit W position bottom installed)
    values lookup hg pin bank delivered))
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro ext _
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNumberedEnrichedTape
section
/-! # Numbered formal row on the actual public bit-frame execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance numberedBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type} [Fintype Gadget]
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (encode : Pin → Fin pins → Bool)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- Each physical path has one public geometry history, one original private
route assignment per batch copy, then one passing packed cube assignment.
The public rows retain their actual per-branch sparse names and saved bits. -/
noncomputable abbrev assignedPath (i : Pin) :=
  Assigned.Path (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos i

/-- All scalar positions, including selected zero positions, and all real
parameter occurrences on this assignment, in the reader's native order. -/
noncomputable def assigned (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (i : Pin) (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i) :=
  Assigned.numbered (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg)
    (fun i _ => bank i) cubePos ord (SewnTape.teamNumber _ T copies R count) i v

/-- Equation (11.2) on the original wired parse table. The same named
fine verifier is used on every substituted pin, on all subsequent choices
of literal tails and at every finite scalar specialization. -/
theorem numbered_expansion (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (cube : ValidTables (values ∘ cubePos)) (i : Pin)
    (delivered : ∀ z, let a := freeLane hg (gridRoom (SewnTape.wiring p fit free pins) Fintype.card_pos) z
      bank i a.1 a.2 = freeBits (SewnTape.wiring p fit free pins) (encode i) z) :
    numberedSubstituted E k s ord (SewnTape.wiring p fit free pins).slot (encode i) =
      ∑ v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i,
        monomial (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents
          ((assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).coefficient values) :=
by
  have row := Assigned.numbered_row (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos
    ord (SewnTape.teamNumber _ T copies R count) (SewnTape.wiring p fit free pins).slot encode values cube i
  have sewn := substituted_eq p fit W position free count M bottom installed y hy pos hg
    values lookup (encode i) (bank i) delivered
  refine Eq.trans ?_ (Eq.trans (row (sewn.trans ?_)) ?_)
  · unfold numberedSubstituted
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
    intro q _
    exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl
  · exact Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _)) fun _ _ => rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedSiteWiring
section
/-! # The true processor literal used by the enriched parse network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP

variable {pc reg operands routines R r w a : ℕ}

/-- The original literal field after the two compact cut lengths. It contains
the startup row's actual address, sorter block size, program-specific registers,
public operands, packet advice and all remaining literal bits. -/
def SiteData.enrichedFree (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (n ec link : ℕ) :
    Fin (R+1) → Fin r → Fin (setupWidth (w+1) n+(prefixCapacity r operands reg w n+1+a)) → Bool :=
  fun u j => entryTail (w+1) n
    (j.val*entryStride physical (w+1) n (prefixCapacity r operands reg w n+1+a) R link)
    (2^ec) (data.siteBits P n ec u j)

/-- The native RAM's sorter and the enriched private verifier use identical
wiring with these tails, for every packet placement and every later pin. -/
theorem wiringWith_enriched (data : SiteData R r reg operands w a) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc reg operands routines) (k pins link ec : ℕ)
    (fit : fitsWith physical reg operands r w a R link (k+1) ec) :
    wiringWith physical P data pins link (k+1) ec fit =
      Diagonal.CellEntries.SewnTape.wiring (regs := reg) (w := w) (ec := ec) (width := w+1)
        physical fit (data.enrichedFree physical P (k+1) ec link) pins := rfl

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedPacketGeometry
section
/-! # The sewn packet geometry precedes the literal tails of its actual wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 6000 in
/-- The packet placement and all retained row coordinates depend only on the
fixed tape dimensions. Every later literal array uses that same sewn network. -/
theorem network_prewired (q : (packHistory bottom M.epoch T).Index) :
    network (pins:=pins) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width)
      (axes:=axes) (gridDepth:=gridDepth) p fit position free count M bottom installed q =
      enrichedSewnLayout (tapeTemplate (R:=R) (r:=r) (regs:=regs) (w:=rw) (e:=ec) (width:=width)
        (k:=k) (a:=a) (link:=link) p fit pins) axes gridDepth order position count M bottom installed q := rfl

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedNativeRows
section
/-! # True native subtotal columns of each fully assigned enriched history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance nativeRowBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))


open BorderVNP.Cube.Physical ParseTable
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

variable {U : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (scalar : Gadget ≃ Fin U) (i : Pin)
    (v : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)

/-- Subtotals emitted by the current owner of each packed site and packet
vertex, with the grammar and dense scalar IDs used by the actual reader. -/
noncomputable def nativeRow :=
  Assigned.nativeRow (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Original batch-indexed term, with its scalar columns numbered by the
same dense table directory the packet lookup uses. -/
noncomputable abbrev nativeTally :=
  (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).numberScalars scalar

/-- Exact identity on the original use bits and true lookup multiplicities. -/
theorem nativePathTally_eq :
    Assigned.nativePathTally (network p fit position free count M bottom installed) packet
      (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
      (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v =
    nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v :=
  Assigned.nativeTally_eq (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v

/-- Summing all current physical owners recovers the numbered columns of
the true fully assigned term (11.2). -/
theorem sum_nativeRow (j : Fin (Branch.pairedTableParameters (k+1) s + U)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t j) =
    ∑ t, DiagonalTallyRAM.tallyRow
      (nativeTally p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v) t j :=
  Assigned.nativeRow_sum (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) scalar i v j

/-- The present physical owners' contributions to an original grammar
parameter sum to that parameter's true formal exponent. -/
theorem sum_native_parameter (j : Fin (Branch.pairedTableParameters (k+1) s)) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.castAdd U j)) =
    (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).exponents j :=
  (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v
    (Fin.castAdd U j)).trans (DiagonalTallyRAM.tallyRow_parameter _ j)

/-- The scalar's total count includes every genuine use in a cell or a cube
packet, in the dense native position of the original scalar. -/
theorem sum_native_scalar (g : Gadget) :
    (∑ t, nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v t
      (Fin.natAdd (Branch.pairedTableParameters (k+1) s) (scalar g))) =
    ∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i v).counts t g := by
  refine (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i v _).trans
    ((DiagonalTallyRAM.tallyRow_gadget _ (scalar g)).trans ?_)
  simp only [nativeTally,Tally.numberScalars,Equiv.symm_apply_apply]

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedAssignedBounds
section
/-! # Real parameter and scalar counts on the public program's own assigned paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 850000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance payloadBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

/-- On the original wired parse network every hidden fine assignment has zero
scalar occurrences. Subdivision, the selected sorted stages, their saved
public records and exterior sewing preserve the true expanded payload bound. -/
theorem tags_payload (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position) :
    PayloadBound (tags p fit W position free count M bottom installed y hy pos hg q z).tags
      (M.historyFields bottom fields T q).payload := by
  let seed := base (Gadget := Gadget) p fit W position bottom installed
  have leaf : ∀ z, PayloadBound (seed z).tags fields.payload := by
    intro leaf v zz x g
    have hz := Tracked.cast_no_gadgets (W.bundle (Gadget := Gadget) position copies leaf) installed.symm
      (W.bundle_no_gadgets (Gadget := Gadget) position leaf) v zz x
    change (counters (((W.bundle (Gadget := Gadget) position copies leaf).castLayout installed.symm).tags v zz x)).2 g ≤ _
    rw [hz]
    exact Nat.zero_le _
  exact enrichedSewn_payloadBound (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom
    installed y hy pos seed hg q z (M.historyFields bottom fields T q).payload
    (EnrichedOuterReplay.terminal_payloadBound M y hy pos bottom seed fields leaf q z)

/-- Exact numerical certificate for the scalar coordinates of a numbered
path in (11.2), on the evaluator's own physical profile and packed cube. -/
theorem assigned_counts_bound (fields : Epoch.Round.RecordData bottom.val.pack.layout)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (g : Gadget) :
    (∑ t, (assigned p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord i u).counts t g) ≤
      (∑ v, (M.historyFields bottom fields T u.1).payload v) +
        Fintype.card (Packet cn cd (packet u.1).blocks × Vertex (cn+1)) :=
  Assigned.numbered_counts_le (network p fit position free count M bottom installed) packet
    (tags p fit W position free count M bottom installed y hy pos hg) (fun i _ => bank i) cubePos ord
    (SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count) (fun q => (M.historyFields bottom fields T q).payload)
    (tags_payload p fit W position free count M bottom installed y hy pos hg fields) i u g

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportBatchFiber
section
/-! # The ordered batch of checked reports and genuine private auxiliary tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

/-- Data fixed before an owned cell guesses its counts and source uses. -/
structure AssignedCell (l : ReportLayout) where
  /-- The per-cell report whose tape is filled with the guessed bits. -/
  report : ReportCell l
  /-- The directory before the bundle-use records are appended. -/
  initial : Directory
  /-- Number of private Boolean wires assigned by this cell. -/
  privateWires : ℕ
  /-- The values on those private wires. -/
  assignment : Fin privateWires → Bool
  /-- Boundary bits following the private assignment. -/
  boundary : List Bool
  /-- The ordered bundles whose uses are recorded in the report. -/
  bundles : List Bundle
  /-- Observed guard outcomes and their optional indices, in order. -/
  observations : List (Bool × Option ℕ)

variable {l : ReportLayout}

/-- Concatenate the private assignment and the boundary bits. -/
def AssignedCell.pre (s : AssignedCell l) := List.ofFn s.assignment ++ s.boundary

/-- Append bundle-use records after the private, boundary and count fields. -/
def AssignedCell.augmented (s : AssignedCell l) := appendRows s.initial
  (supplements (s.privateWires+s.boundary.length+l.gadgets*l.countWidth) s.bundles)

/-- The canonical report tail determined by the observations and bundle uses. -/
noncomputable def AssignedCell.spelling (s : AssignedCell l) :=
  canonicalTail s.observations l.gadgets l.countWidth s.pre s.bundles

/-- Local data of a genuine passing assignment, stated entirely in terms
of the stored source, true count range, and the actual typed clock. -/
structure AssignedCell.Passing (s : AssignedCell l) (w order : ℕ) : Prop where
  positiveWord : 0 < w
  unsigned : s.initial.SignFree
  layout : s.initial.reportedCounts=countFields (s.privateWires+s.boundary.length) l.gadgets l.countWidth
  seen : ∀ t, s.initial.guardedObservations (lookup (s.pre++t))=some s.observations
  core : ∀ b ∈ s.bundles, b.CorePass s.pre
  uses : (s.report.bundles.map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  range : ∀ i ∈ s.observations.filterMap Prod.snd, i < l.gadgets
  fit : ∀ i : Fin l.gadgets, (s.observations.filterMap Prod.snd).count i.val < 2^l.countWidth
  widths : s.initial.ProfileWidths
  clock : ∀ x : Fin s.report.tailWidth → Bool,
    Copied.FitsClock s.augmented w order s.privateWires (s.boundary++List.ofFn x)

theorem AssignedCell.spelling_length {s : AssignedCell l} {w order : ℕ} (h : s.Passing w order) :
    s.spelling.length=s.report.tailWidth := by
  simp only [spelling,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,h.uses]

/-- The copied evaluator accepts this report on the augmented directory with the specified return. -/
def AssignedCell.Returns (s : AssignedCell l) (w order : ℕ) (r : ReportCell l) (ret : List Bool × Bool) : Prop :=
  Copied.Accepted s.augmented w order s.assignment (s.boundary++r.bits) ret.1 ret.2

/-- Classification at the arbitrary physical cursor of this cell in its
team's raw report choice stream. -/
theorem AssignedCell.native (s : AssignedCell l) (w order : ℕ) (h : s.Passing w order) :
    ∃ u : List Bool, ∀ (a : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool),
      s.Returns w order (s.report.withTape a p) ret ↔
      (s.report.withTape a p).bits=s.spelling ∧ ret=(u,false) := by
  obtain ⟨u,hu⟩ := fixed_native_cell s.report s.initial s.assignment s.boundary s.bundles s.observations
    h.unsigned h.layout h.seen h.core h.uses h.range h.fit h.positiveWord h.widths h.clock
  refine ⟨u,fun a p ret => ?_⟩
  rw [Returns,ReportCell.withTape_bits]
  rcases ret with ⟨t,sg⟩
  exact (hu (fun i => a (p+i.val)) t sg).trans (by simp only [Prod.mk.injEq]; rfl)

/-- Per-cell native tape and sign in exactly the order of the report batch. -/
def BatchReturns (w order : ℕ) : List (AssignedCell l) → List (ReportCell l) → List (List Bool × Bool) → Prop
  | [],[],[] => True
  | s::ss,r::rs,t::ts => s.Returns w order r t ∧ BatchReturns w order ss rs ts
  | _,_,_ => False

/-- All successful native cells in a team force exactly one raw report byte
string and exactly one residual tape per cell. Conversely these prescribed
choices return, with positive sign at every cell. -/
theorem batch_native (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    ∃ aux : List (List Bool), ∀ (a : ℕ → Bool) (p : ℕ) (returns : List (List Bool × Bool)),
      let rows := tapeCells a p (ss.map AssignedCell.report)
      BatchReturns w order ss rows returns ↔
        reportBits rows = ss.flatMap AssignedCell.spelling ∧ returns=aux.map (fun u => (u,false)) := by
  induction ss with
  | nil =>
    refine ⟨[],fun a p returns => ?_⟩
    cases returns <;> simp [tapeCells,BatchReturns,reportBits]
  | cons s ss ih =>
    obtain ⟨u,hu⟩ := s.native w order (ok s List.mem_cons_self)
    obtain ⟨us,hus⟩ := ih (fun s h => ok s (.tail _ h))
    refine ⟨u::us,fun a p returns => ?_⟩
    cases returns with
    | nil => simp [tapeCells,BatchReturns]
    | cons t ts =>
      simp only [List.map_cons,tapeCells,BatchReturns,hu,hus,reportBits,List.flatMap_cons,List.cons.injEq]
      have len : (s.report.withTape a p).bits.length = s.spelling.length := by
        rw [ReportCell.bits_length,ReportCell.withTape_tailWidth,s.spelling_length (ok s List.mem_cons_self)]
      constructor
      · rintro ⟨⟨hr,ht⟩,hs,hts⟩
        exact ⟨congrArg₂ List.append hr hs,ht,hts⟩
      · rintro ⟨eqn,ht,hts⟩
        obtain ⟨hr,hs⟩ := List.append_inj eqn len
        exact ⟨⟨hr,ht⟩,hs,hts⟩

/-- The canonical batch word always has the exact length of the report
arena. This lets a real native choice tape realize it, including an empty
batch, empty gadget fields and zero-use sites. -/
theorem batch_spelling_length (w order : ℕ) (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss, s.Passing w order) :
    (ss.flatMap AssignedCell.spelling).length=(reportBits (ss.map AssignedCell.report)).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.map_cons,reportBits,List.length_append,ReportCell.bits_length]
    exact congrArg₂ Nat.add (s.spelling_length (ok s List.mem_cons_self)) (ih (fun v hv => ok v (.tail _ hv)))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportFiber
section
/-! # The genuine all-team report preparation fiber for fixed passing cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM CellSparse
open scoped Classical

/-- The actual returning report prefix and the residual native cell choices.
The full native memory and registers are included in the uniqueness claim. -/
structure PreparedReturn (w : ℕ) where
  /-- Chronological events of the native report-preparation run. -/
  events : List (TeamRAM.Event w)
  /-- Register bank when report preparation returns. -/
  registers : Bank w
  /-- Memory when report preparation returns. -/
  memory : Memory w
  /-- Residual choice tape and sign bit of each private cell call, in report order. -/
  cells : List (List Bool × Bool)

/-- Inputs and source arena bounds at the report-guessing instruction. -/
structure ReportSetup {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (m : Memory w) (q : ReportCursor)
    (description : ℕ) (ss : List (AssignedCell l)) : Prop where
  framePointer : (pub 0).val=l.frame
  priorZero : q.prior=0
  seeded : l.seed q ss.length (readings m)
  frameRoom : l.frame+95<2^w
  controlRoom : l.control+27<2^w
  headersRoom : l.headers+6*ss.length<2^w
  rawRoom : l.fieldWidth+l.bodyCap<2^w
  arena : ∀ a : ℕ → Bool, cellInputs w description (tapeCells a 0 (ss.map AssignedCell.report)) q l.headers (readings m)

/-- Successful native report producer and successful fixed-payload cell
returns, using the original event choice stream at the actual site cursor. -/
def PreparedReturn.Passing {l : ReportLayout} {w : ℕ} (p : PreparedReturn w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (order : ℕ) (ss : List (AssignedCell l)) : Prop :=
  Runs pub mac prepareCellReports s m p.events p.registers p.memory ∧
    BatchReturns w order ss (tapeCells (lookup (p.events.flatMap TeamRAM.Event.choices)) 0
      (ss.map AssignedCell.report)) p.cells

private theorem slice_read (xs : List Bool) {n : ℕ} (hn : xs.length=n) : reportSlice (lookup xs) 0 n=xs := by
  subst n
  apply List.ext_getElem
  · simp [reportSlice]
  · intro i hi hi'
    simp [reportSlice,lookup,List.head?_drop]

/-- A fixed passing set of private/core assignments has one report preparation
history, one resulting memory, and one positive native auxiliary tape at each
cell. Every native return is covered by the actual decoder before applying
the private acceptance conditions. -/
theorem prepare_checked_image {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (let rows := tapeCells (lookup (ss.flatMap AssignedCell.spelling)) 0 (ss.map AssignedCell.report)
       traceCost p.events ≤ prepareSetup.slots+cellTicks rows q+(writeFrame 32 60 61 35).slots ∧
       readings p.memory = Function.update (cellImages rows q (readings m)) (l.frame+35) (cellOperands rows q).length) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  let cs := ss.map AssignedCell.report
  let expected := ss.flatMap AssignedCell.spelling
  let a := lookup expected
  let rows := tapeCells a 0 cs
  have n := batch_spelling_length w order ss ok
  have eb : reportBits rows=expected := (tapeCells_bits a 0 cs).trans (slice_read expected n)
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let choices := aux.map fun u => (u,false)
  obtain ⟨ev,t,mt,run,trace,cost,img⟩ := prepareCellReports_runs pub mac s m l rows q description setup.framePointer setup.priorZero
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
    (by simpa only [rows,cs,tapeCells_length,List.length_map] using setup.headersRoom) setup.rawRoom (setup.arena a)
  have stream := trace.2.1.trans eb
  let p : PreparedReturn w := ⟨ev,t,mt,choices⟩
  have checkedTrace := trace
  rw [eb] at checkedTrace
  refine ⟨p,⟨run,?_⟩,checkedTrace,?_,⟨cost,img⟩,?_⟩
  · change BatchReturns w order ss (tapeCells (lookup (ev.flatMap TeamRAM.Event.choices)) 0 cs) choices
    rw [stream]
    exact (haux a 0 choices).mpr ⟨eb,rfl⟩
  · intro ret hr
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    rfl
  · rintro ⟨ev',t',mt',choices'⟩ ⟨run',pass'⟩
    obtain ⟨b,covered,_,_⟩ := prepareCellReports_cover pub mac s m l cs q description setup.framePointer setup.priorZero
      (by simpa only [cs,List.length_map] using setup.seeded) setup.frameRoom setup.controlRoom
      (by simpa only [cs,List.length_map] using setup.headersRoom) setup.rawRoom setup.arena run'
    let bs := ev'.flatMap TeamRAM.Event.choices
    have bl : bs.length=(reportBits cs).length := by
      have e := covered.2.1.trans (tapeCells_bits b 0 cs)
      simp only [bs,e,reportSlice,List.length_ofFn]
    have actual := (haux (lookup bs) 0 choices').mp pass'
    have be : bs=expected := (slice_read bs bl).symm.trans
      ((tapeCells_bits (lookup bs) 0 cs).symm.trans actual.1)
    obtain ⟨rfl,rfl,rfl⟩ := prepareCellReports_unique run' run (be.trans stream.symm)
    have er : choices'=choices := actual.2
    subst choices'
    rfl

/-- The true producer and every private call determine a unique path over this
fixed passing team assignment. -/
theorem prepare_checked_unique {l : ReportLayout} {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (q : ReportCursor) (description order : ℕ) (ss : List (AssignedCell l))
    (setup : ReportSetup pub m q description ss) (ok : ∀ v ∈ ss, v.Passing w order) :
    ∃ p : PreparedReturn w, p.Passing pub mac s m order ss ∧
      TraceOK p.events (ss.flatMap AssignedCell.spelling) p.events.length ∧
      (∀ ret ∈ p.cells, ret.2=false) ∧
      (∀ p' : PreparedReturn w, p'.Passing pub mac s m order ss → p'=p) := by
  obtain ⟨p,run,trace,sign,_,unique⟩ := prepare_checked_image pub mac s m q description order ss setup ok
  exact ⟨p,run,trace,sign,unique⟩

/-- The whole team product, at a fixed physical routing/payload assignment.
There is exactly one family of returning native report histories and private
residual tapes, with the canonical bits and positive event signs at each team. -/
theorem all_team_checked_reports {Team : Type*} {w : ℕ} (l : Team → ReportLayout)
    (pub : Team → Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (regs : Team → Bank w) (memory : Team → Memory w) (q : Team → ReportCursor)
    (description : Team → ℕ) (order : ℕ) (ss : ∀ t, List (AssignedCell (l t)))
    (setup : ∀ t, ReportSetup (pub t) (memory t) (q t) (description t) (ss t))
    (ok : ∀ t v, v ∈ ss t → v.Passing w order) :
    ∃! paths : Team → PreparedReturn w, ∀ t, (paths t).Passing (pub t) mac (regs t) (memory t) order (ss t) := by
  choose p hp using fun t => prepare_checked_unique (pub t) mac (regs t) (memory t) (q t) (description t) order
    (ss t) (setup t) (ok t)
  exact ⟨p,fun t => (hp t).1,fun paths passing => funext fun t => (hp t).2.2.2 _ (passing t)⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportChoices
section
/-! # Canonical physically received report fields and residual native choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellSparse DiagonalResidueRAM
open scoped Classical

variable {w order : ℕ} {l : ReportLayout} (ss : List (AssignedCell l))
    (ok : ∀ v ∈ ss, v.Passing w order)

/-- All received counts and use flags and all residual private choices at the
fixed original assignments. The erased geometry is the received geometry. -/
abbrev ReportChoice (w order : ℕ) (ss : List (AssignedCell l)) :=
  {v : ReportAssignments (ss.map AssignedCell.report) × List (List Bool × Bool) //
    BatchReturns w order ss v.1.val v.2}

include ok in
/-- There is exactly one passing physically addressed assignment, including
the residual choice tapes of all its cells. Its native report stream consists
of the canonical count and use spellings, with positive signs throughout. -/
theorem reportChoice_unique : ∃ z : ReportChoice w order ss,
    reportBits z.val.1.val=ss.flatMap AssignedCell.spelling ∧
      (∀ t∈z.val.2, t.2=false) ∧ ∀ y : ReportChoice w order ss,y=z := by
  let cs := ss.map AssignedCell.report
  let spell := ss.flatMap AssignedCell.spelling
  have len := batch_spelling_length w order ss ok
  let tape : ReportTape cs := fun i => spell[i.val]'(i.isLt.trans_eq len.symm)
  have spelling : List.ofFn tape=spell := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans len.symm
    · intro j hj _; simp [tape]
  obtain ⟨aux,haux⟩ := batch_native w order ss ok
  let rows := reportAssignmentEquiv cs tape
  let ret := aux.map fun u => (u,false)
  have actual (a : ReportTape cs) (r : List (List Bool × Bool)) :
      BatchReturns w order ss (cellsOfTape cs a) r ↔
      reportBits (cellsOfTape cs a)=spell ∧ r=ret :=
    haux (fun i => if h : i < (reportBits cs).length then a ⟨i,h⟩ else false) 0 r
  have image : reportBits rows.val=spell := (cellsOfTape_bits cs tape).trans spelling
  let z : ReportChoice w order ss := ⟨(rows,ret),(actual tape ret).mpr ⟨image,rfl⟩⟩
  refine ⟨z,image,?_,?_⟩
  · intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rfl
  · intro y
    let b := (reportAssignmentEquiv cs).symm y.val.1
    have rowEq : reportAssignmentEquiv cs b = y.val.1 := Equiv.apply_symm_apply ..
    have rowVal : cellsOfTape cs b = y.val.1.val := congrArg Subtype.val rowEq
    have witnessed := (actual b y.val.2).mp (rowVal ▸ y.property)
    have same : b=tape := List.ofFn_injective ((cellsOfTape_bits cs b).symm.trans (witnessed.1.trans spelling.symm))
    exact Subtype.ext (Prod.ext (rowEq.symm.trans (congrArg (reportAssignmentEquiv cs) same)) witnessed.2)

include ok in
/-- Transport the sole checked report assignment into the actual report-stage
return. The chronological choices and every resulting memory word are retained. -/
theorem reportChoice_native {pub : Arg → Word w} {m : Memory w} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub m (ss.map AssignedCell.report) q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (y : ReportChoice w order ss) :
    let a := assignedReportReturnEquiv seed mac s y.val.1
    TraceOK a.val.1 (ss.flatMap AssignedCell.spelling) a.val.1.length ∧
      readings a.val.2.2=Function.update (cellImages y.val.1.val q (readings m))
        (l.frame+35) (cellOperands y.val.1.val q).length ∧ ∀ t∈y.val.2,t.2=false := by
  obtain ⟨z,bits,sign,unique⟩ := reportChoice_unique ss ok
  rw [unique y]
  obtain ⟨trace,image⟩ := assignedReportReturnEquiv_spec seed mac s z.val.1
  exact ⟨bits ▸ trace,image,sign⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportWeights
section
/-! # Recovering the accepted report choices from unscreened physical cell weights -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout} {w order : ℕ}

/-- Integer weight of the actual guessed private bank and the delivered report
on its original cell. -/
noncomputable def AssignedCell.reportWeight (s : AssignedCell l) (r : ReportCell l) : ℤ :=
  s.augmented.weight (lookup (s.pre++r.bits))

/-- The true sign-free checker is nonzero on an arbitrary stream exactly when
there is a genuine native residual choice for that stream. -/
theorem AssignedCell.nonzero_iff_returns (s : AssignedCell l) (h : s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    s.reportWeight (s.report.withTape a p) ≠ 0 ↔ ∃ t,s.Returns w order (s.report.withTape a p) t := by
  let r := s.report.withTape a p
  obtain ⟨u,result⟩ := s.native w order h
  have len : s.pre.length=s.privateWires+s.boundary.length := by simp [AssignedCell.pre]
  have weight := checked_report_weight r s.initial s.pre s.bundles s.observations h.unsigned (len ▸ h.layout)
    (h.seen r.bits) h.core (by simpa only [r,ReportCell.withTape,tapeBundles_useCount] using h.uses) h.range h.fit
  dsimp only at weight
  rw [len] at weight
  change s.augmented.weight (lookup (s.pre++r.bits)) ≠ 0 ↔ _
  change s.augmented.weight (lookup (s.pre++r.bits)) = (if r.bits=s.spelling then 1 else 0) at weight
  rw [weight]
  by_cases same : r.bits=s.spelling
  · refine ⟨fun _ => ⟨(u,false),(result a p _).mpr ⟨same,rfl⟩⟩,fun _ => ?_⟩
    rw [ite_eq_left same]
    decide
  · constructor
    · intro nonzero
      exact (nonzero (ite_eq_right same)).elim
    · rintro ⟨t,ret⟩
      exact (same ((result a p t).mp ret).1).elim

private theorem tapeRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (a : ℕ → Bool) (p : ℕ) :
    let rows := tapeCells a p (ss.map AssignedCell.report)
    List.Forall₂ (fun s r => s.reportWeight r ≠ 0) ss rows ↔ ∃ ts, BatchReturns w order ss rows ts := by
  induction ss generalizing p with
  | nil => exact ⟨fun _ => ⟨[],trivial⟩,fun _ => .nil⟩
  | cons s ss ih =>
    let r := s.report.withTape a p
    let tail := tapeCells a (p+s.report.tailWidth) (ss.map AssignedCell.report)
    have check := s.nonzero_iff_returns (ok s List.mem_cons_self) a p
    have rest := ih (fun v hv => ok v (.tail s hv)) (p+s.report.tailWidth)
    change List.Forall₂ _ (s::ss) (r::tail) ↔ ∃ ts, BatchReturns w order (s::ss) (r::tail) ts
    constructor
    · intro pair
      obtain ⟨hv,ht⟩ := List.forall₂_cons.mp pair
      obtain ⟨t,rt⟩ := check.mp hv
      obtain ⟨ts,rs⟩ := rest.mp ht
      exact ⟨t::ts,rt,rs⟩
    · rintro ⟨_ | ⟨t,ts⟩,h⟩
      · exact h.elim
      · exact .cons (check.mpr ⟨t,h.1⟩) (rest.mpr ⟨ts,h.2⟩)

/-- An arbitrary physical report assignment has the frozen number of rows. -/
theorem assignedRows_length {ss : List (AssignedCell l)} (r : ReportAssignments (ss.map AssignedCell.report)) :
    r.val.length=ss.length := by
  have same := congrArg List.length r.property
  simpa only [eraseReportBits,tapeCells_length,List.length_map] using same

/-- Unscreened received report fields pass on their owned cell weights if
and only if actual native choices exist for every cell. -/
theorem assignedRows_iff (ss : List (AssignedCell l)) (ok : ∀ s ∈ ss,s.Passing w order)
    (r : ReportAssignments (ss.map AssignedCell.report)) :
    (∀ i : Fin ss.length, (ss.get i).reportWeight (r.val.get (Fin.cast (assignedRows_length r).symm i)) ≠ 0) ↔
      ∃ ts, BatchReturns w order ss r.val ts := by
  let tape := (reportAssignmentEquiv (ss.map AssignedCell.report)).symm r
  have rows : cellsOfTape (ss.map AssignedCell.report) tape = r.val :=
    congrArg Subtype.val ((reportAssignmentEquiv (ss.map AssignedCell.report)).apply_symm_apply r)
  have same := tapeRows_iff ss ok (fun i => if h : i<(reportBits (ss.map AssignedCell.report)).length then tape ⟨i,h⟩ else false) 0
  change List.Forall₂ _ ss (cellsOfTape _ tape) ↔ ∃ ts,BatchReturns w order ss (cellsOfTape _ tape) ts at same
  rw [rows,List.forall₂_iff_get] at same
  constructor
  · intro h
    exact same.mp ⟨(assignedRows_length r).symm,fun i hi _ => h ⟨i,hi⟩⟩
  · intro h i
    exact (same.mpr h).2 i.val i.isLt (i.isLt.trans_eq (assignedRows_length r).symm)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReportBundles
section
/-! # Exact chronological source bundles of a returned physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports CellSparse
open scoped Classical

/-- Each source's restored selected-wire reads, in its original occurrence and
copy order, are exactly the bits prescribed by its private input prefix. -/
theorem physicalBundle_choiceList (b : Bundle) (body : List Factor) (pre : List Bool) :
    List.ofFn (physicalBundle b.header body b.factors (lookup pre)).uses = List.ofFn (b.useChoice pre) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
    exact (List.length_ofFn (f := b.useChoice pre)).symm
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rfl

private theorem tapeBundles_choices {I : Type} (bs : I → Bundle) (body : I → List Factor)
    (old : I → ℕ → Bool) (pre : List Bool) (tape : ℕ → Bool) (rows : List I) (p : ℕ)
    (correct : (tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors
        (old j))).flatMap (fun b => List.ofFn b.uses) = useTape pre (rows.map bs)) :
    tapeBundles tape p (rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j)) =
      rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup pre) := by
  induction rows generalizing p with
  | nil => rfl
  | cons j tail ih =>
    let make := physicalBundle (bs j).header (body j) (bs j).factors
    let first := (make (old j)).withTape tape p
    have parts := List.append_inj
      (show List.ofFn first.uses ++ _ = List.ofFn ((bs j).useChoice pre) ++ _ from correct)
      (by
        simp only [first,make,ReportBundle.withTape,List.length_ofFn,physicalBundle,positions_length,Bundle.useBits]
        exact (List.length_ofFn (f := (bs j).useChoice pre)).symm)
    have bits := List.ofFn_injective (parts.1.trans (physicalBundle_choiceList (bs j) (body j) pre).symm)
    have head : first=make (lookup pre) := congrArg
      (ReportBundle.mk (bs j).header (body j) (positions (bs j).header.orig (bs j).factors)) bits
    exact congrArg₂ List.cons head (ih _ parts.2)

/-- An actual passing native return makes every source bundle of this cell
equal to its physical bundle on the retained private bits: immutable header,
one-copy body, marked positions, and every guessed use bit. -/
theorem AssignedCell.returned_bundles {l : ReportLayout} (s : AssignedCell l) {w n : ℕ} (pass : s.Passing w n)
    {I : Type} (rows : List I) (bs : I → Bundle) (body : I → List Factor) (old : I → ℕ → Bool)
    (inventory : s.bundles = rows.map bs)
    (stored : s.report.bundles=rows.map fun j => physicalBundle (bs j).header (body j) (bs j).factors (old j))
    (tape : ℕ → Bool) (p : ℕ) (ret : List Bool × Bool)
    (returns : s.Returns w n (s.report.withTape tape p) ret) :
    (s.report.withTape tape p).bundles =
      rows.map (fun j => physicalBundle (bs j).header (body j) (bs j).factors (lookup s.pre)) := by
  obtain ⟨_,classify⟩ := s.native w n pass
  let row := s.report.withTape tape p
  have spell := ((classify tape p ret).mp returns).1
  have split := List.append_inj (show countPart row.counts ++ row.bundles.flatMap (fun b => List.ofFn b.uses) =
      countPart (observationCounts s.observations l.gadgets l.countWidth) ++ useTape s.pre s.bundles from spell)
    (by simp only [countPart_length])
  have chosen := split.2
  rw [inventory] at chosen
  change tapeBundles tape (p+l.gadgets*l.countWidth) s.report.bundles=_
  rw [stored]
  apply tapeBundles_choices bs body old s.pre tape rows _
  simpa only [row,ReportCell.withTape,stored] using chosen

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalAssignedReport
section


/-! # Passing report fibers on the genuine owner-sorted terminal program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellAddresses CellSparse DiagonalTallyCellReports BottomReports
open RoutingISA RoutingISA.TypedBatch FiniteDiagonal.CellTrace
open scoped Classical


set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {l : ReportLayout}
    (N : Network D P bits) (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (report : ReportCell l)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (bs : List Bundle) (obs : List (Bool × Option ℕ))

noncomputable abbrev coreBank := CellAddresses.bank N cell c (fun v => (state v).size) g a x
noncomputable abbrev reports := countFields (countBase N cell state c) l.gadgets l.countWidth
noncomputable abbrev dir := directory owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)

/-- The exact physical directory, wire choices and immutable weighted
metadata consumed by the native report-preparation uniqueness theorem. -/
noncomputable def assignedReport : AssignedCell l :=
  ⟨report,dir (l := l) N cell c siteID edgeID portID owner state,privateBits N cell state c,Fin.append g a,
    List.ofFn x,bs,obs⟩

/-- The actual sorted packed cell supplies the per-cell hypotheses of the
all-team native fiber. The original positive tag is checked once, before
guessing any reports. The actual tile visit bound controls every count word. -/
theorem assigned_passing (w order M : ℕ) (hw : 0<w) (howner : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (hs : ∀ v, (state v).Schema)
    (hlocal : ∀ v, (state v).Local) (hrel : ∀ v, (state v).RelativeBoxes)
    (unsigned : (dir (l := l) N cell c siteID edgeID portID owner state).SignFree)
    (observed : (dir (l := l) N cell c siteID edgeID portID owner state).guardedObservations
      (lookup (coreBank N cell c state g a x))=some obs)
    (ids : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets)
    (expanded : load N cell state c true ≤ M) (digits : M < 2^l.countWidth)
    (core : ∀ b ∈ bs, b.CorePass (coreBank N cell c state g a x))
    (sourceCounts : (report.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (clock : ∀ z : Fin report.tailWidth → Bool,
      let task := withWiring (cellInput N cell siteID edgeID portID owner state c l.gadgets l.countWidth (List.ofFn x++List.ofFn z))
        (supplements (countBase N cell state c+l.gadgets*l.countWidth) bs)
      cellClock w task ≤ order^25) :
    (assignedReport N cell c siteID edgeID portID owner state report g a x bs obs).Passing w order := by
  let init := dir (l := l) N cell c siteID edgeID portID owner state
  let asg := assignedReport N cell c siteID edgeID portID owner state report g a x bs obs
  have pre : asg.pre=coreBank N cell c state g a x := by
    change List.ofFn (Fin.append g a) ++ List.ofFn x = List.ofFn g ++ (List.ofFn a ++ List.ofFn x)
    rw [List.ofFn_fin_append,List.append_assoc]
  have ps : asg.privateWires+asg.boundary.length=countBase N cell state c := by
    simp only [asg,assignedReport,List.length_ofFn,countBase]
  have stored (fs : List Factor) (hf : fs ∈ init.boxes) : ∀ f ∈ fs, f.IDRange l.gadgets := by
    obtain ⟨v,hv,here⟩ := List.mem_flatMap.mp hf
    exact ids v hv fs here
  obtain ⟨range,bounds⟩ := Directory.observed_range_counts stored _ observed
  have cap := (directory_load owner N cell siteID edgeID portID state c (reports (l := l) N cell c state)
    howner hs).2.2.2.trans expanded
  change asg.Passing w order
  refine ⟨hw,unsigned,?_,?_,?_,sourceCounts,range,fun i => ((bounds i.val).trans cap).trans_lt digits,?_,?_⟩
  · rw [ps]; rfl
  · intro tail
    rw [pre]
    exact (guarded_tail N cell c siteID edgeID portID owner state _ howner hin hs hlocal hrel g a x tail).trans observed
  · rw [pre]; exact core
  · exact directory_profileWidths owner N cell siteID edgeID portID state c _ (fun v _ => hs v)
  · intro z
    have bound := clock z
    change Copied.FitsClock (appendRows init (supplements (asg.privateWires+asg.boundary.length+l.gadgets*l.countWidth) bs))
      w order asg.privateWires (List.ofFn x++List.ofFn z)
    rw [ps]
    exact bound

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalAssignedRetained
section


/-! # Authentic private report fibers for all sufficiently large orders -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses TeamScales BottomReports DiagonalTallyCellReports
open scoped Classical


set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

/-- A native report row uses the actual marked positions of the same original
bundles. Arbitrary choices of their use bits preserve this length. -/
theorem physical_use_counts {J : Type*} (origins : List J) (bundle : J → Bundle) (body : J → List Factor)
    (bank : J → ℕ → Bool) (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (origins.map fun j => physicalBundle (bundle j).header (body j)
      (bundle j).factors (bank j))).map ReportBundle.useCount).sum =
    ((origins.map bundle).map Bundle.useBits).sum := by
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

/-- For each large order the true sparse evaluator has sufficient time on
every candidate report spelling. A successful original tagged assignment
therefore determines a passing native report fiber on the full actual cell. -/
theorem eventually_retained_passing (T H B j R k : ℕ) (hH : 9 ≤ H) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((order:ℝ)^ω) → M ≤ TeamScales.width order (1/5) → E ≤ TeamScales.width order (1/4) →
      0 < w → w ≤ order → high.size+1 ≤ B*(logWidth r order+1)^j → 3*M+Z ≤ 4*(M+E+1)^3 →
      ∀ {D s m p : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
        (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
        (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c : ℕ) {l : ReportLayout}
        (report : ReportCell l) (host : J ↪ N.Site) (bundle : J → Bundle) (origins : List J),
      (∀ v, owner (siteID v) = cell v) → (∀ v, (state v).incoming = incoming N v) →
      (∀ v, (state v).Schema) → (∀ v, (state v).Local) → (∀ v, (state v).RelativeBoxes) →
      load N cell state c false ≤ M → load N cell state c true ≤ M →
      l.gadgets ≤ M+1 → l.countWidth ≤ M+1 → l.countWidth ≤ R*(logWidth r order+1)^k →
      M < 2^l.countWidth → 3*M+l.gadgets*l.countWidth ≤ E →
      (∀ v ∈ sites siteID owner c, (state v).ScalarBound Z) →
      (∀ v ∈ sites siteID owner c, (state v).RowBound H) →
      (∀ v, (state v).TableBound T) → (∀ v, (state v).SplitFields (4*(M+E+1)^3) high) →
      (∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs, f.IDRange l.gadgets) →
      RetainedBirths N cell state siteID host bundle → origins.Nodup →
      (∀ j ∈ origins, cell (host j)=c) →
      (∀ j ∈ origins, 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
      (report.bundles.map ReportBundle.useCount).sum=((origins.map bundle).map Bundle.useBits).sum →
      ∀ (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
        (x : Fin (suppliedSize N cell c) → Bool) (obs : List (Bool × Option ℕ)),
      let reps := countFields (countBase N cell state c) l.gadgets l.countWidth
      let init := directory owner N cell siteID edgeID portID state c reps
      let pre := CellAddresses.bank N cell c (fun v => (state v).size) g a x
      init.SignFree → init.guardedObservations (lookup pre)=some obs →
      (assignedReport N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs).Passing w order := by
  obtain ⟨ω,hω,hw⟩ := eventually_supplemented_cell T H B j R k hH
  refine ⟨ω,hω,?_⟩
  filter_upwards [hw] with order bound
  intro r M E w Z high hr hrω hM hE hw hwn hhigh hz D s m p P J instP instJ bits
    N cell siteID edgeID portID owner state c l report host bundle origins aligned incoming schema localSite relative
    hp he hg hd hdigits fits room scalar rows tables factors ids inventory nodup belongs positive counts
    g a x obs reps init pre unsigned seen
  let birth (j : J) := (inventory j).2.choose
  have cores := retained_use_cores N cell siteID edgeID portID owner aligned state c reps pre origins host bundle birth
    belongs (fun j _ => (inventory j).2.choose_spec.1) (fun j _ => (inventory j).2.choose_spec.2)
    (fun j _ => (inventory j).1) (by simp [pre,CellAddresses.bank]) seen
  obtain ⟨hrows,htail,hbundles⟩ := retained_call_bounds N cell state siteID host bundle inventory c M E
    l.gadgets l.countWidth origins nodup belongs positive incoming hp he room
  apply assigned_passing N cell c siteID edgeID portID owner state report g a x (origins.map bundle) obs
    w order M hw aligned incoming schema localSite relative unsigned seen ids he fits cores counts
  intro z
  have length : (List.ofFn x ++ List.ofFn z).length ≤ E := by
    rw [List.length_append,List.length_ofFn,List.length_ofFn]
    simpa only [ReportCell.tailWidth,counts,Nat.add_assoc] using htail
  exact (bound r M E w Z high hr hrω hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state c
    l.gadgets l.countWidth _ aligned incoming schema hp he hg hd hdigits length scalar rows tables factors
    (origins.map bundle) hrows htail hbundles).2.1

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P131
section


-- ORIGINAL MODULE OAI.Fused.W0092
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenBootPinStart
section
/-! # The signed pin state on the chosen reader's physical site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.CompactMachine CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Choose the actual native-valued positive pin start on any exterior with the
common positive header. Its preserved source contains the installed boot,
geometry and private description bits, before joining any routed payloads. -/
theorem ChosenReader.booted_sitesCommon (gen : Fragment IO) (tail : List Bool) (length : (true::tail).length=L.header)
    (ext : Exterior R r link → Bool)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length)
    (u : Fin (R+1)) (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun v : Fin (R+1) => (arena).unitAddresses off (pack v)
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    ad.Fitted G u (pack u) (T.publicWords u) off → modeTag (w := w) G args pin ext u ≠ 0 →
    ∃ B : BootedPinStart gen G T.publicWords T.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (pack u) (T.publicWords u) (true::tail) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args ad F f ready tag
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  have hdr : 0 < L.header := by rw [←length]; simp
  have fields := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  have operands := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [operands] at fields
  have loops : LoopFits w (G.pinLayout u ad.ibase ad.hbase ad.starbase) := fields.2.2.2.2.1
  obtain ⟨es,z,mz,run,cost,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit
    valuation entry totals extension L D boot geom bootBits geomBits strings (true::tail) length ext common u pin
    mac (T.registers u) regions hdr copies ceiling
  rw [operands] at run cost post image
  have paid : traceCost es ≤ jointBudget ad.advice.count w+f.readTicks := by
    change traceCost es ≤ jointBudget reader.packetBitCount w+f.readTicks
    rw [reader.packetAt_length] at cost
    exact cost
  obtain ⟨B,small,_,out,mem⟩ := bootedPinStart_of_header gen G T.publicWords T.registers args pin ext u tail
    ready loops tag es z mz run paid post
  exact ⟨B,small,out ▸ mem ▸ post,image⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChosenJointBoot
section
/-! # Positive pre-call support on the chosen residue reader's installed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
/-- Select the signed pin states for all positive exteriors of the actual
reader in one family. Both the gathered reference packet and the copies of
the geometric and private source bits are read from this same physical
site table, including arbitrary payload and padding positions. -/
theorem ChosenReader.booted_positive_sites (gen : Fragment IO) (fixed : Routing.Block (R+1))
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (pack u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (pack u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u)
          (observed L x.val fixed) (B x u).out (B x u).memory ∧
        JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args frame loc ready
  have choose (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G T.publicWords T.registers args pin x.val u,
      let ad := args u
      let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      B.used ≤ T.limit.val ∧
      BootHeaderState F (frame u) ad.advice (pack u) (T.publicWords u) (observed L x.val fixed) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw (fun _ => rfl)
      (fun u => (T.publicWords u 0).val) (fun u => (ready u).1.physical) x.val x.property
    obtain ⟨B,paid,read,source⟩ :=
      reader.booted_sitesCommon physical P S fit valuation entry totals extension L D boot geom bootBits geomBits strings
        gen tail length x.val header u pin regions copies ceiling (ready u).1 (x.property u).1
    change B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 at paid
    have room := (ready u).2
    unfold packetUnitBudget at room
    refine ⟨B,paid.trans (by omega),?_,source⟩
    rw [same]
    exact read
  exact ⟨fun x u => (choose x u).choose,fun x u => (choose x u).choose_spec⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBootedSites
section
/-! # The installed signed task and cube fields on the reachable physical pin starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamScales
open Branch Crossing TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open CellMacro.Generator JointHeader BorderVNP.Cube TeamSite
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize a link n ec cubeN box lanes copies symbols : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (id : TableEntry cubeN box lanes copies symbols → ℕ)
    (S : SiteData R r 64 32 w a)
local notation3 (prettyPrint := false) "prog" => (withStartup (signedBody id)).program
local notation3 (prettyPrint := false) "physical" => TimedProcessor.machine prog (siteLibrary SparseExterior.driver) (fun _ => some false)
variable (fit : fitsWith (TimedProcessor.machine (withStartup (signedBody id)).program
      (siteLibrary SparseExterior.driver) (fun _ => some false)) 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ)
    (L : Routing.WireLayout (R+1) r link)
    (layout : Fin (R+1) → SignedTaskArena.Layout) (raw team subtotal : Fin (R+1) → ℕ)
    (old : Fin (R+1) → Fin 81 → Word w) (fresh profile gates outputCount outputWidth geomOff ell d blocks : ℕ)
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "overlay" => fun v => CubeHeaderInstall.jointFields v
  fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "exts" => fun u : Fin (R+1) =>
  overlay ((layout u).extension (raw u) (team u) (subtotal u) (old u))
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (exts u)
local notation3 (prettyPrint := false) "packs" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation3 (prettyPrint := false) "off" => adviceOffsetWith physical r 32 64 w n
local notation3 (prettyPrint := false) "startAt" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6500 in
/-- The one timed signed program with its sparse private routine starts on the
actual reader packet with the complete cube, signed-task and geometry words.
Every positive exterior gives these same fields at the selected boot memory. -/
theorem ChosenReader.signed_booted_sites (fixed : Routing.Block (R+1)) (pin : Fin indexWidth → Bool)
    (regions : JointRoom D startAt a boot geom)
    (copyRoom : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical prog S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical prog T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (packs u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (packs u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {z // PositiveExterior G args pin w z}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        let hdr := observed L x.val fixed
        let pub := T.publicWords u
        let mem := (B x u).memory
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (packs u) pub hdr (B x u).out mem ∧
        JointImage D startAt a boot geom (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (exts u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) =
          (layout u).extension (raw u) (team u) (subtotal u) (overlay (old u)) j := by
  intro T G args frame loc ready
  obtain ⟨B,kept⟩ := reader.booted_positive_sites physical prog S fit valuation entry totals exts L
    D boot geom bootBits geomBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F hdr pub mem
  obtain ⟨paid,packet,image⟩ := kept x u
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot (layout u) arena (valuation u) (entry u) (totals u)
    (raw u) (team u) (subtotal u) (old u) fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box
    lanes symbols packet
  rw [(layout u).cube_extension_signed (raw u) (team u) (subtotal u) (old u)] at pins
  exact ⟨paid,packet,image,pins,fields⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSharedDeclarationCapacity
section
/-! # The same cube declaration capacity on every prepared positive team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open VPVNP.BurstRAM GroupWeights RoutingISA RoutingISA.LocalRow
open scoped BigOperators


/-- Public group and total checks expressed on the common physical cells and
delivery rows. These amounts include the chosen cube coordinate, all incident
lists, delivered data, and the raw slot charge. -/
def declarationCapacity {n d : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (decl : LengthDeclaration n d)
    (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ) : Prop :=
  let weight := declarationWeight blocks b K h decl label recv size
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  (∀ j, TeamNative.loads R weight d j ≤ budget.teamLimit) ∧
    (∑ i ∈ Finset.range d, weight i) ≤ budget.totalLimit

/-- A native weight table representing the fixed public rows performs the two
checks on their actual, shared numerical values. Thus a successful preparation
on one team certifies the same bound at every equivalent row layout. -/
theorem declarationCapacity_iff {n blocks b K h X : ℕ} {l : GroupWeights.Layout} {t : TeamNative.Layout}
    {input : ℕ → ℕ} {decl : LengthDeclaration n l.groups} {A : Type*} [Fintype A]
    {label : Fin l.cells → Label (n+1) l.groups} {recv : A → Fin l.cells} {size : A → ℕ}
    (image : PhysicalImage l input blocks b K h decl label recv size) :
    capacities l t X input ↔ declarationCapacity t.r X blocks b K h decl label recv size := by
  let weight := declarationWeight blocks b K h decl label recv size
  have words (i : ℕ) (hi : i < l.groups) : l.weight input i = weight i :=
    (image.weight_eq ⟨i,hi⟩).trans (by simp only [weight,declarationWeight,dite_eq_left hi])
  have load := loads_congr t.r l.groups (l.weight input) weight words
  have total : (∑ i ∈ Finset.range l.groups, l.weight input i) = ∑ i ∈ Finset.range l.groups, weight i :=
    Finset.sum_congr rfl (fun i hi => words i (Finset.mem_range.mp hi))
  unfold capacities declarationCapacity
  rw [load,total]
  rfl

/-- At a fixed public geometry a header is eligible exactly when its
coordinate minimizes its announced row sums and those rows fit the shared
greedy schedule. Range is checked separately on the incoming bits. -/
def broadcastAllowed {n d cap : ℕ} {A Cell : Type*} [Fintype A]
    (R X blocks b K h : ℕ) (label : Cell → Label (n+1) d) (recv : A → Cell) (size : A → ℕ)
    (raw : Broadcast n d cap) : Prop :=
  let decl : LengthDeclaration n d := (Fin.ofNat (n+1) (readCode (n+1) raw.1),
    fun pair j => readCode (cap+1) (raw.2 pair j))
  LocalRow.declaredMinimum raw ∧ declarationCapacity R X blocks b K h decl label recv size

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalHonestDeclarationBudget
section
/-! # Admission of the true cube declaration before its native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical VPVNP VPVNP.MotifBase TeamScales Filter
open scoped BigOperators


variable {l : Layout} {n blocks b K h : ℕ} {D : LengthDeclaration n l.groups}
    {A : Type*} [Fintype A] {label : Fin l.cells → Label (n+1) l.groups}
    {recv : A → Fin l.cells} {w : A → ℕ}

/-- The pure row declaration satisfies both integer guards as soon as the
total cost and each individual symbol obey the paper's balancing estimates. -/
theorem declarationCapacity_of_cost {X R : ℕ}
    (total : (∑ u, jointCost blocks b K h D label recv w u) ≤ ((X*(R+1) : ℕ) : ℚ)/1024)
    (maxGroup : ∀ u, jointCost blocks b K h D label recv w u ≤ (X : ℚ)/1024) :
    declarationCapacity R X blocks b K h D label recv w := by
  let weight := declarationWeight blocks b K h D label recv w
  let f := fun i => TeamNative.unscale (weight i)
  let budget : TeamBudget.Layout := ⟨R+1,X,0⟩
  have word (i : Fin l.groups) : f i.val = jointCost blocks b K h D label recv w i := by
    simp only [f,weight,declarationWeight,dite_eq_left i.isLt,TeamNative.unscale_scaledWeight,jointCost]
  have sum : (∑ i ∈ Finset.range l.groups, f i) = ∑ u, jointCost blocks b K h D label recv w u := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => word i)
  have mean : (∑ i ∈ Finset.range l.groups, f i)/((R : ℚ)+1) ≤ (X : ℚ)/1024 := by
    rw [sum]
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at total
    linarith only [total]
  refine ⟨fun j => (budget.le_teamLimit _).mpr ?_,(budget.le_totalLimit _).mpr ?_⟩
  · have seen (v : ℚ) (hv : v ∈ (List.range l.groups).map f) : 0≤v ∧ v≤(X:ℚ)/1024 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact ⟨by dsimp only [f,TeamNative.unscale]; positivity, (word ⟨i,List.mem_range.mp hi⟩).trans_le (maxGroup _)⟩
    have load := assigned_weight_le _ ((X:ℚ)/1024) (by positivity) seen j
    rw [range_sum] at load
    change TeamNative.unscale (TeamNative.loads R weight l.groups j) ≤ (X : ℚ)/256
    rw [congrFun (TeamNative.loads_unscale R weight l.groups) j]
    change assignGroups ((List.range l.groups).map f) (fun _ => 0) j ≤ _
    linarith only [load,mean,show (0:ℚ)≤X by positivity]
  · have additive : TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) = ∑ i ∈ Finset.range l.groups,f i := by
      simp only [f, TeamNative.unscale, Nat.cast_sum, Finset.sum_div]
    change TeamNative.unscale (∑ i ∈ Finset.range l.groups, weight i) ≤ (X:ℚ)*((R+1 : ℕ) : ℚ)/1024
    rw [additive,sum]
    exact_mod_cast total

end Cube.GroupWeights

namespace Diagonal.FixedCube

open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights VPVNP TeamScales Filter
open scoped BigOperators

/-- A single eventual range suffices for every selector of the fixed integer
family and every published network satisfying the group and delivery volume
estimates. Both integral capacity guards hold before a native run is chosen. -/
theorem eventually_declarationCapacity {F : Type*} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R : ℕ) (l : Layout) (blocks : ℕ) (A : Type*) [Fintype A]
      (decl : LengthDeclaration cube.pred l.groups) (select : Packet cube.pred l.groups blocks → Selector cube.pred cube.copies cube.h)
      (label : Fin l.cells → Label (cube.pred+1) l.groups) (recv : A → Fin l.cells) (size : A → ℕ),
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → l.groups=alphabet α k →
      blocks=blocksFor (exterior ξ r k*(R+1) : ℕ) (cube.h*cube.b) (l.groups^(cube.pred+1)) →
      passesLengths cube.b cube.width select decl →
      (∀ u, Balancing.load (Balancing.datum (fun j : Balancing.Bits size => recv j.1) u) label ≤
        4*((exterior ξ r k*(R+1) : ℕ) : ℝ)/((l.groups^(cube.pred+1) : ℕ) : ℝ)) →
      (∑ j, size j) ≤ 3*(R+1)*r*literal α k →
      declarationCapacity R (exterior ξ r k) blocks cube.b cube.copies cube.h decl label recv size := by
  let M := cube.h*cube.width+MotifWidths.selectorBits cube.copies (Fintype.card (Edge (cube.pred+1))) cube.h+1
  have gap : 8*α*((cube.pred+1 : ℕ) : ℝ) < 1-ξ := by simpa only [Nat.cast_add,Nat.cast_one] using hgap
  filter_upwards [eventually_group_charge_room hα hξ (cube.pred+1) (cube.h*cube.b) M cube.block_pos gap,
    eventually_ge_atTop 1] with k room hk
  intro r R l blocks A _ decl select label recv size hr hR groups count pass balanced data
  obtain ⟨small,localCap,pad,dataCap⟩ := room r (R+1) hr (by omega) (by exact_mod_cast hR)
  rw [←groups] at small localCap pad
  rw [←count] at pad
  have hd : 0 < l.groups := groups ▸ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  have packet : M ≤ M*(2^cube.pred*(cube.h*cube.b)) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) cube.block_pos)
  apply declarationCapacity_of_cost (l := l)
  · exact sum_jointCost_le_cut (label := label) (recv := recv) cube.width select pass (exterior ξ r k*(R+1))
      cube.tolerance cube.scale_sqrt (cube.cost _ _ hd select) (by simpa only [Nat.cast_add,Nat.cast_one] using small)
      pad (dataCap _ data)
  · exact jointCost_le_symbol_budget cube.width select pass (exterior ξ r k) R M
      (Nat.succ_pos _) hd ((Nat.le_succ _).trans packet) balanced localCap pad

end Diagonal.FixedCube

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedEndpointWidths
section
/-! # Actual source and receiver incidence of the admitted signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open RoutingISA RoutingISA.Evaluator.ScheduleClock RouteRecords TeamScales Finset


/-- The shared and received portions of every symbol fit the true native
load of its first-minimum team on any admitted declaration. -/
theorem declarationCapacity.incident_cap {n d R X blocks b K h : ℕ} {A Cell : Type*} [Fintype A]
    {decl : LengthDeclaration n d} {label : Cell → Label (n+1) d} {recv : A → Cell} {size : A → ℕ}
    (admitted : declarationCapacity R X blocks b K h decl label recv size) (u : Fin (R+1)) :
    let weight := declarationWeight blocks b K h decl label recv size
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    (∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤ X/256 := by
  intro weight group
  have loaded := admitted.1 u
  change TeamNative.loads R weight d u ≤ 1000000*X/256 at loaded
  rw [OAI.Computability.BorderVNP.Cube.TeamRowClock.loads_owned,←Fin.sum_univ_eq_sum_range] at loaded
  have share : 1000000*(∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤
      (∑ x : Fin d, if group x=u then weight x.val else 0) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hit : group x=u
    · simp only [hit,ite_true,weight,declarationWeight,dite_eq_left x.isLt,GroupWeights.incidentWidth_eq_strict,
        TeamNative.scaledWeight]
      exact Nat.le_add_right _ _
    · simp [hit]
  have bound := share.trans loaded
  omega

/-- The published seven-word directory supplies the actual width and host of
each receiver. Its data and shared rows obey the incidence bound on every team,
including when both endpoints of a row are local. -/
theorem declarationCapacity.row_endpoints {n d R X blocks b K h cells : ℕ} {decl : LengthDeclaration n d}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (label : Fin cells → Label (n+1) d)
    (recv : Fin (dir.directory pp lp).length → Fin cells)
    (hosts : ∀ i, (recv i).val=(dir.directory pp lp)[i.val].cell)
    (admitted : declarationCapacity R X blocks b K h decl label recv (fun i => (dir.directory pp lp)[i.val].width))
    (processors : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (u : Fin (R+1)) :
    let data := dir.directory pp lp
    let weight := declarationWeight blocks b K h decl label recv (fun i => data[i.val].width)
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    let owner := fun c : ℕ => if e : c<cells then group (label ⟨c,e⟩ decl.1) else 0
    let row := combinedRow data owner blocks K h decl group
    (∑ i ∈ range (data.length+d.choose 2), endpointWidth (row i) u.val) ≤
      3*dir.processors*dir.literal+X/256 := by
  intro data weight group owner row
  have same (i : Fin data.length) : owner data[i.val].cell=group (label (recv i) decl.1) := by
    rw [←hosts i]
    exact dite_eq_left (recv i).isLt
  have full := endpointWidths_le data owner blocks K h decl group (fun i => label (recv i) decl.1) same u
  have sent := dir.populated_outgoing pp lp u.val processors fields block
  have factor : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*dir.literal := by
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact full.trans (Nat.add_le_add (sent.trans factor) (admitted.incident_cap u))

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeDemandAdmission
section
/-! # Every honest declaration of the signed seven-word packet is admitted -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Diagonal Diagonal.CellEntries
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights TeamScales Filter
open scoped BigOperators Classical




private theorem allowed_of_canonical {n d blocks b h K s R X : ℕ} {Cell A : Type*} [Fintype A]
    (label : Cell → Label (n+1) d) (recv : A → Cell) (amount : A → ℕ)
    (sel : Packet n d blocks → Selector n K h)
    (ok : declarationCapacity R X blocks b K h
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) label recv amount) :
    broadcastAllowed R X blocks b K h label recv amount (broadcast b s sel) := by
  refine ⟨(RoutingISA.LocalRow.broadcast_passes_minimum b s sel).2,?_⟩
  let raw := broadcast b s sel
  have eqn : (Fin.ofNat (n+1) (readCode (n+1) raw.1),
      fun (pair : Sym2 (Fin d)) (j : Fin (n+1)) => readCode (declarationCap n d blocks b h s+1) (raw.2 pair j)) =
      (chosen b s sel,subtotals itemRow (crossCount b s sel) (chosen b s sel)) := by
    apply Prod.ext
    · apply Fin.ext
      simp only [raw,broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s sel).isLt]
    · funext pair j
      simp only [raw,broadcast,read_write]
  exact eqn.symm ▸ ok

/-- On the calibrated range, every selector on the physical mean-balanced
packet passes the independent public-capacity test. The rows, their
destinations and their widths come from the actual seven-word directory. -/
theorem eventually_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(cube.pred+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (r R d C : ℕ) {netDim ne np : ℕ}
      {P : Type} [Fintype P] {bits : P → ℕ} (N : Network netDim P bits)
      (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) {Team : Type} [Fintype Team] (teams : Fin (R+1) ≃ Team)
      (hd : 0 < d) (localMass : ℕ),
      let X := exterior ξ r k
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let amount := fun j : Fin list.length => list[j.val].width
      ∀ budget : PackedLabelBudget N cell recv amount ((R+1)*X : ℕ) localMass (d^(cube.pred+1)),
      let placed := packet N cell edge port dir old live gap bounds cube teams hd budget
      1 ≤ r → (R+1 : ℝ) ≤ (k:ℝ)^(2*α) → d = alphabet α k →
      dir.teams=R+1 → dir.processors=r → dir.literal=literal α k → 0<dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      ∀ select : Packet cube.pred d placed.blocks → Selector cube.pred cube.copies cube.h,
      broadcastAllowed R X placed.blocks cube.b cube.copies cube.h placed.label recv amount
        (broadcast cube.b cube.width select) := by
  filter_upwards [cube.eventually_declarationCapacity hα hξ hgap] with k charge
  intro r R d C netDim ne np P _ bits N cell edge port dir old live gap bounds Team _ teams hd localMass X list recv
    amount budget placed hr hR groups dt dp dl fields tail select
  let index := chosen cube.b cube.width select
  let decl := (index,subtotals itemRow (crossCount cube.b cube.width select) index)
  apply allowed_of_canonical placed.label recv amount select
  have written := dir.populated_width (privatePair N cell edge port dir old live gap)
    (livePair N cell edge port dir old live gap) bounds.processors fields bounds.block tail
  change (list.map Directory.Row.width).sum ≤ dir.teams*((dir.fields+1)*(dir.processors*dir.literal)) at written
  rw [OAI.Computability.BorderVNP.Packing.Directory.list_get_sum,dt,dp,dl] at written
  have f : dir.fields+1≤3 := by have hi := bounds.fields; omega
  have total : (∑ i, amount i) ≤ 3*(R+1)*r*literal α k := by
    exact written.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ f)).trans_eq (by ring))
  have bal := (meanPackedLoads N cell recv amount (List.finRange C) (List.nodup_finRange _) (by ext; simp)
    cube.pred d hd budget).2
  have block : placed.blocks=blocksFor (X*(R+1) : ℕ) (cube.h*cube.b) (d^(cube.pred+1)) := by
    rw [Nat.mul_comm X]; rfl
  -- The arithmetic estimate uses just the symbol and cell dimensions.
  let dimensions : GroupWeights.Layout := ⟨0,0,d,cube.pred+1,0,0,0,0,C,0,0,0,0,0,0⟩
  apply charge r R dimensions placed.blocks (Fin list.length) decl select placed.label recv amount hr hR groups block
    ((passesLengths_iff cube.b cube.width select decl).2 rfl)
  · rw [Nat.mul_comm X]
    exact bal
  · exact total

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedDeclarationImage
section
/-! # The fixed signed network's capacity predicate on arbitrary copied declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex
open Cube.MeanChoice LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader Transmission
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {slotted : Memory w} {base : ℕ}
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
    {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ} (N : Network dim P bits)
    (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
local notation3 (prettyPrint := false) "m₀" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir₀" => LabelIndex.layout (pub 0).val (readings m₀)
local notation3 (prettyPrint := false) "index" => readCode (ar.n+1) rawDecl.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) index
local notation3 (prettyPrint := false) "decl" => (axis,fun (pair : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (rawDecl.2 pair j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val (axis).val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
/-- The first two public scheduling passes on an in-range raw declaration
recover the common history's original cell labels and seven-word deliveries.
This holds for every return, before checking its least coordinate or team loads. -/
theorem pinned_declaration_image (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    PhysicalImage wl (powerHeaderImage ar f.dst (readings z.val.2.2)) ar.header.blocks ar.b ar.K ar.h decl
      (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount := by
  obtain ⟨_,_,last,first,_,_,_,read⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell mac reg
    m₀ G claims pad rawDecl room.boot room.geometry room.frameSpace room.copied hd room.blocks room.bank room.arena room.labels
  obtain rfl : last=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,lastReg,lastMem,_,_,decoded⟩ := read.complete valid
  have fit : ar.alphabet < 2^w := by
    have low : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    have stop := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  have native := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg m₀ room.boot
    z.property room.labels room.arena fit room.cells hd axis rawDecl (.ofWords lastReg lastMem) decoded
  exact numbered_directory_image (l := wl) («dir» := dir₀) (before := readings m₀)
    (m := powerHeaderImage ar f.dst (readings z.val.2.2)) (ep := room.labels.endpoints) (n := ar.n)
    (blocks := ar.header.blocks) (b := ar.b) (K := ar.K) (h := ar.h)
    (edgeOrd := edgeOrd) (dataOrd := dataOrd) N cell recv amount room.cells.symm placed hd decl native

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The eligible raw declarations are independent of the team, substituted
pin, and discarded external bits. The selected native state tests exactly
the common candidate predicate at every in-range header. -/
theorem pinned_allowed_iff (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
        (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl ↔
      declaredMinimum rawDecl ∧ capacities (weightLayout ar (pub 0).val index) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings z.val.2.2)) := by
  have img := pinned_declaration_image ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N cell recv amount hd placed valid reg z
  have bound := declarationCapacity_iff (t := teamLayout ar R) (X := X) img
  have ix : (axis).val=index := Nat.mod_eq_of_lt valid.1
  apply and_congr_right
  intro _
  simpa only [ix, weightLayout, teamLayout] using bound.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedHeaderWriterRun
section
/-! # Running the signed writer from the common geometric eligibility test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow

open scoped Classical

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 2200000 in
/-- For each permitted raw declaration, execute the physical unsigned scheduling
prefix on this pin. Every actual receiver and symbol uses the same fixed
geometric weight and least-loaded owner. The resulting signed writer receipt
retains the reference directory, including the original live zero-width slots. -/
theorem geometric_header_writers {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg ram es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase,readings selected j=readings ram j) ∧
      (∀ j : Fin ar.header.d, TeamNative.owner R ((wl).weight (input selected)) j.val = group j) ∧
      (∀ c : Fin ar.cells, ar.receivingOwner (pub 0).val axis R (input selected) c.val = owner c.val) ∧
      ∃ events endReg out, ∃ W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg ram events endReg out,
        ReturnedWriters ar D pp' lp' owner decl group pins W ∧
        traceCost events ≤ ticks+writerTicks (D.directory pp' lp').length ar.header.d := by
  have get (p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram) :=
    pinned_allowed_iff ar f old fresh gates outputs bitWidth off ell controls G claims pad word R X room N cell recv
      size hd placed valid reg p
  obtain ⟨es,z,m,run,paid,low,_,events,endReg,out,W,report,bound⟩ :=
    admitted_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room valid
      allowed.1 (fun {es z m} run => ((get ⟨(es,z,m),run⟩).mp allowed).2)
  let p : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg ram := ⟨(es,z,m),run⟩
  have image := pinned_declaration_image ar f old fresh gates outputs bitWidth off ell controls G claims pad word
    R X room N cell recv size hd placed valid reg p
  have read : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  let W₀ := weightLayout ar (pub 0).val (axis).val
  have groups (j : Fin ar.header.d) : TeamNative.owner R (W₀.weight (input m)) j.val = group j := by
    apply congrArg firstMinimum
    apply loads_congr
    intro i hi
    have h : i<ar.header.d := hi.trans j.isLt
    exact (image.weight_eq ⟨i,h⟩).trans (by simp only [declarationWeight,dite_eq_left h]; rfl)
  have owners (c : Fin ar.cells) : ar.receivingOwner (pub 0).val axis R (input m) c.val = owner c.val := by
    change TeamNative.owner R (W₀.weight (input m)) (W₀.symbol (input m) c.val) = if h : c.val < ar.cells then group (label ⟨c.val,h⟩ axis) else 0
    rw [dite_eq_left c.isLt]
    rw [image.symbol_eq c]
    exact groups _
  have equal := writer.placement.directory_eq ref same writer.destinations
  refine ⟨es,z,m,run,paid,low,?_,owners,events,endReg,out,W,?_,?_⟩
  · simpa only [W₀,read] using groups
  · apply report.congr_tables equal ref writer.destinations
    · intro c hc
      exact owners ⟨c,hc⟩
    · funext j
      simpa only [W₀,read] using groups j
  · simpa only [←equal] using bound

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedWriterReceipt
section
/-! # The physical return attached to a chosen signed header and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow

open scoped Classical

/-- One actual signed-prefix execution, including the measured label pass inside the schedule and the
complete writer at this team's own memory. The owners used by its directory are common on live cells. -/
structure HeaderWriterReceipt (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {R w : ℕ} (representative : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (pins : Pins.Layout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w) where
  /-- The actual label-index and interval pass before the group scheduler. -/
  labeling : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem
  labelCost : traceCost labeling.val.1 ≤ labelPrefixCost (pub 0).val (readings mem)
  kept : ∀ j < ar.publicBase,readings labeling.val.2.2 j=readings mem j
  groups : ∀ j : Fin ar.header.d,TeamNative.owner R
    ((weightLayout ar (pub 0).val decl.1.val).weight (powerHeaderImage ar f.dst (readings labeling.val.2.2))) j.val=group j
  owners : ∀ c : Fin ar.cells,ar.receivingOwner (pub 0).val decl.1 R
    (powerHeaderImage ar f.dst (readings labeling.val.2.2)) c.val=representative c.val
  /-- The events of the entire native eleven-stage writer. -/
  events : List (TeamRAM.Event w)
  /-- Registers after the last shared-row writer. -/
  endReg : Bank w
  /-- The physical output RAM at that return. -/
  out : Memory w
  /-- The ordered decomposition of these events into the actual writer stages. -/
  history : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg mem events endReg out
  done : ReturnedWriters ar D pp lp representative decl group pins history
  cost : traceCost events ≤ ScheduleClock.rawScheduleTicks ar (pub 0).val f.dst decl.1.val R (D.directory pp lp).length
    (readings mem)

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 1500000 in
/-- Execute the common broadcast on the true directory-published memory and retain the returned writer. -/
noncomputable def geometricHeaderReceipt {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k)
    (published : Memory w) (after : published=ram) :
    HeaderWriterReceipt ar D pp' lp' owner decl group pins f pub mac reg published := Classical.choice <| by
  subst published
  obtain ⟨ev,lb,selected,run,cost,kept,groups,owners,log,r,mt,W,done,paid⟩ :=
    geometric_header_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room
      N cell recv size placed valid allowed ref same
  have ixEq : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  exact ⟨{ labeling := ⟨(ev,lb,selected),run⟩
           labelCost := cost
           kept := kept
           groups := by simpa only [ixEq] using groups
           owners := owners
           events := log
           endReg := r
           out := mt
           history := W
           done := done
           cost := by simpa only [ScheduleClock.rawScheduleTicks,ixEq] using paid }⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBroadcastAdmission
section
/-! # Exact checked input to the global pinned routing equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit Crossing _root_.OAI.Computability.BorderVNP.Cube.GroupWeights Cube.MeanChoice Cube.LabelIndex

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

local notation3 (prettyPrint := false) "layout₀" => LabelIndex.layout (pub 0).val (readings published)

include P room boot stable positive pinChoices readChoices in
/-- Every simultaneous candidate preparation in particular reaches the complete
lead-team prefix. On its genuine directory that prefix forces both the raw range
and the eligible common declaration, even when its scalar weight later vanishes. -/
theorem prepared_allowed (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v) {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published)
    {d : ℕ} {Names A : Type*} [Fintype A] {bits : Names → ℕ} (N : Network d Names bits)
    (tile : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
    {edgeOrd : N.CrossingEdge tile ↪ Fin (layout₀).cableCount} {dataOrd : A ↪ Fin (layout₀).deliveryCount}
    (placed : RowPlacement (networkRows N tile recv amount) (fromTables layout₀ (readings published) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd)) (hd : 0<ar.header.d) :
    declarationInRange rawDecl ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl := by
  obtain ⟨range,least,tr,t,m,run,_,cap⟩ := prepared_raw_guards f boot stable positive pinRun pinChoices profile readChoices
    P old fresh gates outputs width off ell controls G claims pad rawDecl R X room table v prep directory
  have transfer := pinned_allowed_iff ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N tile recv amount hd placed range reg ⟨(tr,t,m),run⟩
  exact ⟨range,transfer.mpr ⟨least,cap⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0096
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedPadding
section
/-! # Real occupied widths, owner and packet addresses at the distributed padding guard -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM

/-- The allocated scalar cache, real checked owner and width tables and all
numerical startup conditions of this native guard. -/
structure Returned (ar : CubeArena.Layout) {R : ℕ} (axis : Fin (ar.n+1)) (group : Fin ar.header.d → Fin (R+1))
    (u : Fin (R+1)) (frame w : ℕ) (mem used : ℕ → ℕ) : Prop where
  layout : Layout.fromFrame frame mem = (arenaPointers ar).layout frame u.val ar.header.packetBase axis
    ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  header : HeaderFits w frame mem
  tail : TailHeader axis group Fin.valEmbedding u (Layout.fromFrame frame mem) mem used ar.header.blocks ar.b ar.h ar.K ar.s
  fits : (Layout.fromFrame frame mem).Fits w mem

end Cube.Padding

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells)
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The earlier native interval and pair producers, true boot pointers, actual
data writer and arbitrary owned traversal supply every operand and bound at
the padding instruction's true entry. -/
theorem SharedWriters.returned_padding (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial)) :
    Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir (il.widths+k)) := by
  let frame := readings (F.pub u) 0
  let mem := readings (F.output u)
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  have widthRead := Padding.owned_widths keep (base ▸ entry) base.symm fields interval low widths space.ordinals
  obtain ⟨layout,header,ownersWord⟩ := writer.owned_padding_frame symbols handoff receipt u input widthRead.1
  obtain ⟨host,_,_,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have triples := data.triples
  rw [host.pairs] at triples
  have room := handoff.room u
  let l := (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  have tail : Padding.TailHeader decl.1 group Fin.valEmbedding u l mem (fun k => dir (il.widths+k))
      ar.header.blocks ar.b ar.h ar.K ar.s := by
    refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,ownersWord,?_,triples⟩
    intro k hk
    exact widthRead.2 k (by simpa only [l,Padding.Pointers.layout,Padding.Layout.count,pow_two,CubeArena.Layout.alphabet] using hk)
  have bounds := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet room.stopFit
  have all := tail.fits_of_room room.alphabet bounds (Padding.occupied_le rows interval cap)
  exact ⟨layout,header,layout ▸ tail,layout ▸ all⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
section
/-! # Common native padding widths and the observed physical endpoint banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open BorderVNP.Crossing NativeIntervals HostAddress VPVNP.MotifBase

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin ar.cells}
variable {il : NativeIntervals.Layout} {before dir : Fin (R+1) → ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
local notation "pad" u => Padding.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u))

/-- The endpoint banks of the recovered assignment have the two bases actually
read by the padding programs. The per-team true width tables also agree with
the original interval scan at any designated team, including empty bins. -/
theorem ObservedOwned.padding_family {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    {raw : Symbols ar.header.d → List Bool} (receipt : ObservedOwned ar decl group F owners raw q)
    (rows : ∀ u, PhysicalRows N cell il (before u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
    (images : ∀ u, il.Image (before u) il.count (dir u))
    (localWords : ∀ u, Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir u (il.widths+k)))
    (representative : Fin (R+1)) :
    EndBanks decl.1 group (fun u => (pad u).packets) (fun u => (pad u).singles) (fun u => readings (F.output u))
      (fun z => lookup q.2 (.inl z)) (demands q.2) ar.K ar.s ∧
    ∀ u, Padding.TailHeader decl.1 group Fin.valEmbedding u (pad u) (readings (F.output u))
      (fun k => dir representative (il.widths+k)) ar.header.blocks ar.b ar.h ar.K ar.s := by
  have axis : chosen ar.b ar.s q.1 = decl.1 := congrArg Prod.fst receipt.observed.1
  have packet : (fun u => (pad u).packets) = fun _ => ar.header.packetBase := funext fun u => by rw [(localWords u).layout]; rfl
  have single : (fun u => (pad u).singles) = fun _ => ar.singleBank := funext fun u => by rw [(localWords u).layout]; rfl
  refine ⟨?_,?_⟩
  · rw [packet,single,←axis,←receipt.allocation]
    exact receipt.recovered.endBanks
  · intro u
    have localTail := (localWords u).tail
    refine { localTail with widths := ?_ }
    intro k hk
    apply (localTail.widths k hk).trans
    apply (rows u).same_widths (rows representative) (images u) (images representative)
    change k < (pad u).labels*(pad u).labels at hk
    simpa only [←hz,pow_two,localTail.alphabet.1] using hk

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteExteriorTables
section
/-! # Equality of the actual ordered tables and physical wire layouts across exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical Packing.Directory RoutingISA

/-- Equality of the native routing columns only requires equal receivers at cells present in the compact data list. -/
theorem combinedRow_congr {R a q : ℕ} {xs ys : List Row} {left right : ℕ → Fin (R+1)}
    (blocks K h : ℕ) (D : LengthDeclaration a q) {g g' : Fin q → Fin (R+1)}
    (data : xs=ys) (hosts : ∀ i : Fin xs.length, left xs[i.val].cell=right xs[i.val].cell) (groups : g=g') :
    combinedRow xs left blocks K h D g = combinedRow ys right blocks K h D g' := by
  subst ys
  subst g'
  funext k
  unfold combinedRow
  split
  · rename_i hk
    cases e : (ordinal xs.length q).symm ⟨k,hk⟩ with
    | inl i => simp only [Sum.elim_inl,dataRow,hosts i]
    | inr p => rfl
  · rfl

end Cube.RouteRecords

namespace Routing.WireLayout

/-- Header and width uniquely determine the full typed four-region wire layout. -/
theorem eq_of_fields {N r link : ℕ} (L M : WireLayout N r link) (head : L.header=M.header) (wid : L.width=M.width) :
    L=M := by
  cases L
  cases M
  cases head
  cases wid
  rfl

end Routing.WireLayout

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube BorderVNP.Cube.Physical Packing.Directory

/-- The computed table on each exterior, at exactly the frame and count read by the native route. -/
def exteriorTable (a : CubeArena.Layout) (frame : ℕ) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) :=
  a.table frame ((D.directory pp lp).length+a.header.d.choose 2)

/-- The common four columns, indexed by their genuine populated ordinal. -/
noncomputable def exteriorRows {R : ℕ} (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d) (group : Fin a.header.d → Fin (R+1)) :=
  RouteRecords.combinedRow (D.directory pp lp) owner a.header.blocks a.K a.h decl group

/-- If the same network and source placements produced the native owners, the entire routing table and
typed wire allocation agree across the two exterior inputs. Slots outside the populated data list may
have arbitrary values in either placement memory. -/
theorem exterior_tables_of_placement {R r link : ℕ} {T : Type*} (ref : T)
    (a : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ) (frame : ℕ)
    {I : Type*} [Fintype I] (cell : I → Fin a.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (place : ∀ t, BankPlacement D (pp t) (lp t) I cell id width) (keys : ∀ t k, (place t).key k=(place ref).key k)
    (bound : D.DestinationBounds) (owner : T → ℕ → Fin (R+1)) (decl : LengthDeclaration a.n a.header.d)
    (group : T → Fin a.header.d → Fin (R+1))
    (owners : ∀ t, group t=group ref ∧ ∀ c < a.cells, owner t c=owner ref c)
    (L : T → WireLayout (R+1) r link) (header : ℕ) (teams : R+1=a.teams)
    (calibrated : ∀ t, (L t).header=header ∧ (L t).width=tableWidth (exteriorTable a frame D (pp t) (lp t))
      (exteriorRows a D (pp t) (lp t) (owner t) decl (group t)) teams) :
    ∀ t, D.directory (pp t) (lp t)=D.directory (pp ref) (lp ref) ∧
      exteriorTable a frame D (pp t) (lp t)=exteriorTable a frame D (pp ref) (lp ref) ∧
      exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
        exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) ∧ (L t).width=(L ref).width ∧ L t=L ref := by
  intro t
  have data := (place t).directory_eq (place ref) (keys t) bound
  have tab : exteriorTable a frame D (pp t) (lp t) = exteriorTable a frame D (pp ref) (lp ref) := by
    simp only [exteriorTable,data]
  have row : exteriorRows a D (pp t) (lp t) (owner t) decl (group t) =
      exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref) :=
    RouteRecords.combinedRow_congr _ _ _ _ data (fun i => (owners t).2 _ (BankPlacement.populated_cell_lt (place t) bound i)) (owners t).1
  have sameWidth : (L t).width=(L ref).width := by
    rw [(calibrated t).2,(calibrated ref).2,row]
    exact congrArg (fun count : ℕ => tableWidth (a.table frame (count+a.header.d.choose 2))
      (exteriorRows a D (pp ref) (lp ref) (owner ref) decl (group ref)) teams) (congrArg List.length data)
  exact ⟨data,tab,row,sameWidth,WireLayout.eq_of_fields _ _ ((calibrated t).1.trans (calibrated ref).1.symm) sameWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePackedExteriorLayouts
section
/-! # Physical wire-layout independence for genuine exterior-indexed public executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- All executions on the common packed network and copied header yield one compact data list, one ordered
routing table, and one typed wire layout. The common group and cell owners follow from the label and
directory programs on the separate processor memories. The calibrated layout fields are the actual
outputs of the public budget guard and descriptor writers. -/
theorem packed_exterior_layouts {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    {r link : ℕ} (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (L : T → WireLayout (R+1) r link) (teams : R+1=a.teams) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      (∀ u, (L u).header=raw.length ∧ (L u).width=tableWidth (exteriorTable a frame directory (pp u) (lp u))
        (exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u)) teams) →
      ∀ u, directory.directory (pp u) (lp u)=directory.directory (pp ref) (lp ref) ∧
        exteriorTable a frame directory (pp u) (lp u)=exteriorTable a frame directory (pp ref) (lp ref) ∧
        exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) =
          exteriorRows a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) ∧
        (L u).width=(L ref).width ∧ L u=L ref := by
  intro dir cells input group owner edges data labelPlace native sources calibrated
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace final
    f old fresh profile gates outputs bits off ell raw pins fit labelRun count room rows axes positive
    N cell recv width edges data labelPlace native sources
  exact exterior_tables_of_placement ref a directory pp lp frame hostCell id bitsAt placed keys bounds
    owner ⟨axis,rows⟩ group owners L raw.length teams calibrated

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonSchedules
section
/-! # Common native writer receipts at the actual joint public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- Canonicalize every received eleven-stage writer receipt on the exact nine-stage prefix of
its own run. Directory, symbol owner and receiving-cell agreement follow from the original
placements and the two native label passes. All processor states and trace words are retained. -/
theorem packed_returned_writers {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w))
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (ports : T → Pins.Layout) (preTicks : T → ℕ) (pass : T → Prop) (regs : T → Bank w) (memOut : T → Memory w)
    (events : T → List (TeamRAM.Event w)) (who : ∀ u, (f u).team=(team u).val) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, TestRun (pub u) (mac u) (.block (beforeWriters a.n (Tally.selectorWidth a.n a.K a.h))) (banks u)
        (mem u) (preTicks u) (pass u) (fun z => WriterSources a frame controls (f u).team R ⟨axis,rows⟩ (group u)
          (readings (pub u)) (input u) (readings (mem u)) z.mem w)) →
      ∀ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (banks u) (mem u)
        (events u) (regs u) (memOut u),
      (∀ u, ReturnedWriters a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) (ports u) (H u)) →
      ∀ u, pass u ∧ ReturnedWriters a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) (ports u) (H u) := by
  intro dir cells input group owner edges data labelPlace before H done
  have post u := (before u).sound (H u).prefixRun
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace
    (fun u => readings (H u).dataInput) f old fresh profile gates outputs bits off ell raw pins fit labelRun count
    room rows axes positive N cell recv width edges data labelPlace (fun u => (post u).2.1)
    (fun u => by rw [← who u]; exact (post u).2.2)
  intro u
  exact ⟨(post u).1,(done u).congr_tables ((placed u).directory_eq (placed ref) (keys u) bounds) (placed ref)
    bounds (owners u).2 (owners u).1⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
section
/-! # Constructing the joint route on the actual pinned public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

/-- Bind the table's size, every receiving cell, the group histogram, its scaled guard, and the link
capacities to the real pre-scheduling word image at team zero. The canonical receipts of all teams
come from their actual eleven-stage returns. The only preliminary wire parameter is the length of
the common header. -/
theorem pinned_sharedRoutePrepared {α ξ : ℝ} {scale : ℕ} (calibrated : RouteRecords.FitsLinksAt α ξ scale)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (teamCount : R+1=ar.teams) (enough : 2 < ar.teams) (space : entries+ar.header.d.choose 2 ≤ ar.maxRows)
    (arenaFit : ar.stop < 2^w) (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val=frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0=Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (procs : 0 < D.processors) (fieldBound : D.fields ≤ 2) (block : 0 < D.block)
    (literalRoom : D.literal ≤ TeamScales.literal α scale)
    (teamRoom : (ar.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (header : ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (linkRoom : link=TeamScales.link ξ ar.teams scale)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (profile : List Bool) (claims : List (List Bool))
    (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap) (selected : Memory w) {fs reg}
    (labelRun : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) fs reg selected) :
    let f := (BF) 0
    let raw := padded (spelling (profile++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh profile.length gates outputs bitWidth w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let fields := jointFields (ar.extension old) fresh profile.length gates outputs bitWidth off ell
      ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) rawDecl.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (rawDecl.2 p j)⟩
    let orig := powerHeaderImage ar f.dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun g : Fin ar.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := ar.receivingOwner frame axis R orig
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    BootPins (pub 0) f fields raw (initial 0) → ar.header=physical → f.dst+raw.length ≤ ar.header.header →
      0 < ar.header.d → 0 < ar.header.blocks → 0 < bankWidth ar.n ar.b ar.h ar.K ar.s →
      LabelPrefixFits frame w (readings (initial 0)) → readings (initial 0) (frame+11)=ar.cells →
      (old 0).val=TeamScales.exterior ξ r scale → 1000000 < 2^w → 1000000*TeamScales.exterior ξ r scale*(R+1) < 2^w →
      declarationInRange rawDecl → 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w →
      (∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
      ∃ L : WireLayout (R+1) r link, L.header=header ∧ L.width=tableWidth tab row teamCount ∧
        SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
        ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
          SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro f raw physical fields axis decl orig wl group owner g row pins shape copied groups blocks stride fit cellCount
    budget million scaled valid rawRoom done
  have columns := P.guard_columns arenaFit
  dsimp only at columns
  rw [← published] at columns
  have rawMass := P.raw_histogram_room f old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    profile claims pad rawDecl
  dsimp only at rawMass
  rw [← published,base 0] at rawMass
  have mass : (∑ i ∈ Finset.range ar.header.d, wl.weight orig i) < 2^w := by
    change (∑ i ∈ Finset.range ar.header.d, (weightLayout ar frame axis.val).weight orig i) < 2^w
    have axisEq : axis.val=readCode (ar.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
    rw [axisEq]
    exact rawMass pins shape low copied groups blocks stride arenaFit fit cellCount procs block fieldBound rawRoom labelRun valid
  have native := native_guard_inventory (pub 0) f ar old fresh gates outputs bitWidth off ell (mac 0) (startReg 0)
    (initial 0) profile claims pad rawDecl R (TeamScales.exterior ξ r scale) (D.directory pp lp) selected labelRun
  dsimp only at native
  rw [base 0] at native columns
  obtain ⟨label,recv,image,setup,cells,accepted⟩ := native pins shape low copied groups blocks stride arenaFit fit
    cellCount rfl teamCount.symm budget million scaled valid mass columns.1 columns.2
  exact calibrated_sharedRoutePrepared calibrated H done teamCount enough space arenaFit low base pointers sources
    inputRoom subRoom frameFit cell id widths P.placement P.destinations P.slabs processors literal orig label recv
    (fun j : Fin entries => (D.directory pp lp)[j.val].width) image setup (Equiv.refl _) (fun _ => rfl)
    (fun i => (cells i).2) sourceTeams P.tailRoom procs P.fields fieldBound block literalRoom teamRoom headerRoom linkRoom accepted

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepWriterFrame
section
/-! # The signed preparation frame on the actual four published routing stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction



variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- The signed pre-route return on the chronological public stages. -/
def returnedSchedule : Returns (schedule n K h) pub mac s m :=
  ⟨(epoch.val.1++(directory.val.1++es),t,mt),epoch.property.seq (directory.property.seq W.runs)⟩

/-- Each deterministic writer introduces zero choices; the entire schedule
shares the actual silent epoch's choice stream. -/
theorem returnedSchedule_empty (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]) :
    (returnedSchedule epoch directory W).val.1.flatMap TeamRAM.Event.choices=[] := by
  have data := Pins.noChoices directory.property (by decide)
  have groups := Pins.noChoices W.runs (groups_deterministic ..)
  simp only [returnedSchedule,List.flatMap_append,empty,data,groups,List.append_nil]

include W in
/-- Every returning history of the schedule has the exact measured sum of
the genuine epoch, publication and group-writer charges. -/
theorem returnedSchedule_cost (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[])
    (p : Returns (schedule n K h) pub mac s m) :
    traceCost p.val.1=traceCost epoch.val.1+traceCost directory.val.1+traceCost es := by
  have same := return_eq_of_empty pub mac (schedule_native ..) (returnedSchedule epoch directory W) p
    (returnedSchedule_empty epoch directory W empty)
  rw [←same]
  change traceCost (epoch.val.1++(directory.val.1++es))=_
  rw [Transmission.cost_append,Transmission.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit


variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- Transport the per-exterior native guard's calibrated wire layout to the
fixed physical one. Equality of the common header length and the two matrix
indices is sufficient because the relay order is fixed by the team count. -/
noncomputable def PreparationFrame.ofPinnedWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (teams : R+1=ar.teams) (widths : wire.width=tableWidth tab row teams)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w)
    (calibrated : ∀ x : X, ∃ v : WireLayout (R+1) r link, v.header=header.length ∧
      v.width=tableWidth tab row teams ∧
      SharedRoutePrepared G pin x.val v D pp lp owner ar.cellBank ar.cellStride tab row
        (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  let start (x : X) (u : Fin (R+1)) := SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)
  have actual (x : X) : SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row
      (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    obtain ⟨v,head,wid,ready,read⟩ := calibrated x
    have same := Routing.WireLayout.eq_of_fields v wire (head.trans len) (wid.trans widths.symm)
    exact ⟨same ▸ ready,read⟩
  let x₀ : X := ⟨JointHeader.exterior wire header len (fun _ _ _ => false),
    observed_exterior wire header len (fun _ _ _ => false)⟩
  exact ⟨len,tab,row,D,pp,lp,owner,ar.cellBank,ar.cellStride,dst,ib,hb,sb,guess,rows,
    fun x u => readings (W x u).sharedInput,group,0,start,
    fun x u => SignedPrep.returnedSchedule_empty (epoch x u) (published x u) (W x u) (empty x u),
    fun x => (actual x).1,copied,fun x u => ((actual x).2 u).1,fun x u => ((actual x).2 u).2.1,
    rfl,rfl,rfl,(((actual x₀).2 0).2.1).viewsFit,fun x => ((actual x).2 0).2.2⟩

set_option maxHeartbeats 1400000 in
/-- The actual epoch, directory publisher, and group scheduler produce every return
of the frame. At each exterior the shared table keeps its own untouched input words.
The logical demand rows and group owners agree across all exteriors. -/
noncomputable def PreparationFrame.ofCompleteWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (teams : R+1=ar.teams) (enough : 2<ar.teams) (widths : wire.width=tableWidth tab row teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arena : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (links : ∀ u v z, wire.header+legLoad enough ((tab).widthMatrix row) v z +
      legLoad enough ((tab).widthMatrix row) z v ≤ (BF u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  apply PreparationFrame.ofPinnedWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty teams widths copied
  intro x
  have actual := SharedRoutePrepared.of_complete_schedules (wire := wire) (W x) (done x)
    teams enough widths space arena rowFit links low (base x) (pointers x) (sources x) (inputRoom x)
    subRoom (frameFit x) cell key bits placement bounds slabs processors literal
  exact ⟨wire,len.symm,widths,actual.1,fun u => (actual.2 u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteProfileCommonLabels
section
/-! # One common delivery traffic array across positive finite exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM Crossing RoutingISA RoutingISA.Evaluator Packing.Directory
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

theorem transfer_rows {D C : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (r q : List Row) (same : r=q) (dest : Fin r.length → Fin C)
    (named : ∀ i,(dest i).val=r[i.val].cell) (l : LabelIndex.Layout) (m : ℕ → ℕ)
    (cn : l.cells=C) (ep : Endpoints l m) :
    (∃ (count : l.cells=C) (endpoints : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (data : Fin q.length ≃ Fin l.deliveryCount) (recv : Fin q.length → Fin C),
      (∀ i,(recv i).val=q[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => q[i.val].width))
        (fromTables l m endpoints) (finCongr count.symm) (edges.sumMap data.toEmbedding)) →
    ∃ (edges : N.CrossingEdge cell ↪ Fin l.cableCount) (data : Fin r.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell dest (fun i => r[i.val].width)) (fromTables l m ep)
        (finCongr cn.symm) (edges.sumMap data.toEmbedding) := by
  subst q
  rintro ⟨_,_,edges,data,recv,atCell,placed⟩
  have eq : dest=recv := funext fun i => Fin.ext ((named i).trans (atCell i).symm)
  exact ⟨edges,data,eq.symm ▸ placed⟩

/-- From the actual publication certificates on arbitrary team/exterior
pairs, obtain a single canonical delivery domain, receiver, width and
slot key. The count casts are the ones consumed by the native group scheduler. -/
theorem common_published_labels {D C : ℕ} {P T I : Type*} {bits : P → ℕ} [Fintype I]
    (N : Network D P bits) (cell : N.Site → Fin C) (dir : Packing.Directory.Layout) (ref : T)
    (pp lp : T → ℕ → ℕ × ℕ) (sc : I → Fin C) (id : I ↪ ℕ) (sw : I → ℕ)
    (place : ∀ u, BankPlacement dir (pp u) (lp u) I sc id sw)
    (keys : ∀ u k,(place u).key k=(place ref).key k) (bounds : dir.DestinationBounds)
    (l : T → LabelIndex.Layout) (m : T → ℕ → ℕ) (count : ∀ u,(l u).cells=C) (ep : ∀ u, Endpoints (l u) (m u)) :
    let rows := fun u => dir.directory (pp u) (lp u)
    (∀ u, ∃ (n : (l u).cells=C) (endpoints : Endpoints (l u) (m u))
      (e : N.CrossingEdge cell ↪ Fin (l u).cableCount) (a : Fin (rows u).length ≃ Fin (l u).deliveryCount)
      (v : Fin (rows u).length → Fin C), (∀ i,(v i).val=(rows u)[i.val].cell) ∧
        RowPlacement (networkRows N cell v (fun i => (rows u)[i.val].width)) (fromTables (l u) (m u) endpoints)
          (finCongr n.symm) (e.sumMap a.toEmbedding)) →
    ∃ (dest : Fin (rows ref).length → Fin C) (edges : ∀ u,N.CrossingEdge cell ↪ Fin (l u).cableCount)
      (data : ∀ u,Fin (rows ref).length ↪ Fin (l u).deliveryCount), ∀ u,
      RowPlacement (networkRows N cell dest (fun i => (rows ref)[i.val].width)) (fromTables (l u) (m u) (ep u))
        (finCongr (count u).symm) ((edges u).sumMap (data u)) := by
  intro rows placed
  obtain ⟨_,_,_,_,dest,base,_⟩ := placed ref
  have same (u : T) : rows ref = rows u := ((place u).directory_eq (place ref) (keys u) bounds).symm
  choose e a localRows using fun u => transfer_rows N cell (rows ref) (rows u) (same u) dest base (l u) (m u)
    (count u) (ep u) (placed u)
  exact ⟨dest,e,fun u => (a u).toEmbedding,localRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeReturnedHost
section
/-! # The host cable scatter at an actual all-team owned return

The fetched signed scalar fields, reached group schedule, emitted
cell/pair directory, directed crossing ordinals and receiving banks all
refer to one chronology. Every execution of the host cable copy therefore
has its actual numerical and source-separation prerequisites at that memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The physical post-owned state satisfies the host program, including all
protected read addresses. The proof consumes the previously emitted geometry,
selected input labels and intervals, and the genuine native directory history. -/
theorem SharedWriters.returned_host_ready (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (radix : 0 < ar.header.d) (chunk : 0 < ar.h*ar.b) (room : ar.stop < 2^w) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) mem ∧
      CubeAllocation.HostReady ar frame mem w := by
  intro frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  obtain ⟨host,packet,single,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have atOutput : NativeEntry ar frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput) := by
    rwa [base]
  exact ⟨keep,CubeAllocation.host_ready_of_retention ar frame mem w N cell aux siteID edgeID portID geoFields data rows interval cap
    keep rep codes fieldRoom supplyRoom (base ▸ header) image previousGeo (base ▸ start) before host packet single radix chunk room decl.1 atOutput⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorReturnedControlEntry
section
/-! # All four control stages on one recovered evaluator memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The actual returned owned memory is the input of the native four-program
control suffix. Its padding and copy operands come from the same authentic
history. The signed control and stable-sort words refer to the directory
producer's memory, before the data, shared and private packet writers. -/
theorem SharedWriters.returned_control_entry (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings W.dataInput))
    (controlWords : ∀ j : Fin 37, readings W.dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : Packing.BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner bundleHeader (readings W.dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner bundleHeader
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Returned ar decl.1 group u frame w mem (fun k => dir (il.widths+k)) ∧
      OpenSuffix.Ready program frame mem w ∧ OpenSuffix.Placement program ar task.before frame mem := by
  subst ar
  intro program frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have room := handoff.room u
  have chunk : 0 < task.cube.h*task.cube.b := by
    by_contra! zero
    have positive := room.payload
    simp [Nat.eq_zero_of_le_zero zero] at positive
  obtain ⟨keep,host⟩ := writer.returned_host_ready N cell aux siteID edgeID portID geoFields il previous dir rows interval cap
    symbols handoff receipt u W ready records source fit fields atFrame space widths low entry fixed rep codes fieldRoom supplyRoom
    header image previousGeo start before room.alphabet chunk room.stopFit
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have written := keep.from_written entry.low
  change Padding.Returned task.cube decl.1 group u frame w mem _ at pad
  change CubeAllocation.HostRetention task.cube frame (readings W.dataInput) (readings W.dataInput) mem at written
  change CubeAllocation.HostReady task.cube frame mem w at host
  rw [base] at pad written host ⊢
  exact ⟨pad,task.owned_open_ready bundleOwner bundleHeader written host openFields controlWords openRoom bank sort first payload pad.header pad.fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPhysicalControlReturns
section
/-! # Simultaneous control returns on the genuine received evaluator state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : ∀ u, il.Image (previous u) il.count (dir u))
variable (cap : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) v ≤ ar.header.blocks*(ar.h*ar.b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
include rows interval cap in
/-- The four deterministic stages return simultaneously from the recovered
selector and endpoint assignment exactly when both padding pins vanish at
every unused physical slot. The witness consists of the real team traces,
register banks and complete memories passed to the private report program.
Its control inputs are derived here from the earlier routing and profile
producer words on the same native execution. -/
theorem SharedWriters.controls_iff_pins (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    {controls broadcast width : ℕ} {rr rt : Fin (R+1) → Bank w} {initial last : Fin (R+1) → Memory w}
    {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory ar.n width (H u).pub (H u).macros (rr u) (initial u) (es u) (rt u) (last u))
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=ar.records)
    (source : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (fields : ∀ u, il.Fields (previous u)) (atFrame : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns ar il.frame il (previous u)) (widths : il.widths=ar.widthBase)
    (low : ∀ u z, z<ar.publicBase → dir u z=readings (initial u) z)
    (entry : ∀ u, NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (dir u))
      (readings (initial u)) (readings (W u).dataInput))
    (fixed : ∀ u, CubeAllocation.HostPointers ar il.frame (readings (initial u)))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : Fin (R+1) → ℕ → ℕ}
    (header : ∀ u, Header il.frame geoOrigin ar.cables ar.cells J (readings (initial u)))
    (image : ∀ u, Image geoFields old live x geoOrigin (geometry u))
    (previousGeo : ∀ u z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings (initial u) z=geometry u z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin (R+1) → Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : ∀ u, task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings (W u).dataInput))
    (controlWords : ∀ u (j : Fin 37), readings (W u).dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : ∀ u, BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner (bundleHeader u) (readings (W u).dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner (bundleHeader u)
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (∀ slot ∉ Set.range (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap),
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) false slot=false ∧
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) true slot=false) := by
  intro program
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID geoFields il (previous u) (dir u)
    (rows u) (interval u) cap symbols handoff receipt u (W u) (ready u) (records u) (source u) (fit u) (fields u) (atFrame u)
    (space u) widths (low u) (entry u) (fixed u) rep codes fieldRoom supplyRoom (header u) (image u) (previousGeo u) start before
    task arena bundleOwner (bundleHeader u) (openFields u) (controlWords u) openRoom bank (sort u) first payload
  obtain ⟨banks,headers⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
  exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) cap program F.pub F.macros F.finalRegs F.output
    (fun u => (localData u).2.1) banks headers

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end
end
