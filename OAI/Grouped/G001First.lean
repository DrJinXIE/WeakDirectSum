module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import Lean
public import OAI.Grouped.G008
public import OAI.Compact.P044
public import OAI.Grouped.G002
public import OAI.Compact.P005
public import OAI.Fused.B0076x4
public import OAI.Compact.P004
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Grouped.G019
public import OAI.Grouped.G014
public import OAI.Grouped.G021
public import OAI.Grouped.G013
public import OAI.Grouped.G011
public import OAI.Fused.B0285x1
public import OAI.Grouped.G009
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import OAI.Computability.StackProofs
public import OAI.Grouped.G006
public import OAI.Grouped.G017
public import OAI.Grouped.G004
public import OAI.Compact.P027
public import OAI.Compact.P002
public import OAI.Fused.B0022
public import OAI.Grouped.G012
public import OAI.Compact.P015
public import OAI.Grouped.G016
public import OAI.Grouped.G018
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.Compact.P025
public import OAI.Compact.P031
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

-- CLEAN MODULE OAI.Computability.BorderVNP.DiagonalReportOpeningDomainTerm
section


/-! # Quantifying the returned team histories of a report opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Bind the operands of a physical opening test and name its proposition at those
operands. This retains the original dependent types when the opening is available
only at one exterior, ownership scan and report return. -/
syntax "atReportOpening% " term:max " with " ident+ " asOpening% " ident " => " term : term

elab_rules : term
  | `(atReportOpening% $test with $ids:ident* asOpening% $atReturn => $body) => do
    let opening ← elabTerm test (some (mkSort .zero))
    let rec bind (index : Nat) (current : Expr) : TermElabM Expr := do
      if h : index < ids.size then
        let .forallE _ domain tail info ← whnf current | throwError "expected a physical opening operand"
        withLocalDecl ids[index].getId info domain fun value => do
          let result ← bind (index+1) (tail.instantiate1 value)
          mkLambdaFVars #[value] result
      else
        withLetDecl atReturn.getId (mkSort .zero) current fun point => do
          let result ← elabTerm body none
          mkLetFVars #[point] result
    bind 0 opening

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- CLEAN MODULE OAI.Compact.P060
section


-- ORIGINAL MODULE OAI.Fused.B0257x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewPhysicalVolume
section
/-! # Physical partner-rank cables in Proposition 7.2

At one initial site of one team, the ordered intervals for the actual
processor and skipped partner rank use at most four public cable records
and at most one block of bit incidences. After the epochs, each exterior
bit contributes at most one unit of intercell width regardless of which
cells received its two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped Classical


variable {R r : ℕ} (literal stride link g : ℕ)

/-- Positive intervals add at most four public exterior descriptors per site and copy. -/
theorem physical_ends_per_block (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (u : Fin (R+1)) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (fieldStart (r := r) literal stride link) g link =>
      fieldBlock literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  exact ends_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg small u s

/-- The sum of the widths of all exterior ends at one site fits its real block. -/
theorem physical_width_per_block (fits : R*link ≤ stride) (hg : 0 < g) (u : Fin (R+1)) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (fieldStart (r := r) literal stride link) g link //
      fieldBlock literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  exact width_per_block (ends := physicalEnds R r) (literal := literal) (stride := stride) (link := link) (g := g)
    fits hg u s

/-- Counting both ends of each physical exterior bit gives exactly the per-team
link incidence summed over the teams. -/
theorem twice_physical_width :
    2 * (∑ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, pieceWidth _ _ c) =
      (R+1)*(r*R*link) := by
  have h := Fintype.card_congr (endpointEquiv R)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
  rw [sum_pieceWidth,Fintype.card_prod,Fintype.card_fin]
  calc
    2 * (Fintype.card (Routing.Block (R+1)) * r * link) =
      (2 * Fintype.card (Routing.Block (R+1))) * r * link := by ring
    _ = _ := by rw [h]; ring

variable {D : ℕ} {P Free : Type} {N : Network D P (fun _ => 1)}
variable (B : Bundle N Free (Pieces (fieldStart (R := R) (r := r) literal stride link) g link)
    (pieceWidth _ _))

/-- Exact bound on the two kinds of exterior cable records at a concrete initial
block, even when the endpoint carrying the corresponding fine input is renamed. -/
theorem Bundle.physical_endRecords (block : N.Site → Fin (R+1) × ℕ)
    (stored : ∀ c a, block (B.endpoint c a) = fieldBlock literal stride link g c a)
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : Fin (R+1)) (s : ℕ)
    (expanded : Bool) :
    B.endRecords expanded (fun v => block v = (u,s)) ≤ 4 + if expanded then g else 0 := by
  let A := Bool × Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let pred (x : A) := fieldBlock literal stride link g x.2 x.1 = (u,s)
  have he : B.endRecords expanded (fun v => block v = (u,s)) =
      ∑ x : {x : A // pred x}, recordCost expanded (pieceWidth _ _ x.val.2) := by
    unfold Bundle.endRecords testedWidth
    simp only [stored]
    rw [← sum_filter]
    apply sum_subtype (p := pred)
    intro x
    simp only [mem_filter,mem_univ,true_and,pred]
  have hc := physical_ends_per_block (r := r) literal stride link g fits hg small u s
  have hw := physical_width_per_block (r := r) literal stride link g fits hg u s
  rw [he]
  have hn : Fintype.card {x : A // pred x} ≤ 4 := by simpa only [Fintype.card_subtype] using hc
  cases expanded
  · change (∑ _ : {x : A // pred x}, (1 : ℕ)) ≤ 4 + 0
    simpa only [sum_const,card_univ,nsmul_one,Nat.cast_id,Nat.add_zero] using hn
  · change (∑ x : {x : A // pred x}, (1 + pieceWidth _ _ x.val.2)) ≤ 4 + g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hn hw

/-- When the shortened internal cables fit the normalized budget and each team's
physical exterior incidence fits `X₀`, all intercell cables fit the bound of
Proposition 7.2(i). -/
theorem Bundle.physical_intercell_le {C : Type*} (cell : N.Site → C) (X₀ : ℕ)
    (inside : intercellWidth N cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    intercellWidth B.layout cell ≤ 2*(R+1)*X₀ := by
  have h := twice_physical_width (R := R) (r := r) literal stride link g
  have hb := Nat.mul_le_mul_left (R+1) exterior
  have hi := B.intercell_le cell
  rw [show 2*(R+1)*X₀ = 2*((R+1)*X₀) by ring]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewGlobalRecords
section
/-! # Total number of live exterior cable descriptors

The half-open address ranges of all processors fit inside the initial site
blocks. Counting the records in each block counts every occupied interval
twice, once at each of its ordered ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {R r : ℕ} (literal stride link g : ℕ)

/-- The site block of each stored end exists inside the public array of sites. -/
theorem fieldBlock_lt (V : ℕ) (hg : 0 < g) (fit : literal + R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link) (a : Bool) :
    (fieldBlock literal stride link g c a).2 < V := by
  let j : Fin (pieceWidth _ _ c) := ⟨0,pieceWidth_pos _ _ c⟩
  rw [fieldBlock_bit literal stride link g c a j]
  apply (Nat.div_lt_iff_lt_mul hg).mpr
  have h₁ := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 a).isLt)
  have h₂ := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt c.1.2.isLt)
  have h₃ := (pieceOffset _ _ c j).isLt
  rw [Nat.succ_mul] at h₁ h₂
  omega

/-- The true number of occupied cable intervals is at most twice the total
number of initial sites across the teams. -/
theorem physical_pieces_le (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal + R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Fintype.card (Pieces (fieldStart (R := R) (r := r) literal stride link) g link) ≤ 2*((R+1)*V) := by
  let C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link
  let addr (x : Bool × C) := fieldBlock literal stride link g x.2 x.1
  let loc (x : Bool × C) : Fin (R+1) × Fin V :=
    ((addr x).1,⟨(addr x).2,fieldBlock_lt _ _ _ _ V hg fit room x.2 x.1⟩)
  have iff (x : Bool × C) (y : Fin (R+1) × Fin V) : loc x = y ↔ addr x = (y.1,y.2.val) := by
    constructor
    · rintro rfl; rfl
    · intro h
      have ht := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact Prod.ext ht (Fin.ext hs)
  have hs (y : Fin (R+1) × Fin V) : (univ.filter fun x => loc x = y).card ≤ 4 := by
    simp only [iff]
    exact physical_ends_per_block (r := r) literal stride link g (by omega) hg small y.1 y.2.val
  have h : (∑ y : Fin (R+1) × Fin V, (univ.filter fun x => loc x = y).card) = 2*Fintype.card C := by
    simpa using sum_card_fiberwise_eq_card_filter (univ : Finset (Bool × C)) univ loc
  have hz := sum_le_sum fun y (_ : y ∈ univ) => hs y
  rw [h] at hz
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hz
  change Fintype.card C ≤ _
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewScale
section
/-! # Exterior interval widths for the actual initial product cover

For the team count and initial depth chosen in §7.1, a consecutive site
block fits inside either the literal or a single physical exterior field.
The threshold is uniform over every positive processor count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

/-- Exterior field widths from the manuscript's floor division automatically
meet the per-team incidence bound used in the sewn intercell estimate. -/
theorem physical_exterior_le (ξ : ℝ) (R r n : ℕ) :
    r*R*link ξ (R+1) n ≤ exterior ξ r n := by
  simpa only [exterior,Nat.add_sub_cancel,Nat.mul_assoc] using
    Nat.mul_le_mul_left r (exterior_links_le ξ (R+1) n)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFourSlot
section
/-! # Inverse addresses in the four-slot exterior directory

An occupied interval selects one of the two probes in the low team's
site block and one of the two possible blocks at the high team. Reading
that address recovers its physical team, processor, field rank, remote
block, starting offset and width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open scoped Classical

variable {R r literal stride link g : ℕ}
abbrev C := Pieces (fieldStart (R := R) (r := r) literal stride link) g link

/-- The first probe owns a repeated local field. -/
def rightProbe (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  let A := fieldStart literal stride link c.1 false
  decide (¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link))

/-- The first block at the partner is measured from the local clipped field start. -/
def remoteBase (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : ℕ :=
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  (B+(c.2.val.1*g-A))/g

/-- The other selector distinguishes the two possible blocks at the partner. -/
def nextBlock (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) : Bool :=
  decide (c.2.val.2 ≠ remoteBase c)

/-- Addresses are allocated at the low team and at the initial block of that end. -/
def index (V : ℕ) (hg : 0 < g) (fit : literal+R*link ≤ stride) (room : r*stride ≤ V*g)
    (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g)) :
    Fin (R+1) × Fin V × (Bool × Bool) :=
  (c.1.1.val.1,⟨c.2.val.1,fieldBlock_lt _ _ _ _ V hg fit room c false⟩,rightProbe c,nextBlock c)

private theorem lowRanks (b : Routing.Block (R+1)) :
    b.val.1.val ≤ (fieldRank b false).val ∧
      (fieldRank b false).val+1 = b.val.2.val ∧ (fieldRank b true).val = b.val.1.val := by
  have h : b.val.1.val < b.val.2.val := b.property
  change b.val.1.val ≤ (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1) ∧
    (if b.val.2.val < b.val.1.val then b.val.2.val else b.val.2.val-1)+1 = b.val.2.val ∧
    (if b.val.1.val < b.val.2.val then b.val.1.val else b.val.1.val-1) = b.val.1.val
  rw [ite_eq_right (not_lt_of_gt h),ite_eq_left h]
  omega

variable (c : C (R := R) (r := r) (literal := literal) (stride := stride) (link := link) (g := g))

/-- Reading the inverse address gives exactly the nonempty, ordered physical
cable interval, including its two actual endpoint names. -/
theorem row_index (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride) :
    row R r literal stride link g c.1.1.val.1.val c.2.val.1 (rightProbe c) (nextBlock c) =
      ⟨true,c.1.2.val,(fieldRank c.1.1 false).val,c.1.1.val.2.val,c.2.val.2,
        (pieceBounds _ _ c).1,pieceWidth _ _ c⟩ := by
  let A := fieldStart literal stride link c.1 false
  let B := fieldStart literal stride link c.1 true
  let i := pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  change (A+i.val)/g = c.2.val.1 at hl
  change (B+i.val)/g = c.2.val.2 at hr
  let x := c.2.val.1*g + if rightProbe c then g-1 else 0
  have hm : A ≤ x ∧ x < A+link := probe_mem hg small i.isLt hl
  have hd := decode_probe c.1.2 (fieldRank c.1.1 false) x (hg.trans_le small) fit hm
  have ho := remote_eq (B := B) hg hl
  rw [hr] at ho
  change c.2.val.2 = remoteBase c ∨ c.2.val.2 = remoteBase c+1 at ho
  have hnext : remoteBase c+(nextBlock c).toNat = c.2.val.2 := by
    rcases ho with h | h
    · simp [nextBlock,h]
    · simp [nextBlock,h]
  obtain ⟨hu,hpartner,hother⟩ := lowRanks c.1.1
  have hA : c.1.2.val*stride+literal+(fieldRank c.1.1 false).val*link = A := rfl
  have hB : c.1.2.val*stride+literal+c.1.1.val.1.val*link = B := by
    change _ = c.1.2.val*stride+literal+(fieldRank c.1.1 true).val*link
    rw [hother]
  have dup : rightProbe c = false ∨ ¬(A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link) := by
    by_cases hit : A ≤ c.2.val.1*g ∧ c.2.val.1*g < A+link
    · exact Or.inl (decide_eq_false (not_not_intro hit))
    · exact Or.inr hit
  have hremote : (B+(c.2.val.1*g-A))/g + (nextBlock c).toNat = c.2.val.2 := hnext
  have hcut := bounds_piece c
  change bounds A B g link c.2.val.1 c.2.val.2 = pieceBounds _ _ c at hcut
  have hwidth := pieceWidth_eq_bounds _ _ hg c
  have hpos := pieceWidth_pos _ _ c
  have hlt : (pieceBounds _ _ c).1 < (pieceBounds _ _ c).2 := by omega
  dsimp only [x] at hd
  dsimp only [row]
  simp only [hd.1,hd.2.2,hA,hB,hremote,hcut,hd.2.1,hu,dup,hlt,c.1.2.isLt,(fieldRank c.1.1 false).isLt,
    hpartner,← hwidth,true_and,decide_true]

/-- Two live intervals cannot occupy the same address, even when some of the
four padded candidates are empty. -/
theorem index_injective (V : ℕ) (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) :
    Function.Injective (index (R := R) (r := r) V hg fit room) := by
  intro a b h
  have ht := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.1) h
  have hs := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) => x.2.1.val) h
  have he := congrArg (fun x : Fin (R+1) × Fin V × (Bool × Bool) =>
    row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2) h
  change row _ _ _ _ _ _ a.1.1.val.1.val a.2.val.1 (rightProbe a) (nextBlock a) =
    row _ _ _ _ _ _ b.1.1.val.1.val b.2.val.1 (rightProbe b) (nextBlock b) at he
  rw [row_index a hg small fit,row_index b hg small fit] at he
  have hproc := congrArg Row.proc he
  have hpartner := congrArg Row.partner he
  have hremote := congrArg Row.remote he
  rcases a with ⟨⟨⟨⟨u,v⟩,hu⟩,i⟩,⟨⟨s,t⟩,h₁⟩⟩
  rcases b with ⟨⟨⟨⟨u',v'⟩,hv⟩,j⟩,⟨⟨s',t'⟩,h₂⟩⟩
  change u = u' at ht
  change s = s' at hs
  change t = t' at hremote
  change v.val = v'.val at hpartner
  change i.val = j.val at hproc
  obtain rfl := Fin.ext hpartner
  obtain rfl := Fin.ext hproc
  subst u'; subst s'; subst t'
  rfl

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewFourSlotLive
section
/-! # The live four-slot addresses are exactly the occupied exterior intervals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

open Finset

variable {R r literal stride link g V : ℕ}

/-- Every positive row decoded at a padded four-slot address is the genuine
ordered interval between its two actual team blocks, and encodes back to
the same address. -/
theorem exists_index_of_live (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (team : Fin (R+1)) (site : Fin V) (right next : Bool)
    (live : (row R r literal stride link g team.val site.val right next).live = true) :
    ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link,
      index V hg fit room c = (team,site,right,next) := by
  let base := site.val*g
  let x := base + if right then g-1 else 0
  let p := x/stride
  let col := x%stride
  let k := (col-literal)/link
  let A := p*stride+literal+k*link
  let B := p*stride+literal+team.val*link
  let firstRemote := (B+(base-A))/g
  let m := firstRemote+next.toNat
  let cut := bounds A B g link site.val m
  change decide (p<r ∧ literal≤col ∧ k<R ∧ team.val≤k ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2) = true at live
  obtain ⟨hp,hl,hk,ht,hdup,hcut⟩ := of_decide_eq_true live
  let high : Fin (R+1) := ⟨k+1,by omega⟩
  let b : Routing.Block (R+1) := ⟨(team,high),show team.val < k+1 by omega⟩
  let f : Routing.Block (R+1) × Fin r := (b,⟨p,hp⟩)
  have loRank : (fieldRank b false).val = k := by
    change (if high.val < team.val then high.val else high.val-1) = k
    dsimp [high]
    rw [ite_eq_right (by omega)]
  have hiRank : (fieldRank b true).val = team.val := by
    change (if team.val < high.val then team.val else team.val-1) = team.val
    rw [ite_eq_left (show team.val < high.val from b.property)]
  let st := fieldStart (R := R) (r := r) literal stride link
  have hA : st f false = A := by
    change p*stride+literal+(fieldRank b false).val*link = _
    rw [loRank]
  have hB : st f true = B := by
    change p*stride+literal+(fieldRank b true).val*link = _
    rw [hiRank]
  have bitLt : cut.1 < link := hcut.trans_le (Nat.min_le_left _ _)
  let bit : Fin link := ⟨cut.1,bitLt⟩
  have hpair : blockPair st g f bit = (site.val,m) := by
    have h := (mem_bounds_iff (A := A) (B := B) (s := site.val) (t := m) hg bitLt).mp ⟨le_rfl,hcut⟩
    simpa only [blockPair,hA,hB,bit] using Prod.ext h.1 h.2
  let c : Pieces st g link := ⟨f,⟨(site.val,m),mem_image.mpr ⟨bit,mem_univ _,hpair⟩⟩⟩
  have hraw : A ≤ x ∧ x < A+link := mem_decoded (hg.trans_le small) hl
  have hright : rightProbe c = right := by
    change decide (¬(st f false ≤ base ∧ base < st f false+link)) = right
    rw [hA]
    cases right
    · have hx : x = base := by simp [x]
      rw [hx] at hraw
      simp [hraw]
    · have hn : ¬(A≤base ∧ base<A+link) := hdup.resolve_left (by decide)
      simp [hn]
  have hbase : remoteBase c = firstRemote := by
    change (st f true+(site.val*g-st f false))/g = _
    rw [hA,hB]
  have hnext : nextBlock c = next := by
    change decide (m ≠ remoteBase c) = next
    rw [hbase]
    cases next <;> simp [m]
  refine ⟨c,?_⟩
  change (team,site,rightProbe c,nextBlock c) = _
  rw [hright,hnext]

/-- The four-slot reader's live flag recognizes exactly the image of the injective
address map of occupied intervals. -/
theorem row_live_iff (hg : 0 < g) (small : g ≤ link) (fit : literal+R*link ≤ stride)
    (room : r*stride ≤ V*g) (x : Fin (R+1) × Fin V × (Bool × Bool)) :
    (row R r literal stride link g x.1.val x.2.1.val x.2.2.1 x.2.2.2).live = true ↔
      ∃ c : Pieces (fieldStart (R := R) (r := r) literal stride link) g link, index V hg fit room c = x := by
  constructor
  · exact exists_index_of_live hg small fit room x.1 x.2.1 x.2.2.1 x.2.2.2
  · rintro ⟨c,rfl⟩
    exact congrArg Row.live (row_index c hg small fit)

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewOrdinal
section
/-! # Stable public row ordinals of all four-slot exterior cable candidates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- The two probe bits are stored in high/low order. -/
def bitPair : Bool × Bool ≃ Fin 4 :=
  (Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv

/-- Row-major ordering with the team varying slowest and the probe bits fastest. -/
def slotOrdinal (teams sites : ℕ) : (Fin teams × Fin sites × (Bool×Bool)) ≃ Fin (4*teams*sites) :=
  (((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) bitPair).trans finProdFinEquiv)).trans
    finProdFinEquiv).trans (finCongr (by ring)))

/-- Numeric form of the stable ordinal. -/
theorem slotOrdinal_val {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    (slotOrdinal teams sites (u,s,a,b)).val = (u.val*sites+s.val)*4 + 2*a.toNat + b.toNat := by
  cases a <;> cases b <;> change _ + (sites*4)*u.val = _ <;>
    simp [bitPair,finTwoEquiv,finProdFinEquiv] <;> ring

/-- The stable exterior directory is appended after the fixed old cable rectangle. -/
def appendedSlot (old teams sites : ℕ) (x : Fin teams × Fin sites × (Bool×Bool)) : Fin (old+4*teams*sites) :=
  Fin.natAdd old (slotOrdinal teams sites x)

/-- Decoding by quotient and remainder returns the original team, site and both probes. -/
theorem appendedSlot_decode (old : ℕ) {teams sites : ℕ} (u : Fin teams) (s : Fin sites) (a b : Bool) :
    let idx := (appendedSlot old teams sites (u,s,a,b)).val - old
    idx/4/sites = u.val ∧ idx/4%sites = s.val ∧ idx%4/2 = a.toNat ∧ idx%4%2 = b.toNat := by
  have hs : 0 < sites := Nat.zero_lt_of_lt s.isLt
  dsimp only
  have addr : (appendedSlot old teams sites (u,s,a,b)).val = old+(slotOrdinal teams sites (u,s,a,b)).val := rfl
  rw [addr,Nat.add_sub_cancel_left,slotOrdinal_val]
  have digit : 2*a.toNat+b.toNat < 4 := by cases a <;> cases b <;> decide
  have parts : (2*a.toNat+b.toNat)/2 = a.toNat ∧ (2*a.toNat+b.toNat)%2 = b.toNat := by
    cases a <;> cases b <;> decide
  rw [Nat.add_assoc,Nat.mul_comm _ 4,Nat.mul_comm u.val sites]
  simp only [Nat.mul_add_div (by decide : 0 < 4),Nat.div_eq_of_lt digit,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt digit,Nat.mul_add_div hs,Nat.div_eq_of_lt s.isLt,Nat.mod_eq_of_lt s.isLt,
    parts.1,parts.2,true_and]

/-- Each physical nonempty interval has its actual unique row in the appended
directory. All reserved probe positions fit even when no interval occupies them. -/
def pieceOrdinal {R r literal stride link g : ℕ} (old sites : ℕ) (hg : 0 < g)
    (small : g ≤ link) (fit : literal+R*link ≤ stride) (room : r*stride ≤ sites*g) :
    Pieces (fieldStart (R := R) (r := r) literal stride link) g link ↪ Fin (old+4*(R+1)*sites) where
  toFun c := appendedSlot old (R+1) sites (index sites hg fit room c)
  inj' := by
    intro a b eq
    apply index_injective sites hg small fit room
    apply (slotOrdinal (R+1) sites).injective
    apply Fin.ext
    have h := congrArg Fin.val eq
    change old+_ = old+_ at h
    exact Nat.add_left_cancel h

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellSourceTableBounds
section
/-! # Fixed local table sizes of the actual finite-field and crossing boxes

The high-degree polynomial used to print an individual factor is applied to
its local tuple. The degree-three input sites have at most eight entries, and
the paid crossing bank uses the fixed lane dimension of its chosen template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {F : Type*} [Fintype F]

/-- The finite-field row reader emitted by a degree-three original site has
at most eight key wires and eight actual stored scalar IDs. -/
theorem factor_tableBound (table : N.Tables F) (s : N.Site) (h : Fintype.card (Lane N s) ≤ 3) :
    (factor N table s).TableBound 8 := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  exact ⟨ha.trans (by decide),hr⟩

/-- The actual scalar fields of a finite-field leaf lie in the fixed one-copy
wire and field enumerations. -/
theorem factor_fields (table : N.Tables F) (s : N.Site) {U : ℕ}
    (h : Fintype.card (Lane N s) ≤ 3) (h₈ : 8 ≤ U)
    (hw : Fintype.card (Wire N) ≤ U) (hf : Fintype.card F ≤ U) :
    Packet.FactorFields (factor N table s) U := by
  obtain ⟨ha,hr⟩ := literal_size N table s h
  refine ⟨⟨⟨ha.trans (by omega),hr.trans h₈⟩,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((wireNumber N (wire N s ((Fintype.equivFin (Lane N s)).symm j))).isLt.le).trans hw
  · intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact ((Fintype.equivFin F (row N table s j.val)).isLt.le).trans hf

namespace Copies

/-- Every stored factor in the actual bottom-bundle packet is a degree-three
input-site table. Multiplicity and stride do not affect this assertion. -/
theorem stored_tableBound (sites : List N.Site) (table : N.Tables F) (copies w : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    ∀ fs ∈ (directory N sites table copies w).boxes, ∀ f ∈ fs, f.TableBound 8 := by
  intro fs hs f hf
  change fs ∈ [sites.map (factor N table)] at hs
  rw [List.mem_singleton] at hs
  subst fs
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
  exact factor_tableBound N table s (h s hs)

/-- A concrete upper bound for every scalar in the encoded finite-field
bottom-bundle packet, including all report-bit addresses. -/
noncomputable def rawLimit (sites : List N.Site) (copies w privateWires : ℕ) (F : Type*) [Fintype F] :=
  privateWires + sites.length + copies + Fintype.card (Wire N) + Fintype.card F + w +
    width N copies + Fintype.card F*w + 8

/-- The actual sparse packet meets the raw field bound, with the complete
original data stored once even for an empty or zero-copy bundle. -/
theorem rawFields (sites : List N.Site) (table : N.Tables F) (copies w privateWires : ℕ)
    (h : ∀ s ∈ sites, Fintype.card (Lane N s) ≤ 3) :
    Packet.RawFields (directory N sites table copies w) privateWires (rawLimit N sites copies w privateWires F) := by
  let U := rawLimit N sites copies w privateWires F
  have h₈ : 8 ≤ U := by dsimp [U,rawLimit]; omega
  have hw : Fintype.card (Wire N) ≤ U := by dsimp [U,rawLimit]; omega
  have hf : Fintype.card F ≤ U := by dsimp [U,rawLimit]; omega
  refine ⟨by dsimp [rawLimit]; omega, ?_, ?_, ?_, ?_⟩
  · simp only [directory,List.length_cons,List.length_nil,List.length_ofFn]
    exact ⟨by omega,by omega,hf⟩
  · intro fs hs
    change fs ∈ [sites.map (factor N table)] at hs
    rw [List.mem_singleton] at hs
    subst fs
    refine ⟨by simp only [List.length_map]; dsimp [rawLimit]; omega,?_⟩
    intro f hmem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hmem
    exact factor_fields N table s (h s hs) h₈ hw hf
  · intro r hr
    change r ∈ [.box 0 0 copies (Fintype.card (Wire N))] at hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨trivial,Nat.zero_le _,Nat.zero_le _,by dsimp [rawLimit]; omega,hw⟩
  · intro bs hb
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp hb
    refine ⟨by simp only [List.length_ofFn]; dsimp [rawLimit]; omega,?_⟩
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    have ht := claimAddress_lt N copies w v i
    dsimp [rawLimit]
    omega

end Copies
end FieldDirectory

namespace Crossing.CellBox

open CellSparse

variable {D d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

omit [Fintype P] in
/-- A fixed paid crossing template uses at most the larger of its lane count
and its complete one-copy table of binary entries. -/
theorem factor_tableBound (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) :
    (factor N id v order addr).TableBound (max d (2^d)) := by
  simp only [factor,Factor.TableBound,rows,List.length_ofFn]
  exact ⟨le_max_left ..,le_max_right ..⟩

omit [Fintype P] in
/-- The sparse crossing bank stores exactly one fixed-arity private factor. -/
theorem bank_stored_tableBound {A : ℕ} (N : Fin A → Network D P bits) (p : Fin A → ℕ)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d) (id : ∀ t, (N t).Tables ℕ) :
    ∀ fs ∈ (bankDirectory N p a v order id).boxes, ∀ f ∈ fs, f.TableBound (max d (2^d)) := by
  intro fs hfs f hf
  simp only [bankDirectory,directory,List.mem_singleton] at hfs
  subst fs
  rw [List.mem_singleton] at hf
  subst f
  exact factor_tableBound _ _ _ _ _

end Crossing.CellBox

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0304a
section


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputTable
section
/-! # Native output of a typed geometry table

After the shared gate program has populated its valuation bank, the compiled
reference directory supplies the operands of the guard and the gather. A
valid frame returns its output words and a false validity flag rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM

variable {o b w u v : ℕ}

/-- Exact number of temporary one-word bits written for the complete geometry output. -/
theorem chunks_flatten_length {σ : Type*} (t : Table σ o b) (x : σ → Bool) :
    (chunks t x).flatten.length = o*b := by
  rw [List.length_flatten,
    List.map_eq_replicate_iff.mpr (chunk_width t x), List.sum_replicate_nat, chunks_length]

private theorem base_le_address {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    base ≤ address base r := by
  cases r with
  | const b => simp [address]
  | var i => cases i <;> simp [address] <;> omega
  | gate i => simp [address,gateBase]; omega

/-- Each gathered output is a constant, input or gate inside the shared valuation bank. -/
theorem outputPairs_address_range (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    base ≤ p.1 ∧ p.1 < gateBase base u v + t.size := by
  refine ⟨?_,outputPairs_address_lt base t x p hp⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact base_le_address base r

/-- A valid typed table returns the specified packed words after exactly the native output
tick count. Either ordering of the temporary buffer and the valuation bank is allowed. -/
theorem table_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (count : l.count = o) (width : l.width = b)
    (fit : l.Fits w) (loaded : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w)
    (disjoint : l.temp+o*b ≤ base ∨ gateBase base u v + t.size ≤ l.temp)
    (valid : validBit t (Sum.elim x y) = true) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l (chunks t (Sum.elim x y))) := by
  obtain ⟨ref,bit,src⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [valid] at bit
  refine code_runs pub mac s m l (address base t.valid) (outputPairs base t _) (chunks t _) fit loaded hb
    ((address_lt base t.valid).trans_le bound) ref bit src ?_ (outputPairs_bits ..)
    ((chunks_length ..).trans count.symm) (fun bs h => (chunk_width t _ bs h).trans width.symm)
  intro p hp
  obtain ⟨lo,hi⟩ := outputPairs_address_range base t _ p hp
  rw [count,width]
  exact disjoint.elim (fun h => .inr (h.trans lo)) (fun h => .inl (hi.trans_le h))

/-- If the typed validity reference evaluates to false, the native output interpreter
rejects before either write loop. This holds for every event trace and final state. -/
theorem table_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (fit : l.Fits w) (loaded : l.loaded pub m)
    (hb : (pub 0).val+108 < 2^w) (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w) (invalid : validBit t (Sum.elim x y) = false)
    {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨ref,bit,_⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [invalid] at bit
  have hr := fit.refsEnd
  exact invalid_no_run pub mac s m l (address base t.valid) loaded hb (by omega)
    ((address_lt base t.valid).trans_le bound) ref bit

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryOutputStaged
section
/-! # Complete native geometry frame evaluation

A single literal packet supplies the gate table, input addresses and all output
references. The machine evaluates the shared table once, checks its validity
wire, and packs every selected word. Geometry inputs are public, so the
returning execution is unique even on arbitrary ambient choice tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Count the words encoding the header, program, input list, and output directory. -/
def packetCount (u k o b : ℕ) : ℕ := 6+3*k+u+(o*b+1)

/-- The whole geometry stage on the ordinary native ISA. -/
def staged : Code := .seq GeometryAdvicePrepare.stage code

/-- Exact cost including unpacking, shared gate evaluation, and output scatter. -/
def stagedTicks (w u k o b : ℕ) : ℕ :=
  GeometryAdvicePrepare.stageTicks u k (packetCount u k o b) w + ticks o b

/-- The instruction bound charges each literal bit, gate, query bit and output bit. -/
theorem stagedTicks_le (w u k o b : ℕ) : stagedTicks w u k o b ≤
    8*packetCount u k o b*(w+1) + 7*u + 14*k + 15*o*(b+1) + 97 := by
  have hp := DiagonalTallyBits.ticks_le (packetCount u k o b) w
  have hs := ticks_le o b
  unfold stagedTicks GeometryAdvicePrepare.stageTicks GeometryAdvicePrepare.prepareTicks
  omega

/-- The concrete placements used by the two stages. -/
structure Placement (pub : Arg → Word w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) : Prop where
  /-- All input and program bytes fit the staging layout. -/
  input : GeometryAdvicePrepare.Layout base start dense src t.size w (packetCount u t.size o b)
  /-- Output packing uses a bounded and disjoint workspace. -/
  output : l.Fits w
  /-- One result word for each requested output. -/
  count : l.count = o
  /-- The declared word width is the geometry pin width. -/
  width : l.width = b
  /-- The output references follow the ordinary gate and input packet. -/
  directory : l.refs = start+(6+3*t.size+u)
  /-- The temporary gather cannot overwrite any output source. -/
  temporary : l.temp+o*b ≤ base ∨ gateBase base u 0+t.size ≤ l.temp
  /-- The complete geometry header fits in physical address space. -/
  frameFit : (pub 0).val+108 < 2^w
  /-- Each output header field survives packet materialization and gate evaluation. -/
  frameOutside : ∀ i, 104 ≤ i → i ≤ 108 →
    ((pub 0).val+i < base ∨ gateBase base u 0+t.size ≤ (pub 0).val+i) ∧
    ((pub 0).val+i < start ∨ start+packetCount u t.size o b ≤ (pub 0).val+i)

/-- The packed gate and output advice and the input query exist at real memory addresses. -/
structure Input (pub : Arg → Word w) (m : Memory w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The first packer reads its four true frame words. -/
  packFrame : GeometryAdvicePrepare.frame98 pub m dense start (packetCount u t.size o b)
  /-- The output processor reads its five true frame words. -/
  outputFrame : l.loaded pub m
  /-- The delivered literal packet holds the gate records and the appended output directory. -/
  bits : DiagonalTallyBits.WordsAt m dense
    ((payload w base start t.circuit src ++ referenceWords w base t).map BurstRAM.wordBits)
  /-- The indirect input list points to the actual query bits. -/
  sources : ∀ i, m (src i) = wordBit w (x i)

/-- The complete output array and all memory outside the four writable intervals. -/
structure Result (m mz : Memory w) (l : Layout) (base start : ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- Packed word values agree with the original high-to-low geometry bit numbering. -/
  words : ∀ i : Fin o, mz (l.dest+i.val) =
    word w (ParseBatchSort.value fun j => (t.bit i j).read id (Sum.elim x Fin.elim0)
      (t.program.run (Sum.elim x Fin.elim0)))
  /-- Valuations, packet words, gather bits and packed outputs are the sole mutable regions. -/
  outside : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
    (a < start ∨ start+packetCount u t.size o b ≤ a) →
    (a < l.temp ∨ l.temp+o*b ≤ a) → (a < l.dest ∨ l.dest+o ≤ a) → mz a = m a

private theorem stage_inputs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    ∃ z mz, Exact pub mac GeometryAdvicePrepare.stage s m []
      (GeometryAdvicePrepare.stageTicks u t.size (packetCount u t.size o b) w) z mz ∧
      l.loaded pub mz ∧ Words mz l.refs (referenceWords w base t) ∧
      Knows base x Fin.elim0 (t.program.run (Sum.elim x Fin.elim0)) mz ∧
      ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
  obtain ⟨z,mz,r,_,_,known,packet,keep⟩ := GeometryAdvicePrepare.stage_runs pub mac s m base start dense src
    t.circuit x (referenceWords w base t)
    (by simpa [packetCount] using L.input) (by have := L.frameFit; omega)
    (by simpa [packetCount] using h.packFrame) h.bits h.sources
  have keep' : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
    simpa only [packetCount,referenceWords_length] using keep
  have field (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 108) : mz ((pub 0).val+i) = m ((pub 0).val+i) :=
    keep' _ (L.frameOutside i lo hi).1 (L.frameOutside i lo hi).2
  refine ⟨z,mz,by simpa only [packetCount,referenceWords_length] using r,?_,?_,known,keep'⟩
  · unfold Layout.loaded
    simp only [field 104 (by decide) (by decide),field 105 (by decide) (by decide),
      field 106 (by decide) (by decide),field 107 (by decide) (by decide),field 108 (by decide) (by decide)]
    exact h.outputFrame
  · simpa only [L.directory,payload_length] using (Words.append packet).2

/-- All geometrical words are obtained by native execution of the staged literal reader,
with no choices and a single gate scan for all result coordinates. -/
theorem staged_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (valid : validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ z mz, Exact pub mac staged s m [] (stagedTicks w u t.size o b) z mz ∧ Result m mz l base start t x := by
  obtain ⟨a,ma,pre,frame,refs,knows,keep⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  obtain ⟨z,run⟩ := table_runs pub mac a ma l base t x Fin.elim0 L.count L.width L.output frame
    L.frameFit refs knows fit L.temporary valid
  let ys := chunks t (Sum.elim x Fin.elim0)
  refine ⟨z,resultMemory ma l ys,?_,?_⟩
  · simpa only [staged,stagedTicks,L.count,L.width,List.nil_append] using pre.seq run
  · constructor
    · intro i
      exact (resultMemory_word ma l ys ⟨i.val,by simp [ys]⟩).trans
        (congrArg (word w) (chunk_value t _ i))
    · intro j hv hp ht hd
      exact (resultMemory_outside ma l ys j (by simpa [ys] using hd)
        (by simpa only [ys,chunks_flatten_length] using ht)).trans (keep j hv hp)

/-- A false validity bit admits no execution through the complete geometry stage.
The shared gate evaluator consumes zero private guesses on its unique returning path. -/
theorem staged_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (invalid : validBit t (Sum.elim x Fin.elim0) = false) {es z mz} :
    ¬ Runs pub mac staged s m es z mz := by
  obtain ⟨a,ma,⟨ds,pre,tr⟩,frame,refs,knows,_⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  intro r
  cases r with
  | atom atomic => cases atomic
  | seq first rest =>
    rename_i ds' z' m' fs
    obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := GeometryAdvicePrepare.stage) (by decide) pre first
      (tail := ds'.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact table_invalid_no_run pub mac _ _ l base t x Fin.elim0 L.output frame
      L.frameFit refs knows fit invalid rest

set_option maxRecDepth 4000 in
/-- On a valid packet, native execution accepts exactly the unique chronological
trace supplied by the returning no-choice path, including the previous value of each store. -/
theorem staged_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz n} (r : Runs pub mac staged s m es z mz) (tr : TraceOK es [] n)
    (tape : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some fs ↔
      fs = es ∧ tape = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := staged) (by decide)]
  constructor
  · rintro ⟨⟨_,_,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := unique_returns (c := staged) (by decide) r run
      (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨z,mz,r⟩,rfl⟩

/-- A native accepting event stream exists exactly when the circuit's validity
output is true, with all circuit inputs supplied by the shared placement. -/
theorem staged_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    (∃ tape es, TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some es) ↔
      validBit t (Sum.elim x Fin.elim0) = true := by
  constructor
  · rintro ⟨_,_,he⟩
    obtain ⟨⟨_,_,run⟩,_⟩ := (Code.execute_iff_runs (c := staged) (by decide)).mp he
    cases hflag : validBit t (Sum.elim x Fin.elim0) with
    | false => exact (staged_invalid_no_run pub mac s m l base start dense src t x L h hflag run).elim
    | true => rfl
  · intro hflag
    obtain ⟨_,_,⟨es,run,_⟩,_⟩ := staged_runs pub mac s m l base start dense src t x L h hflag
    exact ⟨_,es,run.execute⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceCharge
section
/-! # Accounting for the actual geometry packet and its native instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Packed word count: six operands, three words per gate, query addresses, the
validity reference, and one address per output bit. -/
def packetWords (k u o b : ℕ) := 6+3*k+u+(o*b+1)

/-- The serialized packet length in the actual literal bit representation. -/
theorem bits_length {u o b W : ℕ} (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (serialized (DiagonalResidueRAM.payload W base start t.circuit src ++
        GeometryOutput.referenceWords W base t)).length = packetWords t.size u o b*W := by
  simp [serialized_length,DiagonalResidueRAM.payload_length,packetWords]

/-- The combined native charge of literal-stripe reads, packet staging and output gathering. -/
def ticks (k u o b W : ℕ) :=
  beginStripe.slots + packetWords k u o b*W*(copyStripeBit.slots+1)+1 +
    GeometryAdvicePrepare.stageTicks u k (packetWords k u o b) W + GeometryOutput.ticks o b

/-- The live interpreter's cost, including serialization, is linear in the
number of wires times the machine word width. The upper bound permits the
four-gate AND/NOT expansion of each geometry frame gate. -/
theorem charge_le {g k u o b W : ℕ} (hk : k ≤ 4*g) (hb : 1 ≤ b) :
    ticks k u o b W + packetWords k u o b*W ≤ 3072*(g+u+o*b+1)*(W+1) := by
  let words := packetWords k u o b
  have hs := GeometryAdvicePrepare.stageTicks_le u k words W
  have ho := GeometryOutput.ticks_le o b
  have hinit : beginStripe.slots ≤ 100 := by decide
  have hbit : copyStripeBit.slots+1 = 10 := by decide
  have hrow : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have hwords : words ≤ 12*(g+u+o*b+1) := by unfold words packetWords; omega
  have charge : ticks k u o b W + words*W ≤ 256*words*(W+1) := by
    unfold ticks
    change beginStripe.slots + words*W*(copyStripeBit.slots+1)+1 +
      GeometryAdvicePrepare.stageTicks u k words W + GeometryOutput.ticks o b + words*W ≤ _
    rw [hbit]
    have hu : u ≤ words := by unfold words packetWords; omega
    have hk' : k ≤ words := by unfold words packetWords; omega
    have hob : o*b ≤ words := by unfold words packetWords; omega
    have seven : 7 ≤ words := by unfold words packetWords; omega
    nlinarith
  calc
    _ ≤ 256*words*(W+1) := charge
    _ ≤ 256*(12*(g+u+o*b+1))*(W+1) := by gcongr
    _ = _ := by ring

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

/-- The actual program prefix, two input cuts, three startup fields, site metadata
and the separate residue-advice bit all lie in this initial interval. -/
theorem prefix_le (p : UniversalMachine.Program) (args regs W : ℕ) {r n : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n) :
    entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤
      (UniversalMachine.programPrefix p).length + (args+regs+12)*W + 12*logWidth r n+16 := by
  obtain ⟨_,h₁,h₂⟩ := indexWidths hr hn
  unfold entryLiteral cutWidth setupWidth ProcessorSlots.prefixCapacity TeamContraction.Wires.frameWidth
  nlinarith

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.GeometryAdviceRate
section
/-! # Literal reserve and running time for the geometry advice

A fixed polynomial in the rounded address length can be absorbed in the
exponent gap between the input charge and the geometry clock. One eighth of
each literal suffices for its stripe, starting at one quarter. The processor
prefix and the private directory tail are both disjoint from this interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open Filter TeamScales VPVNP TeamContraction

/-- Number of reserved geometry bits per processor, with at least one position
so that the stripe reader's Euclidean division is always defined. -/
def stripeWidth (bits r : ℕ) := max 1 (bits ⌈/⌉ r)

/-- Every serialized bit has a processor and an offset in its stripe. -/
theorem stripe_capacity (bits : ℕ) {r : ℕ} (hr : 1 ≤ r) : bits ≤ r*stripeWidth bits r :=
  (ceilDiv_le_iff_le_mul hr).mp (le_max_right ..)

theorem charge_bound {g k u o b W r n D E : ℕ} {A B σ : ℝ} (hσ : 0 ≤ σ)
    (hr : 1 ≤ r) (hn : 1 ≤ n) (hb : 1 ≤ b) (hk : k ≤ 4*g)
    (hsize : ((g+u+o*b : ℕ) : ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n : ℝ)^D)
    (hword : (W : ℝ) ≤ B*(logWidth r n : ℝ)^E) :
    ((ticks k u o b W + packetWords k u o b*W : ℕ) : ℝ) ≤
      r * (3072*(A+1)*(B+1)*(n:ℝ)^σ*(logWidth r n : ℝ)^(D+E)) := by
  let L : ℝ := logWidth r n
  let H := (r : ℝ)*(n:ℝ)^σ*L^D
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have hN : 1 ≤ (n:ℝ)^σ := Real.one_le_rpow (by exact_mod_cast hn) hσ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hN) (one_le_pow₀ hL)
  have hS : ((g+u+o*b+1 : ℕ) : ℝ) ≤ (A+1)*H := by
    have hs : ((g+u+o*b : ℕ) : ℝ) ≤ A*H := by simpa [H,L,mul_assoc] using hsize
    rw [Nat.cast_add_one,add_mul,one_mul]
    linarith
  have hW : ((W+1 : ℕ) : ℝ) ≤ (B+1)*L^E := by
    rw [Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add hword (one_le_pow₀ hL)
  have h := charge_le (W := W) (u := u) (o := o) hk hb
  calc
    _ ≤ (3072:ℝ)*((g+u+o*b+1:ℕ):ℝ)*((W+1:ℕ):ℝ) := by exact_mod_cast h
    _ ≤ (3072:ℝ)*((A+1)*H)*((B+1)*L^E) := by
      have nonneg := (Nat.cast_nonneg (g+u+o*b+1)).trans hS
      gcongr
    _ = _ := by simp only [H,L,pow_add]; ring

/-- One team-size exponent suffices for both native time and literal storage,
uniformly for all constants in the fixed polynomial bounds. The input bound uses
the original frame gate count, the query wires, and all output bits. The physical
processor startup uses the actual fixed program, register frame, metadata fields
and the independent residue-advice bit. -/
theorem eventually_fits_exponent (D E : ℕ) {σ γ α : ℝ} (hσ : 0 ≤ σ) (slack : σ < γ) (hα : γ < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^σ*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n γ ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  let δ := (γ-σ)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ : 0 < γ := hσ.trans_lt slack
  obtain ⟨ω,hω,hlog⟩ := exists_polylog_budget (D+E+1) hδ
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  let C := (3072:ℝ)*(A+1)*(B+1)
  let M : ℝ := (UniversalMachine.programPrefix p).length + (args+regs+12:ℕ)*B + 12 + 16
  have clock := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : σ+δ<γ)
    hγ (by norm_num : (0:ℝ)<1) C
  have head := Packing.eventually_le_rounded_width (by dsimp [δ]; linarith : δ<γ)
    hγ (by norm_num : (0:ℝ)<1) M
  have room := Packing.eventually_le_rounded_width hα (by linarith) (by norm_num : (0:ℝ)<1) 16
  filter_upwards [hlog,clock,head,room,eventually_ge_atTop 1] with n logN clockN headN roomN hn
  simp only [one_mul] at clockN headN roomN
  intro r g k u o b W hr hrω hb hk hsize hword bits
  let L : ℝ := logWidth r n
  let powN := (n:ℝ)^δ
  let clockWidth := width n γ
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast (indexWidths hr hn).1
  have oneN : 1 ≤ powN := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
  have logPow (i : ℕ) (hi : i ≤ D+E+1) : L^i ≤ powN :=
    (pow_le_pow_right₀ hL hi).trans (logN r hr hrω)
  have hcost : ticks k u o b W + bits ≤ r*clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    calc
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*L^(D+E)) :=
        charge_bound hσ hr hn hb hk hsize hword
      _ ≤ (r:ℝ)*(C*(n:ℝ)^σ*powN) := by
        have hC : 0 ≤ C := by unfold C; positivity
        gcongr
        exact logPow _ (by omega)
      _ = (r:ℝ)*(C*(n:ℝ)^(σ+δ)) := by
        rw [mul_assoc C, ← Real.rpow_add npos]
      _ ≤ _ := mul_le_mul_of_nonneg_left clockN (by positivity)
  have hpre : entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) ≤ clockWidth := by
    apply (Nat.cast_le (α := ℝ)).mp
    have hp := prefix_le p args regs W hr hn
    have hw := hword.trans (mul_le_mul_of_nonneg_left (logPow E (by omega)) hB)
    have hl : L ≤ powN := by simpa using logPow 1 (by omega)
    calc
      _ ≤ (((UniversalMachine.programPrefix p).length : ℝ) + (args+regs+12:ℕ)*(W:ℝ) + 12*L+16) := by
        dsimp only [L]
        exact_mod_cast hp
      _ ≤ (UniversalMachine.programPrefix p).length*powN + (args+regs+12:ℕ)*(B*powN) + 12*powN+16*powN := by
        gcongr
        · exact (le_mul_of_one_le_right (by positivity) oneN)
        · linarith
      _ = M*powN := by unfold M; ring
      _ ≤ _ := headN
  have hwpos : 1 ≤ clockWidth := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast hn : 1 ≤ (n:ℝ)) hγ.le)
  have scale : 16*clockWidth ≤ literal α n := by
    have hf : (clockWidth:ℝ) ≤ (n:ℝ)^γ := Nat.floor_le (by positivity)
    exact_mod_cast ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 16)).trans roomN)
  have hs : stripeWidth bits r ≤ clockWidth := max_le hwpos ((ceilDiv_le_iff_le_mul hr).mpr (by omega))
  exact ⟨hcost,by omega,stripe_capacity bits hr,by omega,by omega⟩

/-- The previously used 0.93-to-0.95 rate follows by specializing the two exponents. -/
theorem eventually_fits (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let bits := packetWords k u o b*W
      ticks k u o b W + bits ≤ r*width n (95/100:ℝ) ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 :=
  eventually_fits_exponent D E (by norm_num) (by norm_num) hα

/-- A 0.92 input exponent leaves a strictly smaller than 0.93 native running
time in Proposition 7.2(ii), including the physical packet. -/
theorem eventually_paper_clock (D E : ℕ) {α : ℝ} (hα : (93/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop,
      ∀ (r g k u o b W : ℕ), 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → k ≤ 4*g →
      ((g+u+o*b : ℕ):ℝ) ≤ A*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^D →
      (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) < r*(n:ℝ)^(93/100:ℝ) := by
  obtain ⟨ω,hω,h⟩ := eventually_fits_exponent D E (σ:=92/100) (γ:=37/40) (by norm_num)
    (by norm_num) (lt_trans (by norm_num : (37/40:ℝ)<93/100) hα)
  refine ⟨ω,hω,fun A B hA hB => ?_⟩
  filter_upwards [h A B hA hB UniversalMachine.emptyProgram 0 0,eventually_ge_atTop 2] with n hn hn2
  intro r g k u o b W hr small hb hk size word
  have ct := (hn r g k u o b W hr small hb hk size word).1
  have floor : ((width n (37/40):ℕ):ℝ) ≤ (n:ℝ)^(37/40:ℝ) := Nat.floor_le (by positivity)
  have nr : (1:ℝ) < n := by exact_mod_cast (by omega : 1<n)
  have rr : (0:ℝ) < r := by exact_mod_cast (by omega : 0<r)
  exact (by exact_mod_cast ct : ((ticks k u o b W+packetWords k u o b*W:ℕ):ℝ) ≤
    (r:ℝ)*(width n (37/40):ℝ)).trans_lt (mul_lt_mul_of_pos_left
      (floor.trans_lt (Real.rpow_lt_rpow_of_exponent_lt nr (by norm_num))) rr)

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordAmplitude
section
/-! # Signed binomial-weight lookup for one padded field factor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

def selectMode {L : ℕ} (m : Fin L) (a : Bool × Fin L) : Expr (Inputs L) :=
  let del := Expr.input (delPort m)
  .and (isMode m a.2) (.and (if a.1 then del else .not del)
    (.input (.inl (.inr (if a.1 then .inr a.2 else .inl a.2)))))

private theorem selectMode_eval {L : ℕ} (m : Fin L) (a : Bool × Fin L)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (selectMode m a).eval (pack A I J x) = decide ((packet x m).2.1.val = a.2.val ∧
      (packet x m).1 = a.1 ∧ a.2.val ∈ (if a.1 then J else I)) := by
  rcases a with ⟨d,k⟩
  cases d <;> simp only [selectMode, Expr.eval, Bool.false_eq_true, ite_true, ite_false, isMode_eval] <;>
    apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] <;> simp [pack, delPort, packet]

private theorem entry_zero {σ K : Type*} [Fintype K] (z : K → ℤ) (sel : K → Expr σ)
    (b : ℕ) (g : Fin b → σ) (neg : Bool) (x : σ → Bool) (h : ∀ i, (sel i).eval x = false) :
    (Lookup.entry z sel b g neg).eval x = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [Lookup.entry, Expr.eval_disjoin_true] at ht
  obtain ⟨_, he, hh⟩ := ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  split_ifs at hh <;> simp [Expr.eval, h] at hh

noncomputable def amplitudeExpr {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool) : Expr (Inputs L) :=
  let z (a : Bool × Fin L) := Padded.coefficient dual a.1 m a.2
  let pad := .and (.not (.input (delPort m))) (.and (Lookup.less _ (modePort m) 1)
      (Lookup.less _ (weightPort m) 1))
  Expr.mux (.input (.inl (.inl m))) (Lookup.entry z (selectMode m) _ (weightPort m) neg)
    (if neg then .const false else pad)

/-- The scalar of the field factor before the exterior and normal-order signs. -/
def amplitudeValue {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) : ℤ :=
  if m.val ∈ A then
    if g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I) then
      signedGuess (Padded.coefficient dual g.1 m g.2.1.val) g.2.2.val else 0
  else if g = Padded.padding L then 1 else 0

private theorem signGuess_flag (z : ℤ) (n : ℕ) (neg : Bool) :
    flag (signedGuess z n) neg = decide ((if neg then z < 0 else 0 < z) ∧ n < z.natAbs) := by
  by_cases hn : n < z.natAbs <;> rcases lt_trichotomy z 0 with hz | rfl | hz <;> cases neg <;>
    simp [flag, signedGuess, *, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, not_lt_of_gt]

private theorem amplitudeExpr_eval {L : ℕ} (dual : Bool) (m : Fin L) (neg : Bool)
    (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (amplitudeExpr dual m neg).eval (pack A I J x) = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  let g := packet x m
  rw [amplitudeExpr, Expr.eval_mux]
  change (if decide (m.val ∈ A) then _ else _) = _
  by_cases hm : m.val ∈ A
  · simp only [hm, decide_true, ite_true, amplitudeValue]
    by_cases h : g.2.1.val < L ∧ g.2.1.val ∈ (if g.1 then J else I)
    · let i : Bool × Fin L := (g.1, ⟨g.2.1.val, h.1⟩)
      have hi (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = decide (i = a) := by
        rw [selectMode_eval]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        change (g.2.1.val = a.2.val ∧ g.1 = a.1 ∧ _) ↔ _
        constructor
        · rintro ⟨hk,hd,_⟩
          exact Prod.ext hd (Fin.ext hk)
        · rintro rfl
          exact ⟨rfl,rfl,h.2⟩
      rw [ite_eq_left h, signGuess_flag, Lookup.entry_eval _ _ _ _ _ i hi]
      rfl
    · have hn (a : Bool × Fin L) : (selectMode m a).eval (pack A I J x) = false := by
        rw [selectMode_eval, decide_eq_false_iff_not]
        rintro ⟨hk,hd,hs⟩
        exact h ⟨by rw [show g.2.1.val = a.2.val from hk]; exact a.2.isLt,
          by simpa only [g, hk, hd] using hs⟩
      rw [ite_eq_right h, entry_zero _ _ _ _ _ _ hn]
      cases neg <;> rfl
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false, amplitudeValue]
    have hpad : g = Padded.padding L ↔ g.1 = false ∧ g.2.1.val < 1 ∧ g.2.2.val < 1 := by
      rcases g with ⟨v,k,u⟩
      change (v,k,u) = (false,0,0) ↔ _
      constructor
      · rintro h; cases h; simp
      · rintro ⟨hd,hk,hu⟩
        change k.val < 1 at hk
        change u.val < 1 at hu
        exact Prod.ext hd (Prod.ext (Fin.ext (by change k.val = 0; omega))
          (Fin.ext (by change u.val = 0; omega)))
    cases neg <;> simp only [ite_true, Bool.false_eq_true, ite_false, Expr.eval, Lookup.less_eval]
    · change ((!g.1) && (decide (g.2.1.val < 1) && decide (g.2.2.val < 1))) =
        flag (if g = Padded.padding L then 1 else 0) false
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      rw [← hpad]
      split_ifs <;> simp_all [flag]
    · by_cases he : g = Padded.padding L <;> simp [flag, he, g] at *

/-- The pair of acceptance outputs for the signed binomial and the validity of the selected mode. -/
noncomputable def amplitude {L : ℕ} (dual : Bool) (m : Fin L) : Frame (Inputs L) Bool :=
  (Frame.initial id).step (amplitudeExpr dual m)

theorem amplitude_eval {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool)
    (neg : Bool) :
    (amplitude dual m).eval (pack A I J x) neg = flag (amplitudeValue dual m A I J (packet x m)) neg := by
  simp only [amplitude, Frame.step_eval]
  rw [show (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x by ext; simp]
  exact amplitudeExpr_eval dual m neg A I J x

theorem amplitude_size {L : ℕ} (dual : Bool) (m : Fin L) :
    (amplitude dual m).size ≤ 100 * (L+1)^2 := by
  apply (Frame.step_size_le (Frame.initial id) (amplitudeExpr dual m) (50*(L+1)^2) ?_).trans
  · simp; omega
  intro neg
  have hs (a : Bool × Fin L) : (selectMode m a).size ≤ 6 * Padded.width L + 10 := by
    rcases a with ⟨d,k⟩
    have hk := isMode_size m k
    cases d <;> simp only [selectMode, Expr.size, ite_true, Bool.false_eq_true, ite_false] <;> omega
  have he := Lookup.entry_size (fun a : Bool × Fin L => Padded.coefficient dual a.1 m a.2)
    (selectMode m) _ (weightPort m) neg _ hs
  have h₁ := Lookup.less_size _ (modePort m) 1
  have h₂ := Lookup.less_size _ (weightPort m) 1
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at he
  cases neg <;> simp only [amplitudeExpr, Expr.mux, Expr.size, Bool.false_eq_true, ite_true, ite_false] <;>
    unfold Padded.width at * <;> nlinarith

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingWordFrame
section
/-!
# Boolean signed verifier for an entire fermionic word

The verifier receives a mask of derivative orders and two endpoint occupation masks.
Each row has a binary packet. Every unused row requires the canonical zero packet.
All local tests are polynomial-size Boolean circuits. Their products and the transitions
on the occupation masks are composed as shared gate fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (times times_value times_size)

def mismatch {L : ℕ} (k : Fin L) : Expr (Inputs L) :=
  let i := Expr.input (.inl (.inr (.inl k)))
  let j := Expr.input (.inl (.inr (.inr k)))
  Expr.mux i (.not j) j

noncomputable def finish (L : ℕ) : Frame (Inputs L) Bool :=
  (Frame.initial id).step fun neg =>
    if neg then .const false else .not (Expr.disjoin (List.ofFn (mismatch (L := L))))

private theorem finish_value {L : ℕ} (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((finish L).eval (pack A.val I.val J.val x)) = if J.val = I.val then 1 else 0 := by
  have hinput : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A.val I.val J.val x) =
      pack A.val I.val J.val x := by ext; simp
  have htest (k : Fin L) : (mismatch k).eval (pack A.val I.val J.val x) = decide ((k.val ∈ I.val) ≠ (k.val ∈ J.val)) := by
    by_cases hi : k.val ∈ I.val <;> by_cases hj : k.val ∈ J.val <;> simp [mismatch, Expr.eval, pack, *]
  have hdis : (Expr.disjoin (List.ofFn (mismatch (L := L)))).eval (pack A.val I.val J.val x) = decide (J.val ≠ I.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and, htest, decide_eq_true_eq]
    constructor
    · rintro ⟨k,hk⟩ he
      exact hk (by rw [he])
    · intro he
      by_contra! hn
      apply he
      ext j
      by_cases hj : j < L
      · exact iff_of_eq (hn ⟨j,hj⟩).symm
      · have hI : j ∉ I.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp I.property h))
        have hJ : j ∉ J.val := fun h => hj (Finset.mem_range.mp (Finset.mem_powerset.mp J.property h))
        simp [hI,hJ]
  simp only [CoefficientFrame.value, finish, Frame.step_eval, hinput, ite_true, Bool.false_eq_true,
    ite_false, Expr.eval, hdis, Bool.toNat_false, Nat.cast_zero, sub_zero]
  by_cases he : J.val = I.val <;> simp [he]

private theorem finish_size (L : ℕ) : (finish L).size ≤ 20 * (L+1) := by
  apply (Frame.step_size_le (Frame.initial id) _ (10*(L+1)) ?_).trans (by simp; omega)
  intro neg
  cases neg with
  | true => change 1 ≤ _; omega
  | false =>
    change (Expr.disjoin (List.ofFn (mismatch (L := L)))).size + 1 ≤ _
    have h := Expr.size_disjoin_le (List.ofFn (mismatch (L := L))) 9 (by
      intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp [mismatch, Expr.mux, Expr.size])
    rw [List.length_ofFn] at h
    omega

noncomputable def build (dual : Bool) (L : ℕ) : List ℕ → Frame (Inputs L) Bool
  | [] => finish L
  | m :: ms => if h : m < L then
      times (times (phase ⟨m,h⟩ ms.toFinset) (amplitude dual ⟨m,h⟩))
        ((build dual L ms).subst (after ⟨m,h⟩))
    else build dual L ms

/-- The signed field-word verifier. All available derivative orders are scanned in order. -/
noncomputable def frame (dual : Bool) (L : ℕ) : Frame (Inputs L) Bool :=
  build dual L (List.range L)

private theorem value_flags (z : ℤ) (h : z = -1 ∨ z = 0 ∨ z = 1) :
    CoefficientFrame.value (flag z) = z := by rcases h with rfl | rfl | rfl <;> rfl

private theorem sign_cases (n : ℕ) : (-1 : ℤ)^n = -1 ∨ (-1 : ℤ)^n = 1 := by
  rw [neg_one_pow_eq_ite]; split_ifs <;> simp

private theorem phase_cases {L : ℕ} (m : Fin L) (T A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m T A I J g = -1 ∨ phaseValue m T A I J g = 0 ∨ phaseValue m T A I J g = 1 := by
  unfold phaseValue insertionSign
  split_ifs <;> norm_num
  · rw [← pow_add]; exact sign_cases _
  · exact sign_cases _

private theorem amplitude_cases {L : ℕ} (dual : Bool) (m : Fin L) (A I J : Finset ℕ) (g : Padded.Packet L) :
    amplitudeValue dual m A I J g = -1 ∨ amplitudeValue dual m A I J g = 0 ∨ amplitudeValue dual m A I J g = 1 := by
  unfold amplitudeValue
  split_ifs <;> first | exact signedGuess_values _ _ | norm_num

private theorem local_product {L : ℕ} (dual : Bool) (m : Fin L) (ms : List ℕ) (hn : ms.Nodup)
    (A I J : Finset ℕ) (g : Padded.Packet L) :
    phaseValue m ms.toFinset A I J g * amplitudeValue dual m A I J g =
      Padded.localWeight dual (decide (m.val ∈ A)) m (ms.filter (· ∈ A)).length g I J := by
  have hs : A.filter (· ∈ ms.toFinset) = (ms.filter (· ∈ A)).toFinset := by ext; simp [and_comm]
  have hl : remaining ms.toFinset A = (ms.filter (· ∈ A)).length :=
    (congrArg Finset.card hs).trans (List.toFinset_card_of_nodup (hn.filter _))
  by_cases hm : m.val ∈ A <;> simp [phaseValue, amplitudeValue, Padded.localWeight, hm, hl]

private def indexed {L : ℕ} (ms : List ℕ) (h : ∀ m ∈ ms, m < L) (x : Witnesses L → Bool)
    (i : Fin ms.length) : Padded.Packet L := packet x ⟨ms[i], h _ (List.getElem_mem ..)⟩

private theorem build_eval {L : ℕ} (dual : Bool) (ms : List ℕ) (hn : ms.Nodup)
    (h : ∀ m ∈ ms, m < L) (A I J : Index L) (x : Witnesses L → Bool) :
    CoefficientFrame.value ((build dual L ms).eval (pack A.val I.val J.val x)) =
      Padded.value dual A.val ms (indexed ms h x) I.val J.val := by
  induction ms generalizing I J with
  | nil => exact finish_value A I J x
  | cons m ms ih =>
    let j : Fin L := ⟨m,h m List.mem_cons_self⟩
    let g := packet x j
    let ij := Padded.next (decide (m ∈ A.val)) g I.val J.val
    have hs : ij.1 ⊆ I.val ∧ ij.2 ⊆ J.val := by
      dsimp only [ij, Padded.next]
      split_ifs <;> simp [Finset.erase_subset]
    let i' : Index L := ⟨ij.1, Finset.mem_powerset.mpr (hs.1.trans (Finset.mem_powerset.mp I.property))⟩
    let j' : Index L := ⟨ij.2, Finset.mem_powerset.mpr (hs.2.trans (Finset.mem_powerset.mp J.property))⟩
    have htail (a) (ha : a ∈ ms) := h a (List.mem_cons_of_mem _ ha)
    have hr := ih hn.of_cons htail i' j'
    rw [build, dite_eq_left j.isLt, times_value, times_value]
    have hsub : ((build dual L ms).subst (after j)).eval (pack A.val I.val J.val x) =
        (build dual L ms).eval (pack A.val i'.val j'.val x) := by
      funext b
      rw [Frame.subst_eval, after_eval]
    rw [hsub]
    rw [show (phase j ms.toFinset).eval (pack A.val I.val J.val x) =
        flag (phaseValue j ms.toFinset A.val I.val J.val g) from funext (phase_eval j _ A I J x)]
    rw [show (amplitude dual j).eval (pack A.val I.val J.val x) =
        flag (amplitudeValue dual j A.val I.val J.val g) from funext (amplitude_eval dual j _ _ _ x)]
    rw [value_flags _ (phase_cases ..), value_flags _ (amplitude_cases ..), local_product _ _ _ hn.of_cons]
    change _ * CoefficientFrame.value ((build dual L ms).eval (pack A.val i'.val j'.val x)) = _
    rw [hr]
    rfl

private theorem full_word {L : ℕ} (dual : Bool) (A : Index L) :
    Padded.word (L := L) dual A.val (List.range L) = if dual then dualWord A else derivativeWord A := by
  let row := (List.range L).filter (· ∈ A.val)
  have hs : row.toFinset = A.val := by
    ext i
    have hi (h : i ∈ A.val) := Finset.mem_range.mp (Finset.mem_powerset.mp A.property h)
    simpa [row] using hi
  have hr : row = A.val.sort := by
    rw [← hs]
    symm
    exact (List.toFinset_sort _ (List.nodup_range.filter _)).mpr
      (((List.sortedLT_range L).pairwise.imp (fun h => h.le)).filter _)
  cases dual <;> change row.map _ = _ <;> rw [hr] <;> rfl

/-- The fixed-width Boolean verifier sums to the actual operator entry in either flavor. -/
theorem frame_sum {L : ℕ} (dual : Bool) (A I J : Index L) :
    (∑ x : Witnesses L → Bool, CoefficientFrame.value ((frame dual L).eval (pack A.val I.val J.val x))) =
      let s := if dual then dualWord A else derivativeWord A
      ∑ p : ModePath L s.length, modeWeight s p I.val J.val := by
  let e := (packetEquiv L).trans ((finCongr (List.length_range (n := L)).symm).arrowCongr
    (Equiv.refl (Padded.Packet L)))
  let f (gs : Fin (List.range L).length → Padded.Packet L) := Padded.value dual A.val (List.range L) gs I.val J.val
  calc
    _ = ∑ gs, f gs := by
      apply Fintype.sum_equiv e
      intro x
      rw [frame, build_eval dual (List.range L) List.nodup_range (fun _ hm => List.mem_range.mp hm)]
      apply congrArg (fun p => f p)
      funext i
      simp [indexed, e, packetEquiv, Equiv.arrowCongr, packet]
      exact ⟨rfl,rfl,rfl⟩
    _ = _ := (Padded.value_sum dual A.val (List.range L) (fun _ hm => List.mem_range.mp hm) I.val J.val).trans
      (congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I.val J.val) (full_word dual A))

private theorem build_size (dual : Bool) (L : ℕ) (ms : List ℕ) :
    (build dual L ms).size ≤ 20 * (L+1) + ms.length * (450 * (L+1)^3) := by
  induction ms with
  | nil => simpa [build] using finish_size L
  | cons m ms ih =>
    rw [build]
    split_ifs with hm
    · let j : Fin L := ⟨m,hm⟩
      have ho := times_size (times (phase j ms.toFinset) (amplitude dual j)) ((build dual L ms).subst (after j))
      have hp := times_size (phase j ms.toFinset) (amplitude dual j)
      have ha := amplitude_size dual j
      have he := phase_size j ms.toFinset
      have hx := after_size j
      rw [Frame.subst_size] at ho
      simp only [Inputs, Masks, Witnesses, Fields, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, Padded.width] at hx
      simp only [List.length_cons, Nat.add_mul, one_mul]
      nlinarith
    · simp only [List.length_cons, Nat.add_mul, one_mul]
      omega

/-- A single polynomial gate bound for all source and endpoint masks. -/
theorem frame_size (dual : Bool) (L : ℕ) : (frame dual L).size ≤ (L+2)^20 := by
  have h := build_size dual L (List.range L)
  rw [List.length_range] at h
  apply h.trans
  have h₂ : 2^9 ≤ (L+2)^9 := Nat.pow_le_pow_left (by omega) _
  have h₃ : (L+1)^4 ≤ (L+2)^4 := Nat.pow_le_pow_left (by omega) _
  have hd : (L+2)^13 ≤ (L+2)^20 := Nat.pow_le_pow_right (by omega) (by decide)
  apply le_trans _ hd
  calc
    _ ≤ 470 * (L+1)^4 := by nlinarith
    _ ≤ (L+2)^9 * (L+2)^4 := Nat.mul_le_mul (by norm_num at h₂; omega) h₃
    _ = _ := by rw [← pow_add]

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingKernelFrame
section
/-!
# The signed Boolean verifier for each integral mode entry

The packed normally ordered word circuits, the signed scalar circuit and the bounded
occupation-state guesses together give the path descriptions required by Lemma 4.1.
The hidden variables are numbered as one Boolean word. Size and witness bounds hold for
every pair of mode cutoff and source weight, independently of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (Query value query)
open scoped BigOperators

/-- Actual local verifier, with one numbered Boolean witness bank. -/
noncomputable def gates (marked : Bool) (L W : ℕ) : Frame (Query L W ⊕ Fin (width marked L W)) Bool :=
  (assemble marked W (WordFrame.frame true L) (WordFrame.frame false L)).subst
    (Frame.initial (Sum.map id (Fintype.equivFin (Hidden marked L W))))

/-- Lemma 4.1's signed path counts for the marked and bare modes, realized by Boolean circuits. -/
theorem gates_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ y : Fin (width marked L W) → Bool, value ((gates marked L W).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  let e : Hidden marked L W ≃ Fin (width marked L W) := Fintype.equivFin _
  let reindex := e.arrowCongr (Equiv.refl Bool)
  refine (reindex.sum_comp (fun y => value ((gates marked L W).eval (Sum.elim (query r A I J) y)))).symm.trans ?_
  refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_))
    (assemble_sum marked (WordFrame.frame true L) (WordFrame.frame false L) (WordFrame.frame_sum true) (WordFrame.frame_sum false) r A I J)
  apply congrArg value
  funext out
  rw [gates, Frame.subst_eval]
  congr 1
  funext j
  rw [Frame.initial_eval]
  cases j with
  | inl j => rfl
  | inr j => exact congrArg y (e.symm_apply_apply j)

/-- Polynomial number of shared Boolean gates, including all signs and binary multiplicities. -/
theorem gates_size (marked : Bool) (L W : ℕ) : (gates marked L W).size ≤ (L+W+2)^100 := by
  rw [gates, Frame.subst_size, Frame.initial_size, Nat.zero_add]
  exact assemble_size marked _ _ (WordFrame.frame_size true L) (WordFrame.frame_size false L)

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0302
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierHistogram
section
/-!
# Physical verification of the occurrence histogram

A use row exposes only its label bits. Each possible label has a rank word and a count word.
Sorting the end markers verifies all ranks. One binary arithmetic scan verifies all the
counts. Thus for fixed use labels there is exactly one accepting assignment to the extra bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U P : Type*} {a b : ℕ}

/-- Input labels of all occurrences, followed by both guessed words for every label. -/
abbrev HistogramPin (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ ArithmeticPin (2 ^ a) b

/-- Decode a bit string for each occurrence as its numerical label. -/
noncomputable def useLabel (x : U × Fin a → Bool) (u : U) : Fin (2 ^ a) :=
  numberWords a (fun j => x (u, j))

def rankPin : MarkerPins U a b → HistogramPin U a b
  | .inl x => .inl x
  | .inr (i, j) => .inr (i, false, j)

variable [Fintype U] [Fintype P]

/-- Conjoin the sorting and nonwrapping arithmetic circuits on the same guessed rank words. -/
noncomputable def histogramFrame (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Frame (HistogramPin U a b) Unit :=
  (Crossing.parallelFrame ((markerFrame layout).subst (Frame.initial rankPin))
    ((countArithmeticFrame (2 ^ a) b).subst (Frame.initial Sum.inr))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- The physical histogram test accepts exactly the true ranks and counts of the input labels. -/
theorem histogramFrame_eval (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (z : HistogramPin U a b → Bool) :
    (histogramFrame layout).eval z () = true ↔
      (∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
      (∀ i, pinValue (z ∘ Sum.inr) i true = useCount (useLabel (z ∘ Sum.inl)) i) := by
  have h₁ : (Frame.initial (rankPin : MarkerPins U a b → HistogramPin U a b)).eval z = z ∘ rankPin :=
    funext fun i => Frame.initial_eval rankPin z i
  have h₂ : (Frame.initial (Sum.inr : ArithmeticPin (2 ^ a) b → HistogramPin U a b)).eval z =
      z ∘ Sum.inr := funext fun i => Frame.initial_eval Sum.inr z i
  rw [histogramFrame, Frame.step_eval]
  simp only [StatementCircuit.Expr.eval, Bool.and_eq_true, Crossing.parallelFrame_eval_inl,
    Crossing.parallelFrame_eval_inr, Frame.subst_eval, h₁, h₂, markerFrame_eval, countArithmeticFrame_eval]
  change ((∀ i, pinValue (z ∘ Sum.inr) i false = markerRank (useLabel (z ∘ Sum.inl)) i) ∧
    RankEquations (fun i => pinValue (z ∘ Sum.inr) i false) (fun i => pinValue (z ∘ Sum.inr) i true)) ↔ _
  apply and_congr_right
  intro h
  rw [funext h, rankEquations_markerRank_iff, funext_iff]

omit [Fintype P] in
/-- Explicit gate budget for one sort, one arithmetic pass, and the final conjunction. -/
theorem histogramFrame_size (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤
      2 ^ b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) +
        1300 * (2 ^ a + 1) * (b + 1) ^ 2 + 4 := by
  unfold histogramFrame
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Frame.subst_size, Frame.initial_size, zero_add, Crossing.parallelFrame_size,
    Fintype.card_unit, one_mul]
  have h₁ := markerFrame_size layout
  have h₂ := countArithmeticFrame_size (2 ^ a) b
  omega

private theorem capacity (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    Fintype.card U + 2 ^ a ≤ 2 ^ b := by
  have h := Fintype.card_congr layout
  simp only [Rows, Fintype.card_fin, Fintype.card_sum] at h
  omega

/-- In a valid padded layout there are at least as many slots as distinct labels.
Consequently the gate count is linear in the padded length times the cube of its bit width. -/
theorem histogramFrame_size_per_row (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) :
    (histogramFrame layout).size ≤ 3000 * 2 ^ b * (b + 2) ^ 3 := by
  have hcap := capacity layout
  have hpow : 2 ^ a ≤ 2 ^ b := by omega
  have hab := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hrows := Nat.two_pow_pos b
  have htwice : 2 ^ a + 1 ≤ 2 * 2 ^ b := by omega
  apply (histogramFrame_size layout).trans
  calc
    _ ≤ 2 ^ b * ((b+1+b+1) + b^2*(24*(b+1+b+1)+1) + (3*b+4)+2) +
        1300 * (2 * 2 ^ b) * (b+1)^2 + 4 := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem fits (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (label : U → Fin (2 ^ a))
    (i : Fin (2 ^ a)) (isCount : Bool) :
    (if isCount then useCount label i else markerRank label i) < 2 ^ b := by
  have h := capacity layout
  have rank : (Finset.univ.filter fun u => label u ≤ i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have count : (Finset.univ.filter fun u => label u = i).card ≤ Fintype.card U :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have := i.isLt
  cases isCount <;> simp only [Bool.false_eq_true, ite_false, ite_true, useCount, markerRank] <;> omega

/-- Unique numerical guess for fixed use-label pins, written in the same MSB-first
encoding read by the verifier. -/
noncomputable def canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) : ArithmeticPin (2 ^ a) b → Bool :=
  fun (i, isCount, j) => (numberWords b).symm
    ⟨if isCount then useCount (useLabel x) i else markerRank (useLabel x) i,
      fits layout (useLabel x) i isCount⟩ j

/-- Decoding either word of the canonical guess recovers the prescribed natural number. -/
theorem canonicalGuess_value (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P) (x : U × Fin a → Bool)
    (i : Fin (2 ^ a)) (isCount : Bool) :
    pinValue (canonicalGuess layout x) i isCount =
      if isCount then useCount (useLabel x) i else markerRank (useLabel x) i := by
  unfold pinValue canonicalGuess
  exact value_encode _

/-- Once the occurrence label bits are fixed, the whole circuit accepts precisely one
assignment to the guessed rank and count bits. -/
theorem histogramFrame_eval_iff_eq_canonicalGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) (g : ArithmeticPin (2 ^ a) b → Bool) :
    (histogramFrame layout).eval (Sum.elim x g) () = true ↔ g = canonicalGuess layout x := by
  rw [histogramFrame_eval]
  change ((∀ i, pinValue g i false = markerRank (useLabel x) i) ∧
    (∀ i, pinValue g i true = useCount (useLabel x) i)) ↔ _
  constructor
  · rintro ⟨hr, hc⟩
    funext ⟨i, s, j⟩
    have hv : pinValue g i s = pinValue (canonicalGuess layout x) i s := by
      rw [canonicalGuess_value]
      cases s
      · exact hr i
      · exact hc i
    exact congrFun (value_injective b hv) j
  · rintro rfl
    exact ⟨fun i => canonicalGuess_value layout x i false, fun i => canonicalGuess_value layout x i true⟩

/-- The certificate multiplicity for each batch of fixed labels is exactly one. -/
theorem histogramFrame_uniqueGuess (layout : Fin (2 ^ b) ≃ Rows U (2 ^ a) P)
    (x : U × Fin a → Bool) :
    ∃! g : ArithmeticPin (2 ^ a) b → Bool, (histogramFrame layout).eval (Sum.elim x g) () = true :=
  ⟨canonicalGuess layout x, (histogramFrame_eval_iff_eq_canonicalGuess layout x _).mpr rfl,
    fun g hg => (histogramFrame_eval_iff_eq_canonicalGuess layout x g).mp hg⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierKeys
section
/-!
# Wiring the sparse counter to literal grammar records

The complete bit string is a parameter key. Only canonical grammar-label keys
are weighted, even though the counter accepts every binary word as a possible
key. Sorting lanes consist of the actual records, the end markers and enough
dummy rows to reach a power of two. Count bits are emitted at the fixed
parameter addresses in least-significant-bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Number of bits in a raw fixed-width parse record. -/
abbrev labelWidth (m g n : ℕ) := 2 + 6 * recordWidth m g n

/-- The fixed ordering of the fields used as sort-key bits. -/
noncomputable def labelPins (m g n : ℕ) : Fin (labelWidth m g n) ≃ BitSlot (recordWidth m g n) :=
  (Fintype.equivFinOfCardEq (card_bitSlot _)).symm

/-- The unsigned numerical key of an entire binary record. -/
noncomputable def recordKey {m g n : ℕ} (v : BitSlot (recordWidth m g n) → Bool) :
    Fin (2 ^ labelWidth m g n) :=
  numberWords _ (v ∘ labelPins m g n)

/-- Distinct binary records have distinct complete keys. -/
theorem recordKey_injective (m g n : ℕ) : Function.Injective (@recordKey m g n) := by
  intro v w e
  have h := (numberWords _).injective e
  funext i
  simpa [Function.comp_apply] using congrFun h ((labelPins m g n).symm i)

/-- Flat occurrences retain the tree index and the position within its preorder block. -/
abbrev Use {n : ℕ} (r : ℕ) (d : Fin n) := Fin r × Fin (2*d.val+1)

/-- Width of a marker-position or count word in the padded histogram sort. -/
abbrev histogramWidth {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Nat.clog 2 (r * (2*d.val+1) + 2 ^ labelWidth m g n)

/-- The padded sorting array contains every use row and exactly one marker per
possible binary key; every remaining row is an explicitly prescribed dummy. -/
noncomputable def histogramLayout {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Fin (2 ^ histogramWidth m g r d) ≃
      Rows (Use r d) (2 ^ labelWidth m g n)
        (Fin (2 ^ histogramWidth m g r d - (r*(2*d.val+1) + 2^labelWidth m g n))) := by
  apply (Fintype.equivFinOfCardEq _).symm
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*d.val+1) + 2 ^ labelWidth m g n)
  simp only [Rows, Use, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, histogramWidth]
  omega

/-- All occurrence bits in their sorting positions. -/
noncomputable def occurrenceBits {m g n r : ℕ} {d : Fin n} (bs : Guess m g n r d) :
    Use r d × Fin (labelWidth m g n) → Bool :=
  fun p => bs p.1.1 p.1.2 (labelPins m g n p.2)

private theorem count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (a : α) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- The marker keyed by a grammar label reads exactly its total number of uses,
including all repetitions in the same tree or in different batch queries. -/
theorem label_uses {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    useCount (useLabel (occurrenceBits bs)) (recordKey (packBits t)) = uses d bs t := by
  classical
  simp only [useCount, Finset.card_filter, Use, Fintype.sum_prod_type, uses, count_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if recordKey (bs i j) = recordKey (packBits t) then 1 else 0) = _
  simp only [(recordKey_injective m g n).eq_iff]

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

/-- Every bit of an occurrence multiplicity fits into the histogram word. -/
theorem countWidth_le {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Nat.clog 2 (r*(2*d.val+1)+1) ≤ histogramWidth m g r d :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left Nat.one_le_two_pow _)

/-- The guessed count wire carrying the factor `X_t ^ (2^j)`. -/
noncomputable def weightPin {m g n r : ℕ} (d : Fin n)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d) :=
  (recordKey (packBits t), true, (j.castLE (countWidth_le m g r d)).rev)

/-- A canonical histogram guess fixes the bit of every unary parameter weight. -/
theorem canonical_weightPin {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) (weightPin d t j) =
      (uses d bs t).testBit j.val := by
  let g' := canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)
  let k := recordKey (packBits t)
  have h : pinValue g' k true = uses d bs t := by
    rw [canonicalGuess_value, ite_eq_left rfl, label_uses]
  exact (value_testBit (fun i => g' (k,true,i)) (j.castLE (countWidth_le m g r d))).symm.trans
    (congrArg (fun q : ℕ => q.testBit j.val) h)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierBudget
section
/-!
# Near-linear resources of the batched histogram in Lemma 2.3

Once the number of copies dominates a fixed polynomial in the original circuit
size, all labels fit in that many distinct binary keys. The uses, key markers and
sorting padding occupy only linearly many rows. The raw guess bits, rank/count
bits, and weighted parameter occurrences have one logarithmic factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier
open VPVNP ParseRecords ParseBatchCounts

/-- Numerical bounds on the actual label and histogram word layouts. -/
structure HistogramBudget (m g r : ℕ) (d : Fin m) : Prop where
  /-- The complete binary-label alphabet fits in the number of copies. -/
  keys : 2 ^ labelWidth m g m ≤ r
  /-- Every raw field fits the common size used for the logarithms. -/
  fieldRange : max m (max g m) + 1 ≤ 2 * m * r
  /-- Each use belongs to one of `r` trees with at most `2m` nodes. -/
  uses : r * (2 * d.val + 1) ≤ 2 * m * r
  /-- All use rows, key markers, and padding fit this many sorting lanes. -/
  lanes : 2 ^ histogramWidth m g r d ≤ 6 * m * r
  /-- The complete raw record has logarithmic width. -/
  labelBits : labelWidth m g m ≤ 6 * Nat.clog 2 (2 * m * r) + 2
  /-- The rank/count and sorting address words have logarithmic width. -/
  histogramBits : histogramWidth m g r d ≤ Nat.clog 2 (2 * m * r) + 2

/-- The absolute replication exponent 24 suffices for every smaller grammar and
all parse degrees below the matrix order. -/
theorem histogramBudget_of_replication {m g s r : ℕ} (d : Fin m)
    (hg : g ≤ 2 * m + s + 1) (hr : (m + s + 2) ^ 24 ≤ r) : HistogramBudget m g r d := by
  let z := m + s + 2
  let x := max m (max g m) + 1
  let a := labelWidth m g m
  let u := r * (2 * d.val + 1)
  have hm : 1 ≤ m := (Nat.zero_le d.val).trans_lt d.isLt
  have hx : 0 < x := Nat.succ_pos _
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hxz : x ≤ 2 * z := by dsimp [x, z]; omega
  have hroot : 2 ^ Nat.clog 2 x ≤ 4 * z := (TeamSorting.padding_lt_twice hx).le.trans (by omega)
  have hkeys : 2 ^ a ≤ r := calc
    2 ^ a = 4 * (2 ^ Nat.clog 2 x) ^ 6 := by
      change 2 ^ (2 + 6 * Nat.clog 2 x) = _
      rw [pow_add, Nat.mul_comm 6 _, pow_mul]
      rfl
    _ ≤ 4 * (4 * z) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = 4 ^ 7 * z ^ 6 := by ring
    _ ≤ z ^ 18 * z ^ 6 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 4 ^ 7 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left hz 18)
    _ = z ^ 24 := (pow_add z 18 6).symm
    _ ≤ r := hr
  have hzr : z ≤ r := (Nat.le_self_pow (by decide : 24 ≠ 0) z).trans hr
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hrange : x ≤ 2 * m * r := hxz.trans (by nlinarith only [hzr, hmr])
  have huses : u ≤ 2 * m * r := by
    have hd := d.isLt
    change r * (2 * d.val + 1) ≤ _
    exact (Nat.mul_le_mul_left r (show 2 * d.val + 1 ≤ 2 * m by omega)).trans_eq (mul_comm ..)
  have hpos : 0 < u + 2 ^ a := Nat.add_pos_right _ (Nat.two_pow_pos a)
  have hpad := (TeamSorting.padding_lt_twice hpos).le
  have hbits : Nat.clog 2 (u + 2 ^ a) ≤ Nat.clog 2 (2 * m * r) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add 2 (Nat.clog 2 (2 * m * r)) 2]
    have hcap := Nat.le_pow_clog (by decide : 1 < 2) (2 * m * r)
    change u + 2 ^ a ≤ 2 ^ Nat.clog 2 (2 * m * r) * 4
    nlinarith only [huses, hkeys, hmr, hcap]
  refine ⟨hkeys, hrange, huses, ?_, ?_, hbits⟩
  · change 2 ^ Nat.clog 2 (u + 2 ^ a) ≤ _
    exact hpad.trans (by nlinarith only [huses, hkeys, hmr])
  · change 2 + 6 * Nat.clog 2 x ≤ _
    have h := Nat.clog_mono_right 2 hrange
    omega

/-- The actual canonical grammar labels inject into the histogram keys, so the
number of unary-weight wires is bounded by the number of keys times the count width. -/
theorem grammarWeightCount_le {m g r : ℕ} (d : Fin m) :
    Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 2 ^ labelWidth m g m * histogramWidth m g r d := by
  have h := Fintype.card_le_of_injective (recordKey ∘ packBits :
    GrammarLabel (Fin m × Bool) (Fin g) m → Fin (2 ^ labelWidth m g m))
    ((recordKey_injective m g m).comp packBits_injective)
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul h (countWidth_le m g r d)

/-- The histogram circuit, on the padded use/marker array with its actual widths,
costs at most a constant times `m*r` times the cube of the binary logarithm. -/
theorem HistogramBudget.gates {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    (histogramFrame (histogramLayout m g r d)).size ≤
      1152000 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) ^ 3 := by
  apply (histogramFrame_size_per_row _).trans
  have hw : histogramWidth m g r d + 2 ≤ 4 * (Nat.clog 2 (2 * m * r) + 1) := by
    have := h.histogramBits
    omega
  calc
    _ ≤ 3000 * (6 * m * r) * (4 * (Nat.clog 2 (2 * m * r) + 1)) ^ 3 := by gcongr; exact h.lanes
    _ = _ := by ring

/-- Total raw input, parse guess, auxiliary rank/count and unary-weight wire budget.
The first summand is the free query and the others are counted separately. -/
theorem HistogramBudget.wires {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    m * r + r * (2 * d.val + 1) * labelWidth m g m +
      2 * 2 ^ labelWidth m g m * histogramWidth m g r d +
      Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 20 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) := by
  let l := Nat.clog 2 (2 * m * r)
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left _ ((Nat.zero_le d.val).trans_lt d.isLt)
  have hk := h.keys.trans hmr
  have hraw := Nat.mul_le_mul h.uses h.labelBits
  have haux := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h.histogramBits
  have hweights := (grammarWeightCount_le (g := g) (r := r) d).trans (Nat.mul_le_mul hk h.histogramBits)
  change _ ≤ 20 * (m * r) * (l + 1)
  change _ ≤ 2 * m * r * (6 * l + 2) at hraw
  change _ ≤ 2 * (m * r) * (l + 2) at haux
  change _ ≤ m * r * (l + 2) at hweights
  nlinarith only [hraw, haux, hweights, Nat.zero_le (m * r * l), Nat.zero_le (m * r)]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierWeightedSum
section
/-!
# Contraction of the physical parse and histogram guesses

Sum over every bit of the flat witness input. For a valid tuple of parses exactly one
rank-and-count assignment passes the checks. Its count wires determine the unary powers
in the product, so no auxiliary multiplicity is introduced into the integer coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- A flat physical parse-guess bit indexed by query, preorder row, and field position. -/
abbrev RawPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Fin r × Fin (2 * d.val + 1) × BitSlot (recordWidth m g n)

/-- The complete auxiliary input with a rank word and a count word for each potential key. -/
abbrev AuxPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d)

/-- Regard a flat raw-bit array as a tuple of query blocks. -/
def decodeRaw (d : Fin n) (raw : RawPin m g r d → Bool) : Guess m g n r d :=
  fun i j s => raw (i, j, s)

private def rawEquiv (d : Fin n) : (RawPin m g r d → Bool) ≃ Guess m g n r d where
  toFun := decodeRaw d
  invFun := fun bs ij => bs ij.1 ij.2.1 ij.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Unary parameter factors selected by the actual guessed count wires. -/
noncomputable def guessedWeight (d : Fin n) (aux : AuxPin m g r d → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r * (2 * d.val + 1) + 1)),
    if aux (weightPin d t j) then X t ^ (2 ^ j.val) else 1

/-- The unique accepted auxiliary words apply the factors for the actual multiplicities. -/
theorem guessedWeight_canonical (d : Fin n) (bs : Guess m g n r d) :
    guessedWeight d (canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)) = bitWeight d bs := by
  simp only [guessedWeight, bitWeight, canonical_weightPin]

/-- Splitting a physical witness on disjoint pin types into independent Boolean guesses
introduces no change to the sum. -/
private theorem sum_split_pins {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq (A ⊕ B)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    ∑ z, f z = ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  calc
    _ = ∑ p : (A → Bool) × (B → Bool), f (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The checked Boolean acceptance condition and the prescribed unary factors contract to
the product of the original coefficient queries, with every physical guessed bit summed. -/
theorem weighted_sum_of_accept (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (test : ((Fin r × Fin m) ⊕ (RawPin m g r d ⊕ AuxPin m g r d) → Bool) → Bool)
    (ht : ∀ (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool),
      test (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw))) :
    (∑ z : RawPin m g r d ⊕ AuxPin m g r d → Bool,
      if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0) =
      ∏ i, labelQuery d h (x i) := by
  rw [product_eq_bit_sum]
  refine (sum_split_pins (A := RawPin m g r d) (B := AuxPin m g r d) (fun z =>
    if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0)).trans ?_
  calc
    _ = ∑ raw : RawPin m g r d → Bool,
        if Accepted d h x (decodeRaw d raw) then bitWeight d (decodeRaw d raw) else 0 := by
      apply Finset.sum_congr rfl
      intro raw _
      simp only [ht, Sum.elim_comp_inr]
      by_cases accepted : Accepted d h x (decodeRaw d raw)
      · simp [accepted, guessedWeight_canonical]
      · simp [accepted]
    _ = _ := (rawEquiv d).sum_comp fun bs =>
      if Accepted d h x bs then bitWeight d bs else 0

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFrameCodec
section
/-!
# Fixed-width numerical words and binary stack slots

The sort and arithmetic frames read most significant bits first. The stack
encoding of a natural number instead lists its bits least significant first
and ends at the last one bit. Its encoding of zero is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

def present {w : ℕ} (j : Fin w) : Expr (Fin w) :=
  Expr.disjoin (List.ofFn fun k : Fin w =>
    if j ≤ k then .input k.rev else .const false)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

def natSlot {w : ℕ} : Slots w → Expr (Fin w)
  | (j, none) => .not (present j)
  | (j, some false) => .and (present j) (.not (.input j.rev))
  | (j, some true) => .and (present j) (.input j.rev)

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Serialize a fixed-width numerical word into its padded canonical binary
stack representation, including the absent slots above its highest one bit. -/
noncomputable def natEncodeFrame (w : ℕ) : Frame (Fin w) (Slots w) :=
  (Frame.initial id).step natSlot

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Reverse the slot order and read its true-bit wire. This supplies the
leading zeroes of the fixed-width numerical word for free. -/
noncomputable def natDecodeFrame (w : ℕ) : Frame (Slots w) (Fin w) :=
  Frame.initial fun j => (j.rev,some true)

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.StackFrameArithmetic
section
/-!
# Compiling binary arithmetic on fixed-width numerical words

Both operand words are serialized and joined by the stack language's escaped
pair encoding. The result of the fixed stack program is read in big-endian
order. This construction preserves the full product, including carries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting RationalHitting.StackLanguage
open VPVNP.VerifierNetwork (Frame)
open ParseBatchSort ParseBatchCounts

/-- Wire both operands from numerical inputs into one escaped binary pair. -/
noncomputable def numericPairFrame (w W : ℕ) : Frame (Fin w ⊕ Fin w) (Slots W) :=
  (pairCodeFrame w w W).subst (Crossing.parallelFrame
    ((natEncodeFrame w).subst (Frame.initial Sum.inl))
    ((natEncodeFrame w).subst (Frame.initial Sum.inr)))

/-- Numeric pairing produces exactly the pair accepted by the arithmetic programs. -/
theorem numericPairFrame_correct {w : ℕ} (W : ℕ) (x y : Fin w → Bool) :
    (numericPairFrame w W).eval (Sum.elim x y) =
      padded W (pairCode Nat.bits Nat.bits (value x,value y)) := by
  let a := (value x).bits
  let b := (value y).bits
  have hx : (Frame.initial Sum.inl).eval (Sum.elim x y) = x := funext fun _ => by simp
  have hy : (Frame.initial Sum.inr).eval (Sum.elim x y) = y := funext fun _ => by simp
  have hp : (Crossing.parallelFrame ((natEncodeFrame w).subst (Frame.initial Sum.inl))
      ((natEncodeFrame w).subst (Frame.initial Sum.inr))).eval (Sum.elim x y) =
      Sum.elim (padded w a) (padded w b) := by
    funext i
    cases i <;> simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr,
      Frame.subst_eval, hx, hy, natEncodeFrame_correct, Sum.elim_inl, Sum.elim_inr, a, b]
  funext i
  rw [numericPairFrame, Frame.subst_eval, hp]
  exact congrFun (pairCodeFrame_correct (Wout := W) a b
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt x))
    ((Nat.size_eq_bits_len _).symm ▸ Nat.size_le.mpr (value_lt y))) i

/-- Serialization and pairing together cost at most quadratically many gates. -/
theorem numericPairFrame_size (w W : ℕ) :
    (numericPairFrame w W).size ≤ 24*w*(w+1) + 30*W*(w+1) := by
  simp only [numericPairFrame, Frame.subst_size, Crossing.parallelFrame_size,
    Frame.initial_size, zero_add]
  have h := natEncodeFrame_size w
  have hp := pairCodeFrame_size w w W
  nlinarith only [h,hp]

/-- A fixed two-input binary stack procedure becomes a polynomial-size
numerical Boolean frame when its answer fits the output word. -/
theorem binaryProcedureFrames {op : ℕ × ℕ → ℕ}
    (p : Procedure (pairCode Nat.bits Nat.bits) Nat.bits op)
    (fits : ∀ (w : ℕ) (x y : Fin w → Bool), op (value x,value y) < 2^(2*w)) :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = op (value x,value y) := by
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let wb : TimeBound := 3*TimeBound.variable
  let budget : TimeBound := 114*TimeBound.variable^2 +
    .const c * (wb + p.bound.comp wb + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,?_⟩
  intro w
  let W := 3*(w+1)
  let f := programFrame p.program p.input p.output W (p.bound.eval W)
  let out : Slots (2*w) → Slots W := fun i => (i.1.castLE (by dsimp [W]; omega), i.2)
  refine ⟨(natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W)), ?_, ?_⟩
  · simp only [Frame.subst_size, Frame.select_size, natDecodeFrame_size, Nat.add_zero]
    have hp := numericPairFrame_size w W
    have hsum : (numericPairFrame w W).size ≤ 114*(w+1)^2 := by dsimp [W] at hp; nlinarith
    apply (Nat.add_le_add hsum (hc W (p.bound.eval W))).trans
    simpa only [budget,wb,W,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,
      TimeBound.eval_variable,TimeBound.eval_numeral,TimeBound.eval_const,TimeBound.eval_comp]
      using hg (w+1) (by omega)
  · intro x y
    let pair := (value x,value y)
    have hx : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    have hy : (value y).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt y)
    have hpair : (pairCode Nat.bits Nat.bits pair).length+1 ≤ W := by
      simp only [pair,pairCode_length,W]; omega
    obtain ⟨t,ht,he⟩ := p.correct pair
    have sim := programFrame_correct p.program p.input p.output he (W := W)
      (by omega) (ht.trans (p.bound.monotone hpair))
    have hout : ((f.select out).subst (numericPairFrame w W)).eval (Sum.elim x y) =
        padded (2*w) (op pair).bits := by
      funext i
      rw [Frame.subst_eval, Frame.select_eval, numericPairFrame_correct]
      exact congrFun sim (out i)
    let result : Fin (2^(2*w)) := ⟨op pair,fits w x y⟩
    have hd := natDecodeFrame_correct result
    have hn : ((natDecodeFrame (2*w)).subst ((f.select out).subst (numericPairFrame w W))).eval
        (Sum.elim x y) = (numberWords (2*w)).symm result := by
      funext j
      rw [Frame.subst_eval,hout]
      exact congrFun hd j
    rw [hn, value_encode]

/-- An exact full-width product of two numerical words computed by a shared
Boolean frame of polynomial size, uniformly in the input word width. -/
theorem multiplicationFrames :
    ∃ C e : ℕ, ∀ w : ℕ, ∃ f : Frame (Fin w ⊕ Fin w) (Fin (2*w)),
      f.size ≤ C*(w+1)^e ∧ ∀ x y : Fin w → Bool,
        value (f.eval (Sum.elim x y)) = value x * value y := by
  apply binaryProcedureFrames Procedure.binaryMul
  intro w x y
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (value_lt x) (value_lt y)

end StackFrame

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDivision
section
/-! # Public integer divisions for shortening pools

The divisors in a direction pool and a matched block are fixed constants. Compile the actual
stack division procedure into a shared Boolean circuit on the same most-significant-bit-first
words as the public sort, including zero input and words of length zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open StackFrame ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open RationalHitting RationalHitting.StackLanguage

/-- A polynomial-size Boolean DAG computing Euclidean division by a fixed positive constant. -/
theorem fixed_division_frames (d : ℕ) (hd : 0 < d) :
    ∃ C e : ℕ, ∀ w, ∃ f : Frame (Fin w) (Fin w),
      f.size ≤ C*(w+1)^e ∧ ∀ x, value (f.eval x) = value x / d := by
  let m : {a : ℕ // 0 < a} := ⟨d,hd⟩
  have hpair : Poly (fun x : ℕ => (x,m)) := StackLanguage.Poly.id.pair (StackLanguage.Poly.const m)
  have h : Poly (fun x : ℕ => x / d) := Cover.Frame.quotient_poly.comp hpair
  obtain ⟨p⟩ := h
  obtain ⟨c,hc⟩ := programFrame_size p.program p.input p.output
  let budget : TimeBound := 12*TimeBound.variable^2 +
    .const c * (TimeBound.variable + p.bound + 3)^2
  obtain ⟨C,e,_,_,hg⟩ := budget.growth
  refine ⟨C,e,fun w => ?_⟩
  let run := programFrame p.program p.input p.output w (p.bound.eval (w+1))
  let result := (natDecodeFrame w).subst (run.subst (natEncodeFrame w))
  refine ⟨result,?_,fun x => ?_⟩
  · have hcodec : (natEncodeFrame w).size ≤ 12*(w+1)^2 := (natEncodeFrame_size w).trans (by nlinarith)
    have hcost := hc w (p.bound.eval (w+1))
    simp only [result,Frame.subst_size,natDecodeFrame_size,add_zero]
    apply (Nat.add_le_add hcodec hcost).trans
    calc
      _ ≤ 12*(w+1)^2 + c*((w+1) + p.bound.eval (w+1) + 3)^2 := by gcongr; omega
      _ ≤ _ := by simpa [budget] using hg (w+1) (by omega)
  · have hl : (value x).bits.length ≤ w := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr (value_lt x)
    obtain ⟨t,ht,he⟩ := p.correct (value x)
    have hlen : (code (value x)).length + 1 ≤ w+1 := Nat.add_le_add_right hl 1
    have hrun := programFrame_correct p.program p.input p.output he (W := w) hl
      (ht.trans (p.bound.monotone hlen))
    have hr : (run.subst (natEncodeFrame w)).eval x = padded w (value x / d).bits := by
      funext j
      rw [Frame.subst_eval, natEncodeFrame_correct]
      exact congrFun hrun j
    let q : Fin (2^w) := ⟨value x / d, (Nat.div_le_self _ _).trans_lt (value_lt x)⟩
    have heq : result.eval x = (numberWords w).symm q := by
      funext j
      rw [show result.eval x j = (natDecodeFrame w).eval ((run.subst (natEncodeFrame w)).eval x) j
        by simp only [result, Frame.subst_eval], hr]
      exact congrFun (natDecodeFrame_correct q) j
    rw [heq,value_encode]

end Packing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CoverDeckTranslationKeys
section
/-!
# Translated lookup keys for a digit of a product deck motion

For each candidate translation and residue, modular quaternion multipliers
compute the translated address used by the sparse histogram lookup. The
network uses one multiplication per factor and query row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- All translated histogram read addresses at one level. Each row is
obtained by left multiplication by its candidate's dynamic translation. -/
theorem translationKeys_frames :
    ∃ C e : ℕ, ∀ q d m : ℕ, ∃ f :
      Frame (Fin m × Fin (keyWidth q d)) (Fin m × (Fin q → Deck d) × Fin (keyWidth q d)),
      f.size ≤ 1 + (m * (Fintype.card (Fin q → Deck d) * q)) * (3 * width d + C * (d+1)^e) ∧
      ∀ (c : Fin m → Fin q → Deck d) j v b,
        f.eval (fun p => keyWord q d (c p.1) p.2) (j,v,b) = keyWord q d (c j * v) b := by
  obtain ⟨C,e,hce⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q d m
  obtain ⟨mul,hsize,heval⟩ := hce d
  let J := Fin m × (Fin q → Deck d) × Fin q
  let S := Fin m × Fin (keyWidth q d)
  let left (p : J) : Frame S (Slots (width d)) := Frame.initial (fun b => (p.1,keySlots q d (p.2.2,b)))
  let right (p : J) : Frame S (Slots (width d)) :=
    (Frame.initial (Empty.elim : Empty → S)).step fun b => .const (deckWires d (p.2.1 p.2.2) b)
  let single (p : J) := mul.subst (Crossing.parallelFrame (left p) (right p))
  have hs (p : J) : (single p).size ≤ 3*width d + C*(d+1)^e := by
    have hr := Frame.step_size_le (Frame.initial (Empty.elim : Empty → S))
      (fun b : Slots (width d) => .const (deckWires d (p.2.1 p.2.2) b)) 1 (fun _ => le_rfl)
    have hr' : (right p).size ≤ 3*width d := by simpa [right,Slots,mul_comm] using hr
    simpa [single,left] using Nat.add_le_add hr' hsize
  have hev (p : J) (c : Fin m → Fin q → Deck d) :
      (single p).eval (fun z => keyWord q d (c z.1) z.2) =
      deckWires d ((c p.1 * p.2.1) p.2.2) := by
    let x : S → Bool := fun z => keyWord q d (c z.1) z.2
    have hpair : (Crossing.parallelFrame (left p) (right p)).eval x =
        Sum.elim (deckWires d (c p.1 p.2.2)) (deckWires d (p.2.1 p.2.2)) := by
      funext a
      cases a <;> simp [left,right,x,StatementCircuit.Expr.eval]
    funext b
    simpa [single,← show x = (fun z => keyWord q d (c z.1) z.2) from rfl,hpair] using
      congrFun (heval (c p.1 p.2.2) (p.2.1 p.2.2)) b
  obtain ⟨all,ha,hal⟩ := Crossing.exists_parallelFrames (out := fun _ : J => Slots (width d)) single
  let lookup (p : Fin m × (Fin q → Deck d) × Fin (keyWidth q d)) : Σ _ : J, Slots (width d) :=
    let i := (keySlots q d).symm p.2.2
    ⟨(p.1,p.2.1,i.1),i.2⟩
  refine ⟨all.select lookup,?_,?_⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hs p)
    simpa [J] using ha.trans (Nat.add_le_add_left h 1)
  · intro c j v b
    simp only [Frame.select_eval,lookup,hal]
    exact congrFun (hev (j,v,((keySlots q d).symm b).1) c) ((keySlots q d).symm b).2

/-- The gate cost of all lookup requests and child outputs, after identifying
the parent once in its table. -/
theorem childRequests_frames :
    ∃ C e : ℕ, ∀ q d : ℕ, ∃ f :
      Frame (Fin (keyWidth q d))
        ((Fin (childCount q d) × Fin (keyWidth q (d+1))) ⊕
        (Fin (childCount q d) × (Fin q → Deck (d+1)) × Fin (keyWidth q (d+1)))),
      f.size ≤ (childrenFrame q d).size + 1 +
        (childCount q d * (Fintype.card (Fin q → Deck (d+1)) * q)) *
          (3 * width (d+1) + C * (d+1+1)^e) ∧
      (∀ u j b, f.eval (keyWord q d u) (.inl (j,b)) = keyWord q (d+1) (childAt q d u j) b) ∧
      ∀ u j v b, f.eval (keyWord q d u) (.inr (j,v,b)) =
        keyWord q (d+1) (childAt q d u j * v) b := by
  obtain ⟨C,e,hce⟩ := translationKeys_frames
  refine ⟨C,e,?_⟩
  intro q d
  obtain ⟨f,hs,h⟩ := hce q (d+1) (childCount q d)
  refine ⟨f.withInput.subst (childrenFrame q d),?_,?_,?_⟩
  · simpa [Nat.add_assoc] using Nat.add_le_add_left hs (childrenFrame q d).size
  · intro u j b
    simp [childrenFrame_eval]
  · intro u j v b
    have hu : (childrenFrame q d).eval (keyWord q d u) =
        (fun p => keyWord q (d+1) (childAt q d u p.1) p.2) :=
      funext fun p => childrenFrame_eval q d u p.1 p.2
    simpa [hu] using h (childAt q d u) j v b

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionStageFrames
section
/-!
# Wiring all signed stages to one Boolean input

Every vertex compares the bits of its terminal and mode against the possible
labels. It reads the shared occupation masks directly from the two adjacent
boundaries. The energy tests and local signed verifiers run in parallel.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size)

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

noncomputable def stageExpr (f : Checkers w left b) (i : Fin d) :
    Query (2^m) (leastEnergy m) (i.val*leastEnergy m) ⊕ Fin (f i).guesses → Expr (Raw f)
  | .inl (.inl x) => OracleBinaryTarget.expr (fun k => .inl (i.rev,k)) x.val
  | .inl (.inr (.inl j)) => OracleBinaryTarget.expr (fun k => .inr (.inl (i.rev,k))) j.val
  | .inl (.inr (.inr (.inl k))) => .input (.inr (.inr (.inl ⟨i.castSucc,k⟩)))
  | .inl (.inr (.inr (.inr k))) =>
    .input (.inr (.inr (.inl ⟨i.succ,k.cast (Nat.succ_mul i.val (leastEnergy m)).symm⟩)))
  | .inr k => .input (.inr (.inr (.inr ⟨i,k⟩)))

/-- The local signed flags read from the shared inputs and the private witness block. -/
noncomputable def stageFrame (f : Checkers w left b) (i : Fin d) : Frame (Raw f) Bool :=
  (f i).frame.subst ((Frame.initial id).step (stageExpr f i))

private theorem stageExpr_encode (f : Checkers w left b) (i : Fin d) (g : Data f) :
    (fun k => (stageExpr f i k).eval (encode f g)) =
      Sum.elim (stageQuery i g.1 g.2.1 g.2.2.1) (g.2.2.2 i) := by
  funext k
  rcases k with (x | j | v | v) | a
  · change (OracleBinaryTarget.expr _ x.val).eval _ = decide (x = g.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inl (i.rev,k) : Raw f)) x.val
      (g.1 i.rev).val (g.1 i.rev).isLt (encode f g)
      (fun a => (LiveHeader.testBit_wordBits (g.1 i.rev) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · change (OracleBinaryTarget.expr _ j.val).eval _ = decide (j = g.2.1 i.rev)
    rw [OracleBinaryTarget.expr_eval (fun k => (.inr (.inl (i.rev,k)) : Raw f)) j.val (g.2.1 i.rev).val
      ((g.2.1 i.rev).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)) (encode f g)
      (fun a => (LiveHeader.testBit_wordBits ((g.2.1 i.rev).castLE (Nat.le_pow_clog Nat.one_lt_two _)) a).symm)]
    simp [Fin.ext_iff, eq_comm]
  · exact (stageQuery_old ..).symm
  · exact (stageQuery_next ..).symm
  · rfl

/-- Correctness of the wiring at every canonical guess, before summing local paths. -/
theorem stageFrame_encode (f : Checkers w left b) (i : Fin d) (g : Data f) (sign : Bool) :
    (stageFrame f i).eval (encode f g) sign = stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i sign := by
  have init : (Frame.initial (id : Raw f → Raw f)).eval (encode f g) = encode f g :=
    funext (fun k => Frame.initial_eval id _ k)
  rw [stageFrame, Frame.subst_eval]
  change (f i).frame.eval _ sign = (f i).frame.eval _ sign
  congr 1
  funext k
  rw [Frame.step_eval, init]
  exact congrFun (stageExpr_encode f i g) k

/-- Gate bound for a wired stage, including the input comparators. -/
theorem stageFrame_size (f : Checkers w left b) (i : Fin d) :
    (stageFrame f i).size ≤ (f i).frame.size +
      (2^m + 2*leastEnergy m + i.val*leastEnergy m + (i.val*leastEnergy m + leastEnergy m) +
        (f i).guesses) * (3*(m + Nat.clog 2 (2*leastEnergy m))+2) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw f → Raw f)) (stageExpr f i)
    (3*(m + Nat.clog 2 (2*leastEnergy m))+2) (by
      rintro ((k|k|k|k)|k)
      · have := OracleBinaryTarget.expr_size_le (fun j : Fin m => (Sum.inl (i.rev,j) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      · have := OracleBinaryTarget.expr_size_le
          (fun j : Fin (Nat.clog 2 (2*leastEnergy m)) => (Sum.inr (Sum.inl (i.rev,j)) : Raw f)) k.val
        change (OracleBinaryTarget.expr _ _).size ≤ _
        omega
      all_goals change 1 ≤ _; omega)
  simp only [Frame.initial_size, zero_add, Query, Fintype.card_sum, Fintype.card_fin] at h
  rw [stageFrame, Frame.subst_size, add_comm]
  apply Nat.add_le_add_left
  simpa only [Nat.add_assoc] using h

/-- The validity bit is obtained by reusing the occupancy bits for the appropriate boundary. -/
noncomputable def stateFrame (f : Checkers w left b) (i : Fin (d+1)) : Frame (Raw f) Unit :=
  (StateIndex.validFrame (i.val * leastEnergy m)).subst
    (Frame.initial (fun k => .inr (.inr (.inl ⟨i,k⟩))))

@[simp] theorem stateFrame_eval (f : Checkers w left b) (i : Fin (d+1)) (r : Raw f → Bool) :
    (stateFrame f i).eval r () = (StateIndex.validFrame _).eval (readState f r i) () := by
  rw [stateFrame, Frame.subst_eval]
  congr 1
  funext k
  exact Frame.initial_eval _ _ _

@[simp] theorem stateFrame_size (f : Checkers w left b) (i : Fin (d+1)) :
    (stateFrame f i).size = (StateIndex.validFrame (i.val * leastEnergy m)).size := by
  simp [stateFrame]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierJoined
section
/-! # Joining the shared batch parse verifier and the sparse histogram verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- Actual free inputs, in the order external query, guessed records, guessed marker data. -/
abbrev Pins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ ((Fin r × RowPins m g n d) ⊕
    ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d))

def treeInput (d : Fin n) : BatchPins m g n r d → Pins m g n r d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

noncomputable def histogramInput (d : Fin n) :
    HistogramPin (Use r d) (labelWidth m g n) (histogramWidth m g r d) → Pins m g n r d
  | .inl ((i,j),k) => .inr (.inl (i,j,labelPins m g n k))
  | .inr v => .inr (.inr v)

/-- Compile one AND of both accepting wires. All occurrence bits are shared
between the two verifiers, including all repeated input uses inside each verifier. -/
noncomputable def joined (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    Frame (Pins m g n r d) Unit :=
  (Crossing.parallelFrame
    (trees.subst (Frame.initial (treeInput d)))
    ((histogramFrame (histogramLayout m g r d)).subst (Frame.initial (histogramInput d)))).step
    (fun _ => .and (.input (.inl ())) (.input (.inr ())))

/-- The assembled circuit accepts exactly one histogram transcript for each
valid raw parse tuple. Malformed record tuples are always rejected. -/
theorem joined_eval (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) (raw : Fin r × RowPins m g n d → Bool)
    (aux : ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d) → Bool) :
    let bs : Guess m g n r d := fun i j k => raw (i,j,k)
    (joined d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) () = true ↔
      Accepted d h x bs ∧ aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) := by
  let bs : Guess m g n r d := fun i j k => raw (i,j,k)
  let z : Pins m g n r d → Bool := Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)
  have ht : (Frame.initial (treeInput (m := m) (g := g) (r := r) d)).eval z = batchInput d x bs := by
    funext v
    cases v <;> simp [treeInput, batchInput, z, bs]
  have hh : (Frame.initial (histogramInput (m := m) (g := g) (r := r) d)).eval z =
      Sum.elim (occurrenceBits bs) aux := by
    funext v
    cases v <;> simp [histogramInput, occurrenceBits, z, bs]
  change (joined d trees).eval z () = true ↔ _
  simp only [joined, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, ht, hh, he,
    histogramFrame_eval_iff_eq_canonicalGuess, bs]

/-- The joined circuit charges the two subcircuits once and adds only their
single accepting conjunction. -/
theorem joined_size (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    (joined d trees).size ≤ trees.size +
      3000 * 2 ^ histogramWidth m g r d * (histogramWidth m g r d + 2)^3 + 3 := by
  unfold joined
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_unit, one_mul]
  gcongr
  exact histogramFrame_size_per_row _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchVerifierNetwork
section
/-!
# The batched query network and its near-linear cost

The physical pin of each parameter/count-bit pair carries a single unary
weight. All other gates, all consistency checks and all fanout tensors have
Boolean entries. Both the exact contraction and the gate budget refer to the
same shared circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial


variable {m g n r : ℕ}

/-- One and only one unary site for each parameter and each significant exponent bit. -/
abbrev WeightSites (m g r : ℕ) {n : ℕ} (d : Fin n) :=
  GrammarLabel (Fin m × Bool) (Fin g) n × Fin (Nat.clog 2 (r*(2*d.val+1)+1))

/-- Feed the physical guess carrying each exponent bit into its unary site. -/
noncomputable def weightedPin {d : Fin n} (j : WeightSites m g r d) :
    RawPin m g r d ⊕ AuxPin m g r d := .inr (weightPin d j.1 j.2)

/-- The two entries at a weighted vertex are exactly `1` and `X_t^(2^j)`. -/
noncomputable def unaryWeight {d : Fin n} (j : WeightSites m g r d) (b : Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  if b then X j.1 ^ (2^j.2.val) else 1

/-- All external bits and private guesses enter one shared binary-gate table. -/
noncomputable def verifier (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  (joined d trees).circuit ()

/-- The physical, degree-three network for a verified parse circuit. -/
noncomputable abbrev queryLayout (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  BooleanLayout.layout (verifier d trees) (weightedPin (d := d))

/-- Contracting all of the internal wires gives the original product over all `r`
paired-monomial queries as a formal polynomial in the grammar parameters. -/
theorem queryLayout_value (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) :
    let L := queryLayout d trees
    L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i) := by
  apply (BooleanLayout.value_eq (verifier d trees) (weightedPin (d := d)) unaryWeight (fun ij => x ij.1 ij.2)).trans
  have accept (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool) :
      (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw)) := by
    rw [verifier, Frame.circuit_eval]
    exact joined_eval d h trees he x raw aux
  classical
  trans ∑ w : RawPin m g r d ⊕ AuxPin m g r d → Bool,
    if (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) then guessedWeight d (w ∘ Sum.inr) else 0
  · apply Finset.sum_congr (Finset.ext fun w => by simp)
    intro w _
    by_cases hw : (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) = true
    · simp only [hw, ite_true, Fintype.prod_prod_type, WeightSites, guessedWeight, unaryWeight, weightedPin, Function.comp_apply]
      apply Finset.prod_congr (Finset.ext fun t => by simp)
      intro t _
      apply Finset.prod_congr (Finset.ext fun j => by simp)
      intro j _
      rfl
    · simp [hw]
  · exact weighted_sum_of_accept d h x (verifier d trees).eval accept

/-- The budget for the compiled query network includes all gate, histogram, fanout,
input and unary sites. Constants are absolute. -/
theorem queryLayout_volume (d : Fin m) (trees : Frame (BatchPins m g m r d) Unit)
    (hb : HistogramBudget m g r d) (hr : 0 < r)
    (ht : trees.size ≤ 1000607 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) :
    let L := queryLayout d trees
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
      180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3 := by
  let l := Nat.clog 2 (2*m*r)+3
  let T := m*r*l^3
  have hT : 1 ≤ T := Nat.mul_pos (Nat.mul_pos ((Nat.zero_le d.val).trans_lt d.isLt) hr) (Nat.pow_pos (by dsimp [l]; omega : 0 < l))
  have bound := BooleanLayout.volume_bound (verifier d trees) (weightedPin (d := d))
  apply bound.trans
  have hgate : (joined d trees).size ≤ trees.size + (histogramFrame (histogramLayout m g r d)).size + 3 := by
    unfold joined
    apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
    simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_unit, one_mul, le_refl]
  have hh := hb.gates
  have lift : (Nat.clog 2 (2*m*r)+1)^3 ≤ l^3 := Nat.pow_le_pow_left (by dsimp [l]; omega) 3
  have hhist : (histogramFrame (histogramLayout m g r d)).size ≤ 1152000*T := by
    exact hh.trans ((Nat.mul_le_mul_left _ lift).trans_eq (by dsimp [T]; ring))
  have htree : trees.size ≤ 1000607*T := ht.trans_eq (by dsimp [T,l]; ring)
  have hc := Frame.circuitSize_le (joined d trees) ()
  have hw := hb.wires
  have hw' : Fintype.card (Fin r × Fin m) + Fintype.card (RawPin m g r d ⊕ AuxPin m g r d) +
      Fintype.card (WeightSites m g r d) ≤ 20*T := by
    have hl : Nat.clog 2 (2*m*r)+1 ≤ l^3 := (show Nat.clog 2 (2*m*r)+1 ≤ l by dsimp [l]; omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) l)
    calc
      _ = m*r + r*(2*d.val+1)*labelWidth m g m + 2*2^labelWidth m g m*histogramWidth m g r d +
          Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m)*Nat.clog 2 (r*(2*d.val+1)+1)  := by
          simp only [RawPin, AuxPin, ArithmeticPin, WeightSites, Fintype.card_prod, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool, labelWidth, ParseRecords.BitSlot]
          ring
      _ ≤ _ := hw.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by dsimp [T]; ring))
  change 20 * (_ + (joined d trees).circuitSize () + 1) ≤ _
  rw [Nat.mul_assoc 180000000 (m*r)]
  change Fintype.card (Fin r × Fin m) + Fintype.card (Fin r × RowPins m g m d ⊕
    ArithmeticPin (2^labelWidth m g m) (histogramWidth m g r d)) + Fintype.card (WeightSites m g r d) ≤ 20*T at hw'
  change _ ≤ 180000000*T
  omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionAssembly
section
/-!
# Assembling the complete signed side verifier

A terminal or bridge output lights exactly one flag in its group. Each signed
stage supplies a negative flag. The acceptance output combines all the energy
and mode tests with the requirement that each local path has a nonzero sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit (Expr.eval Expr.size Expr.disjoin
  Expr.eval_disjoin_true Expr.size_disjoin_le Expr.not Expr.input)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Output monomial labels, together with the single sign flag for each stage. -/
abbrev Labels (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Fin d

private abbrev Bus (d p m : ℕ) := FusionFlags.Output d p m ⊕ (Fin d × Bool) ⊕ Fin (d+1)

private def flagSource (f : Checkers w left b) :
    FusionFlags.EncodedInput d m (Nat.clog 2 (2*leastEnergy m)) (d*leastEnergy m) → Raw f
  | .inl pair => .inl pair
  | .inr (.inl pair) => .inr (.inl pair)
  | .inr (.inr k) => .inr (.inr (.inl ⟨Fin.last d,k⟩))

private noncomputable def externalFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Frame (Raw f) (FusionFlags.Output d p m) := (FusionFlags.frame addr).subst (Frame.initial (flagSource f))

private theorem external_encode (f : Checkers w left b) (g : Data f) :
    (Frame.initial (flagSource f)).eval (encode f g) =
      FusionFlags.encoded g.1 g.2.1 (g.2.2.1 (Fin.last d)) := by
  funext k
  rw [Frame.initial_eval]
  rcases k with ⟨i,j⟩ | ⟨i,j⟩ | j
  · exact (LiveHeader.testBit_wordBits (g.1 i) j).symm
  · exact (LiveHeader.testBit_wordBits ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) j).symm
  · rfl

private def allExpr {n : ℕ} {X : Type*} (e : Fin n → Expr X) : Expr X :=
  .not (.disjoin (List.ofFn fun i => .not (e i)))

private theorem allExpr_eval {n : ℕ} {X : Type*} (e : Fin n → Expr X) (x : X → Bool) :
    (allExpr e).eval x = true ↔ ∀ i, (e i).eval x = true := by
  rw [allExpr, Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  rw [Expr.eval_disjoin_true]
  simp only [List.mem_ofFn, exists_exists_eq_and, not_exists, Expr.eval, Bool.not_eq_true']
  simp

private theorem allExpr_size {n : ℕ} {X : Type*} (e : Fin n → Expr X) (N : ℕ)
    (h : ∀ i, (e i).size ≤ N) : (allExpr e).size ≤ n*(N+2)+2 := by
  have h₁ := Expr.size_disjoin_le (List.ofFn fun i => Expr.not (e i)) (N+1) (by
    rintro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact Nat.add_le_add_right (h i) 1)
  simp only [List.length_ofFn, show N+1+1 = N+2 by omega] at h₁
  change _ + 1 ≤ _
  omega

private def distinctFlags {X : Type*} (a c : X) : Expr X :=
  .or (.and (.input a) (.not (.input c))) (.and (.not (.input a)) (.input c))

private theorem distinct_eval {X : Type*} (a c : X) (x : X → Bool) :
    (distinctFlags a c).eval x = true ↔ x a ≠ x c := by
  cases ha : x a <;> cases hc : x c <;> simp [distinctFlags, Expr.eval, ha, hc]

private def outputExpr : Option (Labels d p m) → Expr (Bus d p m)
  | none => .and (.input (.inl (.inr ()))) (.and
      (allExpr (fun i => .input (.inr (.inr i))))
      (allExpr (fun i => distinctFlags (.inr (.inl (i,false))) (.inr (.inl (i,true))))))
  | some (.inl label) => .input (.inl (.inl label))
  | some (.inr i) => .input (.inr (.inl (i,true)))

private theorem outputExpr_size (t : Option (Labels d p m)) : (outputExpr t).size ≤ 30*(d+2) := by
  rcases t with _ | (label | i)
  · have h₁ := allExpr_size (fun i : Fin (d+1) => Expr.input (.inr (.inr i) : Bus d p m)) 1 (fun _ => le_rfl)
    have h₂ := allExpr_size (fun i : Fin d => distinctFlags (.inr (.inl (i,false)) : Bus d p m)
      (.inr (.inl (i,true)))) 9 (fun _ => le_rfl)
    simp only [outputExpr, Expr.size]
    omega
  · change 1 ≤ _
    omega
  · change 1 ≤ _
    omega

/-- Semantic and size guarantees for the complete Boolean verifier of a side. -/
structure CompleteFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) where
  /-- The sole shared Boolean frame, with acceptance at `none`. -/
  circuit : Frame (Raw f) (Option (Labels d p m))
  /-- Gate count before the standard weighted-CNF compilation. -/
  size_le : circuit.size ≤ (FusionFlags.frame addr).size +
    (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
    (1 + d + (d+p)*2^m)*(30*(d+2))
  /-- Acceptance excludes invalid state or mode encodings and all zero-valued paths. -/
  accepted : ∀ r, circuit.eval r none = true ↔ legal f r ∧
    ∀ i, (stageFrame f i).eval r false ≠ (stageFrame f i).eval r true
  /-- On canonical paths the variable flags report exactly their external word values. -/
  flag : ∀ (g : Data f) i z, circuit.eval (encode f g) (some (.inl (i,z))) =
    decide (Sum.elim g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) i = z)
  /-- The negative local flags are individually available for the product of signs. -/
  negative : ∀ (g : Data f) i, circuit.eval (encode f g) (some (.inr i)) =
    stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2 i true

/-- A single finite circuit produces all the weighted flags, including the common
acceptance predicate, with additive cost for the shared stage programs. -/
theorem exists_fullFrame (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    Nonempty (CompleteFrame f addr) := by
  obtain ⟨st, stSize, stEval⟩ := exists_parallelFrames (stageFrame f)
  obtain ⟨vs, vsSize, vsEval⟩ := exists_parallelFrames (stateFrame f)
  let bus := parallelFrame (externalFrame f addr) (parallelFrame
    (st.select (fun k : Fin d × Bool => ⟨k.1,k.2⟩)) (vs.select (fun i => ⟨i,()⟩)))
  let F := bus.step (outputExpr (d := d) (p := p) (m := m))
  have hext r (j : FusionFlags.Output d p m) : bus.eval r (.inl j) =
      (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) j := by
    simp [bus, externalFrame]
  have hst r i sign : bus.eval r (.inr (.inl (i,sign))) = (stageFrame f i).eval r sign := by
    simp [bus, stEval]
  have hv r i : bus.eval r (.inr (.inr i)) = (stateFrame f i).eval r () := by
    simp only [bus, parallelFrame_eval_inr, Frame.select_eval, vsEval]
  have hmode r : (FusionFlags.frame addr).eval ((Frame.initial (flagSource f)).eval r) (.inr ()) = true ↔
      ∀ i, (readMode f r i).val < 2*leastEnergy m := by
    rw [FusionFlags.frame_modeValid]
    apply forall_congr'
    intro i
    have eq : (fun k => (Frame.initial (flagSource f)).eval r (.inr (.inl (i,k)))) =
        (fun k => r (.inr (.inl (i,k)))) := funext (fun _ => Frame.initial_eval _ _ _)
    rw [eq]
    rfl
  refine ⟨⟨F, ?_, ?_, ?_, ?_⟩⟩
  · have h := Frame.step_size_le bus outputExpr (30*(d+2)) outputExpr_size
    have hc : Fintype.card (Option (Labels d p m)) = 1+d+(d+p)*2^m := by simp [Labels]; omega
    simp only [bus, externalFrame, parallelFrame_size, Frame.select_size, Frame.subst_size,
      Frame.initial_size, zero_add, hc] at h
    apply h.trans
    omega
  · intro r
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, Bool.and_eq_true, allExpr_eval, distinct_eval,
      hext, hst, hv, stateFrame_eval, hmode, legal]
    exact and_assoc.symm
  · intro g i z
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hext, external_encode, FusionFlags.frame_flag]
  · intro g i
    simp only [F, Frame.step_eval, outputExpr, Expr.eval, hst, stageFrame_encode]

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionBudget
section
/-! # Uniform sizes of the Boolean blocks in an iterated crossing

One envelope bounds the word lengths, cutoffs, and both resources of every
local signed checker. The resulting gate bounds are independent of the
orientations and of the chosen side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Common bound on the scalar resource of any stage, expressed in the alphabet size. -/
def checkerCap (q : ℕ) : ℕ := (q+2)^420

/-- An envelope for all blocks before combining their Boolean outputs. -/
def blockCap (B : ℕ) : ℕ := 256*(B+1)^5

/-- The polynomial for local resource bounds has absolute degree and coefficient. -/
theorem checkerCap_polynomial : VPVNP.PolynomiallyBounded checkerCap :=
  (VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 420

/-- The local resource envelope is closed under the shared word and state checks. -/
theorem blockCap_polynomial : VPVNP.PolynomiallyBounded blockCap :=
  (VPVNP.PolynomiallyBounded.const 256).mul (VPVNP.PolynomiallyBounded.succ.pow 5)

set_option exponentiation.threshold 512 in
private theorem square_le_cap (q : ℕ) : (q+2)^2 ≤ checkerCap q :=
  @Nat.pow_le_pow_right (q+2) (Nat.zero_lt_succ _) 2 420 (by decide)

/-- All the parameters used in the fusion blocks, in the case of the paper's
polynomial local checkers. -/
theorem checkerCap_dimensions {m d p : ℕ} (hd : d ≤ m) (hp : p ≤ 2^m)
    (hH : 2*leastEnergy m ≤ 2^m) :
    let q := 2^m; let B := checkerCap q
    d ≤ B ∧ p ≤ B ∧ m ≤ B ∧ q ≤ B ∧ 2*leastEnergy m ≤ B ∧
    Nat.clog 2 (2*leastEnergy m) ≤ B ∧ d*leastEnergy m ≤ B := by
  let q := 2^m
  have hm : m ≤ q := Nat.lt_two_pow_self.le
  have hq : q ≤ checkerCap q := by
    refine (Nat.le_add_right q 2).trans ?_
    simpa only [checkerCap, pow_one] using Nat.pow_le_pow_right
      (show 0 < q+2 by omega) (by decide : 1≤420)
  have hlog : Nat.clog 2 (2*leastEnergy m) ≤ 2*leastEnergy m :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨(hd.trans hm).trans hq, hp.trans hq, hm.trans hq, hq, hH.trans hq,
    hlog.trans (hH.trans hq), ?_⟩
  calc
    _ ≤ q*q := Nat.mul_le_mul (hd.trans hm) (by omega)
    _ ≤ (q+2)^2 := by rw [pow_two]; gcongr <;> omega
    _ ≤ checkerCap q := square_le_cap q

/-- Count the physical input bits, including one shared mask per stage boundary. -/
theorem raw_card_le (f : Checkers w left b) (B : ℕ) (hd : d ≤ B) (hm : m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hg : ∀ i, (f i).guesses ≤ B) : Fintype.card (Raw f) ≤ blockCap B := by
  have hstates : ∑ i : Fin (d+1), i.val*leastEnergy m ≤ (d+1)*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ =>
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE))
    simp
  have hgs : ∑ i : Fin d, (f i).guesses ≤ d*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ => hg i))
    simp
  simp only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ d*m + (d*Nat.clog 2 (2*leastEnergy m) + ((d+1)*B + d*B)) := by gcongr
    _ ≤ B*B + (B*B + ((B+1)*B + B*B)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one local checker after reading the shared query bits. -/
theorem stage_size_le (f : Checkers w left b) (i : Fin d) (B : ℕ)
    (hq : 2^m ≤ B) (hm : m ≤ B) (hH : 2*leastEnergy m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hs : (f i).frame.size ≤ B) (hg : (f i).guesses ≤ B) :
    (stageFrame f i).size ≤ blockCap B := by
  have h₁ : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ i.isLt.le).trans hE
  have h₂ : i.val*leastEnergy m + leastEnergy m ≤ B := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans hE
  calc
    _ ≤ _ := stageFrame_size f i
    _ ≤ B+(B+B+B+B+B)*(3*(B+B)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one mask validity check. -/
theorem state_size_le (f : Checkers w left b) (i : Fin (d+1)) (B : ℕ)
    (hE : d*leastEnergy m ≤ B) : (stateFrame f i).size ≤ blockCap B := by
  have hi : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE
  rw [stateFrame_size]
  calc
    _ ≤ _ := StateIndex.validFrame_size _
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for the final ranking and all terminal and bridge one-hot flags. -/
theorem flags_size_le {M E p : ℕ} (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)
    (B : ℕ) (hd : d ≤ B) (hp : p ≤ B) (hm : m ≤ B) (hq : 2^m ≤ B)
    (hM : M ≤ B) (hlog : Nat.clog 2 M ≤ B) (hE : E ≤ B) :
    (FusionFlags.frame addr).size ≤ blockCap B := by
  calc
    _ ≤ _ := FusionFlags.frame_size addr
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) +
      ((B+B)*B+B*B) + ((B+B)*B+1)*(B*3+2+B*(B*(B*3+3)+3)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Resource allowance for the complete gate frame, including its final acceptance
and output-selection layer. -/
def fullCap (B : ℕ) : ℕ := 1024*(B+2)^7

/-- Source length at which the signed universal family has room for the weighted
Boolean transcript of any crossing orientation. -/
def sourceCap (q : ℕ) : ℕ := 100000000000 * (fullCap (checkerCap q) + 1)^6

/-- The orientation-independent source length is an absolute polynomial in the alphabet size. -/
theorem sourceCap_polynomial : VPVNP.PolynomiallyBounded sourceCap := by
  have h : VPVNP.PolynomiallyBounded fullCap :=
    (VPVNP.PolynomiallyBounded.const 1024).mul ((VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 7)
  exact (VPVNP.PolynomiallyBounded.const 100000000000).mul
    (((h.comp checkerCap_polynomial).add (.const 1)).pow 6)

/-- The gate allowance for one block fits the complete-frame allowance. -/
theorem blockCap_le_fullCap (B : ℕ) : blockCap B ≤ fullCap B := by
  unfold blockCap fullCap
  ring_nf
  omega

/-- The output slots consist of the signed flags and the external one-hot bits. -/
theorem output_count_le_fullCap {B d p q : ℕ} (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B) :
    d+(d+p)*q ≤ fullCap B := by
  calc
    _ ≤ B+(B+B)*B := by gcongr
    _ ≤ _ := by unfold fullCap; ring_nf; omega

/-- Sum the actual stage lists and include the cost of the final layer that reads
the shared status and output wires. -/
theorem total_size_le_fullCap {B d p q flags size : ℕ} (stage : Fin d → ℕ)
    (state : Fin (d+1) → ℕ) (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hf : flags ≤ blockCap B) (hg : ∀ i, stage i ≤ blockCap B)
    (hs : ∀ i, state i ≤ blockCap B)
    (hall : size ≤ flags + (1 + ∑ i, stage i) + (1 + ∑ i, state i) +
      (1+d+(d+p)*q) * (30*(d+2))) : size ≤ fullCap B := by
  have hstage : ∑ i, stage i ≤ d*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hg i)
  have hstate : ∑ i, state i ≤ (d+1)*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hs i)
  refine hall.trans ?_
  calc
    _ ≤ blockCap B + (1 + d*blockCap B) + (1 + (d+1)*blockCap B) +
      (1+d+(d+p)*q) * (30*(d+2)) := by gcongr
    _ ≤ blockCap B + (1 + B*blockCap B) + (1 + (B+1)*blockCap B) +
      (1+B+(B+B)*B) * (30*(B+2)) := by gcongr
    _ ≤ fullCap B := by unfold blockCap fullCap; ring_nf; omega

/-- The three resource premises of the weighted-frame projection, uniformly over
the crossing's orientation and side. The input is the physical shared-bit layout. -/
theorem side_resources {p size : ℕ} (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (hd : d ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (locals : ∀ i, (f i).guesses ≤ checkerCap (2^m) ∧ (f i).frame.size ≤ checkerCap (2^m))
    (hall : size ≤ (FusionFlags.frame addr).size +
      (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
      (1+d+(d+p)*2^m) * (30*(d+2))) :
    let B := fullCap (checkerCap (2^m))
    Fintype.card (Raw f) ≤ B ∧ d+(d+p)*2^m ≤ B ∧ size ≤ B := by
  obtain ⟨hd', hp', hm', hq', hH', hlog, hE⟩ := checkerCap_dimensions hd hp hH
  refine ⟨(raw_card_le f _ hd' hm' hlog hE (fun i => (locals i).1)).trans
    (blockCap_le_fullCap _), output_count_le_fullCap hd' hp' hq', ?_⟩
  apply total_size_le_fullCap _ _ hd' hp' hq' _ _ _ hall
  · exact flags_size_le addr _ hd' hp' hm' hq' hH' hlog hE
  · exact fun i => stage_size_le f i _ hq' hm' hH' hlog hE (locals i).2 (locals i).1
  · exact fun i => state_size_le f i _ hE

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CrossingFusionProjection
section
/-!
# Specialization to the signed universal path polynomial

The complete Boolean frame emits one variable for each selected external
group label and a scalar `-1` for each negative local path. Its weighted
sum is exactly the side polynomial. A signed weighted-CNF query places
this sum in the universal family by literal projection at all sufficiently
large input lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP MvPolynomial
open scoped Classical

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- The variable weights of the external flags and the minus-one weight of each signed stage. -/
def labelWeights (R : Type*) [CommRing R] : Projection R (Labels d p m) ((Fin d ⊕ Fin p) × Fin (2^m)) :=
  Sum.elim Sum.inl (fun _ => Sum.inr (-1))

private theorem signProduct {i : Fin d} (s : Fin d → Bool → Bool) (h : s i false ≠ s i true) :
    signValue (s i) = if s i true then -1 else 1 := by
  cases hf : s i false <;> cases ht : s i true <;> simp_all [signValue]

private theorem flag_product (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) (g : Data f) :
    (if F.circuit.eval (encode f g) none then
      ∏ j, if F.circuit.eval (encode f g) (some j) then (labelWeights R j).elim X C else 1 else 0) =
    (pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 : MvPolynomial _ R) *
      sideMonomial R g.1 (binaryBridge addr (g.2.1,maskIndex _ (g.2.2.1 (Fin.last d)))) := by
  let s := stageFlags f g.1 g.2.1 g.2.2.1 g.2.2.2
  have hlegal : legal f (encode f g) := (legal_iff f _).mpr ⟨g,rfl⟩
  have ha : F.circuit.eval (encode f g) none = true ↔ ∀ i, s i false ≠ s i true := by
    rw [F.accepted, and_iff_right hlegal]
    simp only [s, stageFrame_encode]
  by_cases hs : ∀ i, s i false ≠ s i true
  · rw [ite_eq_left (ha.mpr hs), Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp only [labelWeights, Sum.elim_inl, Sum.elim_inr, F.flag, F.negative, decide_eq_true_eq,
      Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte, map_neg, map_one, Fintype.prod_sum_type,
      sideMonomial]
    rw [mul_comm]
    congr 1
    rw [pathSign, Int.cast_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (if s i true then -1 else 1) = (signValue (s i) : MvPolynomial _ R)
    rw [signProduct s (hs i)]
    split_ifs <;> norm_num
  · rw [ite_eq_right (ha.not.mpr hs)]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    have hzero : signValue (s i) = 0 := by simp [signValue, not_not.mp hi]
    have hz : pathSign f g.1 g.2.1 g.2.2.1 g.2.2.2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [hz]

/-- The weighted Boolean-sum compiled by the signed-CNF machine is the
actual formal polynomial of the side array. -/
theorem fullFrame_polynomial (R : Type*) [CommRing R] {f : Checkers w left b}
    {addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m}
    (F : CompleteFrame f addr) :
    (∑ r : Raw f → Bool, if F.circuit.eval r none then
      ∏ j, if F.circuit.eval r (some j) then (labelWeights R j).elim X C else 1 else 0) =
      sidePolynomial (binarySideTensor R w addr left b) := by
  classical
  rw [polynomial_signed_paths R f addr,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (encode f))),
    Finset.sum_image (encode_injective f).injOn]
  · simp only [flag_product, Data, Fintype.sum_prod_type]
  · intro r _ hr
    have miss : r ∉ Set.range (encode f) := by simpa [Set.mem_range] using hr
    exact ite_eq_right (fun h => miss ((legal_iff f r).1 ((F.accepted r).1 h).1))

/-- Each sufficiently long `Pstar n` has a genuine variable/scalar projection
onto the complete side polynomial, over every coefficient ring. -/
theorem projection_at_length (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (F : CompleteFrame f addr) (B n : ℕ) (hr : Fintype.card (Raw f) ≤ B)
    (ht : Fintype.card (Labels d p m) ≤ B) (hF : F.circuit.size ≤ B)
    (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) ((Fin d ⊕ Fin p) × Fin (2^m)),
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        sidePolynomial (binarySideTensor R w addr left b) := by
  obtain ⟨φ,h⟩ := frame_projection_at_length F.circuit none some (labelWeights R) B n hr ht hF hn
  have allInputs : @Finset.univ (Raw f → Bool) (@Pi.instFintype _ _ (fun a b => Classical.propDecidable (a=b))
      (inferInstance : Fintype (Raw f)) (fun _ => Bool.fintype)) = (Finset.univ : Finset (Raw f → Bool)) := by
    ext a
    simp
  rw [allInputs] at h
  exact ⟨φ,h.trans (fullFrame_polynomial R F)⟩

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistogramNetwork
section
/-! # Two Batcher sorts and a shared segmented scan for weighted bucket queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An input row has an address, a query tag, and one weight word. -/
abbrev Raw (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ (Unit ⊕ Fin w))

/-- Expanded physical bit record, including the hardwired original ordinal. -/
abbrev Expanded (b k w : ℕ) := Pins b (((w+b)+1)+k)

variable {b k w : ℕ}

/-- Numerical value at the address pins of the raw input. -/
def keyValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inl j)

/-- Query bit distinguishes zero-weight requests from source rows. -/
def isQuery (x : Raw b k w → Bool) (i : Fin (2^b)) : Bool := x (i,.inr (.inl ()))

/-- Numerical payload of a source or query row. -/
def weightValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inr (.inr j))

/-- The fully expanded word for a physical row. -/
noncomputable def rawWord (x : Raw b k w → Bool) (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Bool :=
  record (fun j => x (i,.inl j)) (isQuery x i) ((numberWords b).symm i)
    (fun j => x (i,.inr (.inr j)))

noncomputable def prepare (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Expr (Raw b k w) :=
  record (fun j => .input (i,.inl j)) (.input (i,.inr (.inl ()))) (fun j => .const ((numberWords b).symm i j))
    (fun j => .input (i,.inr (.inr j)))

/-- Address sort input, with a hardwired ordinal accompanying each row. -/
noncomputable def expanded (b k w : ℕ) : Frame (Raw b k w) (Expanded b k w) :=
  (Frame.initial id).step fun ij => prepare ij.1 ij.2

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

/-- Totalized physical row address for the scan. All accessed rows are in range. -/
def lane (b i : ℕ) : Fin (2^b) := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem lane_val (i : Fin (2^b)) : lane b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Address pins fed into the segmented scan after sorting. -/
def addressWires (b k w : ℕ) (i : ℕ) (j : Fin k) : Expanded b k w := (lane b i, addressPin b w j)

/-- Weight pins fed into the segmented scan after sorting. -/
def weightWires (b k w : ℕ) (i : ℕ) (j : Fin w) : Expanded b k w := (lane b i, weightPin k b j)

/-- One shared scan on all sorted weights. -/
noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.scan (addressWires b k w) (weightWires b k w) (2^b)

/-- Combine ordinal and computed total by rewiring alone. -/
noncomputable def returnBlock (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (totals b k w).withInput.select fun ij =>
    prepend (fun j => Sum.inl (ij.1, ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- The inputs for the second sort are the ordinals of the first sort and the computed totals. -/
noncomputable def returnRows (b k w : ℕ) : Frame (Raw b k w) (Pins b (w+b)) :=
  (returnBlock b k w).subst (phases b le_rfl (expanded b k w))

/-- The output row at the original physical ordinal holds its total at the first sort. -/
noncomputable def frame (b k w : ℕ) : Frame (Raw b k w) (Pins b w) :=
  (phases b le_rfl (returnRows b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0316
section


-- SOURCE OAI.Computability.BorderVNP.ParseBatchQueries
section
/-! # Lemma 2.3 of the border-circuit paper -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- Lemma 2.3. One shared degree-three bit network over the integer parameter
polynomial ring computes a batch of coefficient queries. Its only weighted
sites are the fixed `WeightSites`, one per grammar parameter and count bit.
The bound counts vertices, edges, and even the external ports. -/
theorem batched_queries {m g s r : ℕ} (d : Fin m) (h : Fin g) (hm : m = d.val+1)
    (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r) :
    ∃ trees : Frame (BatchPins m g m r d) Unit,
      (∀ x : Fin r → Fin m → Bool, let L := queryLayout d trees
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i)) ∧
      (let L := queryLayout d trees
       Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
         180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ∧
      (∀ v : (queryLayout d trees).Site,
        (Finset.univ.filter (fun e : (queryLayout d trees).Endpoint =>
          (queryLayout d trees).incident e = v)).card ≤ 3) := by
  have hb := histogramBudget_of_replication d hg hr
  have hpos : 0 < r := (Nat.pow_pos (by omega : 0 < m+s+2)).trans_le hr
  obtain ⟨trees, ht, he⟩ := exists_acceptFrame d h hm hpos hb.fieldRange
  refine ⟨trees, queryLayout_value d h trees he, queryLayout_volume d trees hb hpos ht, ?_⟩
  exact BooleanLayout.degree_bound (verifier d trees) (weightedPin (d := d))

/-- In the universal table for size `s`, the tensor entry at a bit address is
precisely the coefficient of the monomial selecting one variable from each pair. -/
theorem universal_table_query (k s : ℕ) (x : Fin (k+1) → Bool) :
    ParseTable.table (Fin (k+1) × Bool) k s
      ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩ =
        labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) x := rfl

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchUniversal
section
/-!
# The canonical simultaneous batch realization of the universal coefficient map

Here the gate-slot count, root slot, positive degree, paired coefficient address
and scalar parameters are those of Lemma 2.2. The unique unary sites and their
bits are the concrete sites and edges in `BooleanLayout.weightSite` and
`BooleanLayout.weightEdge`. All other physical tables have only zero-one entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseBatchTrees ParseBatch
open scoped Classical

/-- Full degree-`m` paired-monomial coefficient address in the ambient space. -/
noncomputable def pairedAddress {m : ℕ} (x : Fin m → Bool) : DegreeMonomial (Fin m × Bool) m :=
  ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩

/-- Lemma 2.3 for the actual universal map of Lemma 2.2. One network serves
every external batch of addresses. Even a complete truth-table row, including
its incident bits, has a logarithmic-size identifier. -/
theorem universal_query_network (k s r : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    let m := k+1
    let g := Fintype.card (Fin m × Bool) + s + 1
    let d := Fin.last k
    ∃ trees : VPVNP.VerifierNetwork.Frame (BatchPins m g m r d) Unit,
      let L := queryLayout d trees
      (∀ x : Fin r → Fin m → Bool,
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) =
        ∏ i, ParseTable.table (Fin m × Bool) k s (pairedAddress (x i))) ∧
      L.network.Trivalent ∧
      L.network.bitVolume ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  dsimp only
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ 2*(k+1)+s+1 := by simp [Nat.mul_comm]
  obtain ⟨trees, hv, hvol, hdeg⟩ := batched_queries (m := k+1) (s := s)
    (g := Fintype.card (Fin (k+1) × Bool) + s + 1) (Fin.last k) 0 rfl hg hr
  refine ⟨trees, ?_, BooleanLayout.trivalent (verifier (Fin.last k) trees) weightedPin, ?_, ?_⟩
  · intro x
    refine (hv x).trans ?_
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro i _
    exact (universal_table_query k s (x i)).symm
  · exact hvol
  · apply entry_encoding (queryLayout (Fin.last k) trees) (k+1) r
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol))
    intro v
    convert hdeg v using 2
    ext e
    simp

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridBatch
section
/-! # Placement of the polynomial query batch on the public congruence-cover grid

The ports are numbered in query-major order. The public cell list, neighbor cables,
widths, and port attachments depend on the integers in the batch and the host, while
the realized coefficient-query computation is retained in the private cell tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The same fine tensor in the ambient dimension of the host. Physical cell
coordinates are supplied by the routing construction. -/
abbrev inDimension (D' : ℕ) : Network D' P bits where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := N.attach
  position _ := 0
  in_ball _ := by simp

end Crossing.Network

namespace Packing.DeckGrid

open BorderVNP.Cover BorderVNP.ParseBatch BorderVNP.ParseBatchVerifier
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork MvPolynomial
open scoped Classical

/-- The degree-three network budget from Lemma 2.3. -/
def batchVolume (m r : ℕ) := 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3

private theorem filterCardEq {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (eq : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp (@Finset.univ α f)).card = (@Finset.filter α q dq (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [eq]

/-- Actual public layout for the polynomial batch on the product of congruence covers.
The `r*m` leaf ordinals are consecutive within each query. -/
noncomputable def batchGrid {D : ℕ} (q depth m r : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Crossing.Network D (Fin r × Fin m) (fun _ => 1) :=
  GridPlacement.publicGrid position (step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (batchVolume m r) (q*(1+3*depth^3))

/-- The public grid of Proposition 7.2 computes the actual product of coefficient
queries of Lemma 2.3 over the integer parameter polynomial ring. All public wires use
the uniform width, including channels that carry no private bits. -/
theorem batch_tables {D m g s r : ℕ} (q depth : ℕ) (d : Fin m) (state : Fin g)
    (hm : m = d.val+1) (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    ∃ table : (batchGrid q depth m r order position).Tables
      (MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) m) ℤ),
      ∀ x : Fin r → Fin m → Bool, (batchGrid q depth m r order position).value table
        (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d state (x i) := by
  obtain ⟨trees,ht,hv,hd⟩ := batched_queries d state hm hg hr
  let L := queryLayout d trees
  let N := L.network.inDimension D
  have size : Fintype.card N.Site ≤ batchVolume m r :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hv)
  obtain ⟨t,hh⟩ := GridPlacement.public_tables position (step q (depth+2)) finProdFinEquiv
    order N L.distinct_input_leaves (inverse_letter q (depth+2)) size (fun _ => le_rfl)
    (fun v => by
      apply le_trans _ (hd v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filterCardEq _ _ _ _ fun _ => Iff.rfl) (filterCardEq _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filterCardEq _ _ _ _ fun _ => Iff.rfl))))
    (short_words q depth) (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
  exact ⟨t,fun x => (hh (fun ij _ => x ij.1 ij.2)).trans (ht x)⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchInitialTags
section
/-! # Initial power and Boolean events on the physical batched query network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.VerifierNetwork MvPolynomial ParseBatch ParseBatchTrees
open Diagonal.CellEntries
open scoped Classical

variable {m g n r : ℕ} {Gadget E : Type*} [CommRing E]
variable (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)

abbrev Param (m g n : ℕ) := GrammarLabel (Fin m × Bool) (Fin g) n

/-- The checker sees a single power event at each designated unary vertex, and
a Boolean check at every other vertex. The site and the supplying wire are
the actual incidences of the shared Boolean verifier network. -/
noncomputable def initialLeaf : (queryLayout d trees).network.Tables (Leaf (Param m g n) Gadget) :=
  fun v a x => if hw : ∃ j : WeightSites m g r d,
        BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    have atSite : (queryLayout d trees).network.dst edge = v :=
      (BooleanLayout.weightEdge_dst ..).trans hw.choose_spec
    .power j.1 j.2.val (a ⟨edge, Or.inr atSite⟩ 0)
  else
    .check (decide ((queryLayout d trees).tables
      (BooleanLayout.factor (verifier d trees) unaryWeight) v a x = 1))

/-- At a weight site, the supplied bit selects its parameter and its exponent.
There is no scalar-gadget event in this original, uncompressed batch. -/
theorem initialLeaf_at_weight (j : WeightSites m g r d) (a x) :
    initialLeaf (Gadget := Gadget) d trees
      (BooleanLayout.weightSite (verifier d trees) weightedPin j) a x =
    .power j.1 j.2.val (a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0) := by
  have hw : ∃ t : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin t =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have hj : hw.choose = j := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective hw.choose_spec
  simp only [initialLeaf, dite_eq_left hw, hj]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (BooleanLayout.weightEdge (verifier d trees) weightedPin) hj)

/-- The initial table of multiplicative counter entries. -/
noncomputable def initialTags : (queryLayout d trees).network.Tables (Diagonal.CellEntries.Entry (Param m g n) Gadget) :=
  fun v a x => (initialLeaf d trees v a x).entry

/-- Each tagged local entry interprets as the corresponding integral polynomial
table entry, specialized to any coefficient ring. This also holds at failed checks. -/
theorem interpret_initialTags (val : Gadget → E) (v : (queryLayout d trees).Site) (a x) :
    interpret val (initialTags d trees v a x) =
      map (Int.castRingHom E) ((queryLayout d trees).tables
        (BooleanLayout.factor (verifier d trees) unaryWeight) v a x) := by
  by_cases hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · obtain ⟨j,rfl⟩ := hw
    rw [initialTags, initialLeaf_at_weight, Leaf.entry, interpret_unary, BooleanLayout.weight_table]
    cases a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 <;> simp [unaryWeight]
  · have hbool := BooleanLayout.other_tables_zero_one (verifier d trees) weightedPin
      unaryWeight v (fun j he => hw ⟨j,he.symm⟩) a x
    rcases hbool with h | h <;> simp [initialTags, initialLeaf, hw, h, Leaf.entry]

/-- Interpretation commutes with the whole physical contraction. Every passing
internal assignment contributes its original integral monomial after scalar extension. -/
theorem initialTags_contraction (val : Gadget → E) (x : Fin r → Fin m → Bool) :
    (queryLayout d trees).network.value (fun v a p => interpret val (initialTags d trees v a p))
      (fun ij _ => x ij.1 ij.2) =
    map (Int.castRingHom E) ((queryLayout d trees).network.value
      ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2)) := by
  simp_rw [interpret_initialTags]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBatchStretchScale
section
/-!
# Instantiating the parse network at the stretch scales of Section 9

The replication exponent of the verified compiler is 24. Its cubic logarithm
costs at most a factor `n^Δ` when the batch exponent is chosen below `Δ/3`.
The estimates use the integer floors in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ParseBooleanGrid
section
/-! # Conditioned public placement of a physical weighted Boolean verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical

private theorem filters_equal {α : Type*} (f g : Fintype α) {p q : α → Prop}
    (i : DecidablePred p) (j : DecidablePred q) (he : ∀ a, p a ↔ q a) :
    (@Finset.filter α p i (@Finset.univ α f)).card = (@Finset.filter α q j (@Finset.univ α g)).card := by
  congr 1
  ext a
  simp [he]

/-- Place the *already rewired* verifier, routing its private edges inside
the grid and keeping exactly its public leaf numbering at the boundary. -/
theorem tagged_verifier_bundle {D n s b : ℕ} {X W Param Gadget G J : Type}
    [Fintype X] [Fintype W] [Fintype Param] [Group G] [Fintype G] [Fintype J]
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)
    (volume h copies : ℕ) (size : (BooleanLayout.layout c weighted).network.bitVolume ≤ volume)
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
    (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (short : ∀ u : G, ∃ w : List J, w.length ≤ h ∧ (w.map step).prod = u)
    (input : X ≃ Fin n) (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots) :
    let M := (publicGridSlots position step input order (fun _ => 1) slots fit volume h).repeatGrid copies
    ∃ (Hidden : Type) (_ : Fintype Hidden) (term : Hidden → M.Tables (Entry Param Gadget)),
      (∀ z, Nonempty (PowerWords (Fin copies × Unit) Param Gadget b M (term z))) ∧
      ∀ (E : Type*) [CommRing E] (values : Gadget → E) (x : Fin copies → X → Bool),
        (∑ z, M.value (fun v a y => interpret values (term z v a y)) (fun p _ => x p.1 p.2)) =
        ∏ i, MvPolynomial.map (Int.castRingHom E) ((BooleanLayout.layout c weighted).network.value
          ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c BooleanLayout.powerWeight)) (fun p _ => x i p)) := by
  let L := BooleanLayout.layout c weighted
  let N := L.network.inDimension D
  let tags : N.Tables (Entry Param Gadget) := BooleanLayout.powerTags c weighted
  let sites : PowerSites Unit Param Gadget b N tags :=
    ⟨(BooleanLayout.powerSites c weighted).site, (BooleanLayout.powerSites c weighted).named,
      (BooleanLayout.powerSites c weighted).other⟩
  have size' : Fintype.card N.Site ≤ volume :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans size)
  obtain ⟨route⟩ := routed_public_slots step input order N L.distinct_input_leaves slots fit invStep size'
    (fun v => by
      apply le_trans _ (BooleanLayout.degree_bound c weighted v)
      have hu := L.internal_degree v
      exact le_trans (le_of_eq (congrArg₂ (· + ·)
        (filters_equal _ _ _ _ fun _ => Iff.rfl) (filters_equal _ _ _ _ fun _ => Iff.rfl)))
        (hu.trans (le_of_eq (filters_equal _ _ _ _ fun _ => Iff.rfl)))) short
  dsimp only
  rw [← grid_eq_public_slots position step input order N L.distinct_input_leaves slots fit]
  obtain ⟨H,inst,term,words,eqv⟩ :=
    exists_privateBundle_terms position route (fun _ => le_rfl) sites copies
  refine ⟨H,inst,term,words,?_⟩
  intro E _ values x
  refine (eqv E values (fun p _ => x p.1 p.2)).trans ?_
  exact Finset.prod_congr rfl fun i _ => BooleanLayout.powerTags_value c weighted values (x i)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridInitialFactors
section
/-! # Boolean and unary rows of the initial polynomial batch

Only the designated unary vertices compare a selected wire to an externally reported
use. At all other sites the one-copy truth table is the actual Boolean constraint of
the query verifier. The factor's response is checked against the manuscript's tagged
leaf at that same site and assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

/-- Acceptance of an initial factor on named lanes and reported unary bits. -/
def Rule.passes {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits} {v : N.Site} :
    Rule N v → (CellBox.Lane N v → Bool) → (Port → Bool) → Bool
  | .truth f, read, _ => f read
  | .unary l port, read, use => read l == use port

/-- The private box checker evaluates the rule on exactly the lane and report addresses
appearing in its public repeat record. -/
theorem accepts_passes {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) {m n : ℕ} (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (v : {v : N.Site // cell v = c}) (bank : ℕ → Bool) (off copy : ℕ) (r : Rule N v.val) :
    accepts N cell c edgeID portID v bank off copy r =
      r.passes (fun l => bank (off+(lane N cell c edgeID portID v l).val))
        (fun p => bank (p.atBit copy 0)) := by cases r <;> rfl

/-- The signed coefficient calculation will tally true reports by their parameter and
power-bit index. Initial Boolean leaves are evaluated directly. -/
def leafPass {A : Type*} (report : A → ℕ → Port) (use : Port → Bool) : Leaf A Empty → Bool
  | .check ok => ok
  | .power p i yes => yes == use (report p i)
  | .scalar g => g.elim

open VPVNP VPVNP.VerifierNetwork ParseBatch ParseBatchTrees ParseBatchVerifier
variable {m g n r : ℕ} (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)
variable (report : GrammarLabel (Fin m × Bool) (Fin g) n → ℕ → Port)

/-- The sparse descriptor for an actual original batch site. Both the unary location
and its selected input lane use the verifier network's specified embeddings. -/
noncomputable def queryRule (v : (queryLayout d trees).Site) : Rule (queryLayout d trees).network v :=
  if hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    let hd := (BooleanLayout.weightEdge_dst (verifier d trees) weightedPin j).trans hw.choose_spec
    .unary (.inl ⟨⟨edge, Or.inr hd⟩,0⟩) (report j.1 j.2.val)
  else
    .truth (fun read => (CellBox.localRow (queryLayout d trees).network
      (initialLeaf (Gadget := Empty) d trees) v read).accepted)

/-- The actual private factor succeeds exactly on passing Boolean rows and correctly
reported selected unary uses, at their original parameter and count-bit indices. -/
theorem queryRule_passes (v : (queryLayout d trees).Site)
    (read : CellBox.Lane (queryLayout d trees).network v → Bool) (use : Port → Bool) :
    (queryRule d trees report v).passes read use =
      leafPass report use (CellBox.localRow (queryLayout d trees).network
        (initialLeaf (Gadget := Empty) d trees) v read) := by
  by_cases h : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · simp only [queryRule,h,dite_true,Rule.passes,CellBox.localRow,initialLeaf,leafPass]
  · simp only [queryRule,h,dite_false,Rule.passes,CellBox.localRow,initialLeaf,leafPass,Leaf.accepted]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRoutedFactors
section
/-! # Reading the original private rows after equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an original site, find the incident endpoint hop of each original lane. A
loop reads its source hop, as in the physical subdivision table. -/
noncomputable def endpointLane (v : N.Site) :
    CellBox.Lane N v → CellBox.Lane (N.subdivide routes) (.inl v)
  | .inl ⟨e,k⟩ =>
    if h : N.src e.val = v then .inl ⟨⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩,k⟩
    else .inl ⟨⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩,k⟩
  | .inr ⟨p,k⟩ => .inr ⟨⟨p.val, congrArg Sum.inl p.property⟩,k⟩

/-- The unchanged original descriptor follows its endpoint hops. At an inserted site
a truth table compares the two adjacent hop words bit for bit. -/
noncomputable def routedRule (original : ∀ v, Rule N v) :
    ∀ v, Rule (N.subdivide routes) v
  | .inl v =>
    match original v with
    | .truth f => .truth (fun b => f (b ∘ endpointLane N routes v))
    | .unary l report => .unary (endpointLane N routes v l) report
  | .inr j => .truth (fun b => decide (∀ k : Fin (N.width j.1),
      b (.inl ⟨⟨⟨j.1,j.2.castSucc⟩,Or.inr (by simp [Network.subdivide])⟩,k⟩) =
        b (.inl ⟨⟨⟨j.1,j.2.succ⟩,Or.inl (by simp [Network.subdivide])⟩,k⟩)))

variable {R : Type*} [Zero R] [One R]

/-- Turn the private rule's physical Boolean response into a guard over any zero-one
coefficient type. Reports are supplied once from the exterior use-bit directory. -/
noncomputable def guardedTable (original : ∀ v, Rule N v) (use : Port → Bool) : N.Tables R :=
  fun v a x => if (original v).passes (fun
    | .inl ⟨e,i⟩ => a e i
    | .inr ⟨p,i⟩ => x p i) use then 1 else 0

/-- The actual table computed by the routed one-copy descriptors agrees at every
local entry with the paper's equality subdivision of the original guarded rows. -/
theorem guarded_routed (original : ∀ v, Rule N v) (use : Port → Bool) :
    guardedTable (R := R) (N.subdivide routes) (routedRule N routes original) use =
      N.subdivideTables routes (guardedTable N original use) := by
  funext v a x
  cases v with
  | inl v =>
    cases hr : original v with
    | truth f =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables,Function.comp_def]
      apply congrArg (fun b => if f b then (1:R) else 0)
      funext l
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
    | unary l report =>
      simp only [guardedTable,routedRule,hr,Rule.passes,Network.subdivideTables]
      apply congrArg (fun b => if b == use report then (1:R) else 0)
      rcases l with ⟨e,i⟩ | ⟨p,i⟩
      · by_cases h : N.src e.val = v <;> simp [endpointLane,h]
      · rfl
  | inr j =>
    simp only [guardedTable,routedRule,Rule.passes,Network.subdivideTables,decide_eq_true_eq]
    split <;> rename_i he
    · exact (ite_eq_left (funext he)).symm
    · exact (ite_eq_right (fun h => he (congrFun h))).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridVerifierFactors
section
/-! # Initial sparse factors for prewired Boolean verifiers

The verifier already has its interior variables on the hidden side of its input type.
The private descriptor treats its ordinary sites as Boolean tables and checks the use
reported at each designated power site against the bit on its physical incidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse BorderVNP.ParseBatch VPVNP.BooleanTranscript
open scoped Classical

variable {X W J R : Type} [Fintype X] [Fintype W] [Fintype J] [CommSemiring R]
variable {s : ℕ} (c : Circuit (X ⊕ W) s) (weighted : J → W)
variable (weight : J → Bool → R) (report : J → Port)

/-- The descriptor classifies a site of any prewired weighted Boolean verifier. -/
noncomputable def verifierRule (v : (BooleanLayout.layout c weighted).Site) :
    Rule (BooleanLayout.layout c weighted).network v :=
  if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge c weighted j
    .unary (.inl ⟨⟨edge,Or.inr ((BooleanLayout.weightEdge_dst c weighted j).trans hw.choose_spec)⟩,0⟩)
      (report j)
  else
    .truth (fun read => decide (CellBox.localRow (BooleanLayout.layout c weighted).network
      ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read = 1))

/-- On a true power site the descriptor compares the submitted use for that very index
with the distinguished physical wire. Every declared power source has its own site. -/
theorem verifierRule_at_weight (j : J) (read) (use : Port → Bool) :
    (verifierRule c weighted weight report (BooleanLayout.weightSite c weighted j)).passes read use =
      (read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr (BooleanLayout.weightEdge_dst ..)⟩,0⟩) ==
        use (report j)) := by
  have hw : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
  have he : hw.choose = j := (BooleanLayout.weightSite c weighted).injective hw.choose_spec
  simp only [verifierRule,hw,dite_true,Rule.passes,he]

/-- With correctly supplied uses, successful ordinary factors contribute one, and
the recorded bit of a weight site contributes exactly its specified field or polynomial
entry. Rejected ordinary rows have value zero. -/
theorem verifierRule_value (v : (BooleanLayout.layout c weighted).Site)
    (read : CellBox.Lane (BooleanLayout.layout c weighted).network v → Bool) (use : Port → Bool)
    (correct : ∀ (j : J) (hv : BooleanLayout.weightSite c weighted j = v),
      read (.inl ⟨⟨BooleanLayout.weightEdge c weighted j,Or.inr ((BooleanLayout.weightEdge_dst ..).trans hv)⟩,0⟩) =
        use (report j)) :
    (if (verifierRule c weighted weight report v).passes read use then
      if hw : ∃ j, BooleanLayout.weightSite c weighted j = v then weight hw.choose (use (report hw.choose))
      else 1 else 0) = CellBox.localRow (BooleanLayout.layout c weighted).network
        ((BooleanLayout.layout c weighted).tables (BooleanLayout.factor c weight)) v read := by
  by_cases hw : ∃ j, BooleanLayout.weightSite c weighted j = v
  · obtain ⟨j,rfl⟩ := hw
    let h : ∃ i, BooleanLayout.weightSite c weighted i = BooleanLayout.weightSite c weighted j := ⟨j,rfl⟩
    have he : h.choose = j := (BooleanLayout.weightSite c weighted).injective h.choose_spec
    rw [verifierRule_at_weight,dite_eq_left h,he]
    simp [CellBox.localRow,BooleanLayout.weight_table,correct j rfl]
  · have h := BooleanLayout.other_tables_zero_one c weighted weight v
      (fun j h => hw ⟨j,h.symm⟩) (fun e i => read (.inl ⟨e,i⟩)) (fun p i => read (.inr ⟨p,i⟩))
    rcases h with h | h <;> simp [verifierRule,hw,Rule.passes,CellBox.localRow,h]
    exact Eq.symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridLanes
section
/-! # Trivalence and the size of the physical fine tables after routing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] (N : Network D P (fun _ => 1))

theorem degree_eq (v : N.Site) : N.bitDegree v =
    (univ.filter fun e => N.src e = v).card + (univ.filter fun e => N.dst e = v).card +
      (univ.filter fun p => N.attach p = v).card := by
  unfold bitDegree
  simp only [card_eq_sum_ones,sum_filter]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type_right,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [Nat.add_comm (∑ a : P, _) _, Nat.add_comm (∑ e : N.Edge, _) (∑ e : N.Edge, _)]
  congr 1

private theorem local_records_one (v : N.Site) :
    localRecords N false (fun _ => 0) (fun _ => 0) (· = v) = 1+N.bitDegree v := by
  rw [degree_eq]
  simp only [localRecords,testedWidth,boxCost,recordCost, Bool.false_eq_true, ite_false,
    Nat.add_zero,Nat.zero_add,card_eq_sum_ones,sum_filter]
  simp only [sum_ite_eq',mem_univ,ite_true]
  omega

/-- A loop has two port incidences and only one shared tensor argument. Thus the number
of one-bit input lanes of a table is at most the incidence degree used by Lemma 2.3. -/
theorem lane_count_le (unit : ∀ e, N.width e = 1) (v : N.Site) :
    Fintype.card (CellBox.Lane N v) ≤ N.bitDegree v := by
  rw [degree_eq]
  simp only [CellBox.Lane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,unit,
    sum_const,card_univ,nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
  apply Nat.add_le_add_right
  simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hs : N.src e = v <;> by_cases hd : N.dst e = v <;> simp [hs,hd]

/-- Every physical cable of a routed trivalent batch is still a bit cable, and every
equality box has two port incidences. The incidence count of an old site is preserved. -/
theorem trivalent_subdivide (tri : N.Trivalent) (routes : N.WireRoutes) :
    (N.subdivide routes).Trivalent := by
  refine ⟨fun e => tri.1 e.1, fun v => ?_⟩
  have hr := BorderVNP.Cover.subdivision_records_eq N routes false (fun _ => 0)
    (fun _ => 0) (· = v)
  have hs := (N.subdivide routes).local_records_one v
  have hz : (Sum.elim (fun _ : N.Site => 0) (fun _ : (e : N.Edge) × Fin (routes.interior e) => 0)) =
      (fun _ => (0:ℕ)) := by funext i; cases i <;> rfl
  rw [hz] at hr
  replace hr := hs.symm.trans hr
  cases v with
  | inl a =>
    have he : (fun i : N.Site => (Sum.inl i : (N.subdivide routes).Site) = .inl a) = (· = a) := by
      funext i; simp
    erw [he,local_records_one] at hr
    simp only [reduceCtorEq,ite_false,sum_const_zero,Nat.add_zero] at hr
    have hd := tri.2 a
    omega
  | inr p =>
    have hs : localRecords N false (fun _ => 0) (fun _ => 0)
        (fun i => (Sum.inl i : (N.subdivide routes).Site) = .inr p) = 0 := by
      simp [localRecords,testedWidth]
    erw [hs,Nat.zero_add] at hr
    have hh : (∑ q : (e : N.Edge) × Fin (routes.interior e), if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0) = 3 := by
      simp [recordCost]
    let cost (q : (e : N.Edge) × Fin (routes.interior e)) := if
        (Sum.inr q : (N.subdivide routes).Site) = .inr p then 1+2*recordCost false (N.width q.1) else 0
    have htot := (Fintype.sum_sigma cost).symm.trans hh
    have h3 : 1 + (N.subdivide routes).bitDegree (.inr p) = 3 := by
      apply hr.trans
      apply Eq.trans _ htot
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro j _
      dsimp only [cost]
      split <;> split <;> simp_all [recordCost]
      exact ‹¬_› rfl
    omega

end Crossing.Network

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridReportedUse
section
/-! # Matching the reported use bit to the verifier's actual power word

At its original site, the selected use is read from the designated physical edge.
The equation holds for an unused exponent position as well as a selected one.
This is the value compared by the one-copy sparse unary descriptor, independently
of the number of other powers later hosted in the same public cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse ParseBatch Diagonal.CellEntries VPVNP.BooleanTranscript
open scoped Classical
variable {X W Param Gadget : Type} [Fintype X] [Fintype W] [Fintype Param]
    {s b : ℕ} (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W)

/-- The original PowerWords selected bit equals the weight site's actual incident bit
for either value, including zero. -/
theorem power_selected_eq (j : Param × Fin b) (a x) :
    ((BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j)) =
      a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 := by
  have owner : (BooleanLayout.powerSites (Gadget := Gadget) c weighted).site ((),j) =
      BooleanLayout.weightSite c weighted j := rfl
  simp only [PowerSites.toWords,owner,true_and,BooleanLayout.powerTags_at]
  cases hx : a ⟨BooleanLayout.weightEdge c weighted j, Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 with
  | false =>
    have hc : counters (1 : Entry Param Gadget) = (0,0) := rfl
    simp [unary,hc]
  | true =>
    have h : Finsupp.single j.1 (2^j.2.val : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr (Nat.two_pow_pos _).ne'
    simp [unary,h]

/-- A successful one-copy sparse unary guard identifies the reported physical bit with
the actual named use recovered from the tagged source network. -/
theorem reported_selected (report : Param × Fin b → Port) (j : Param × Fin b) (a x) (use : Port → Bool)
    (passing : (verifierRule c weighted BooleanLayout.powerWeight report
      (BooleanLayout.weightSite c weighted j)).passes
        (fun | .inl ⟨e,i⟩ => a e i | .inr ⟨p,i⟩ => x p i) use = true) :
    use (report j) = (BooleanLayout.powerSites (Gadget := Gadget) c weighted).toWords.selected
      (BooleanLayout.weightSite c weighted j) a x ((),j) := by
  rw [power_selected_eq]
  rw [verifierRule_at_weight] at passing
  exact (eq_of_beq passing).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridSelectedRead
section
/-! # Actual selected bits through conditioned initial grid boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped Classical
variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)
variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- At a surviving physical cell, each selected bit is read from the original fine
owner, on the unpacked public subwords and this exact hidden private assignment. -/
theorem grid_selected_eq (v : Cell) (a x) (slot : PowerSlot Team Param b)
    (hp : conditionedGridTags cell position packing tags hidden v a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected v a x slot =
      unpackFactor packing (words.hosted cell position hidden) v a x slot := by
  have ok : padOK packing v a x := by
    by_contra h
    exact hp (by simp [conditionedGridTags,paddedFactor,h])
  have alive : unpackFactor packing (conditionedCellTags cell position tags hidden) v a x ≠ 0 := by
    simpa only [conditionedGridTags,paddedFactor,ite_eq_left ok] using hp
  unfold gridWords paddedWords
  simp only [ite_eq_left ok]
  unfold unpackFactor at alive ⊢
  simp only [cellWords,ite_eq_left alive]

/-- At its actual fine owner, a surviving public cell reads the individual slot's
selected bit, with no summation over other unary occurrences in the cell. -/
theorem grid_owner_selected (slot : PowerSlot Team Param b)
    (a : {q : Q // src q = cell (words.site slot) ∨ dst q = cell (words.site slot)} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell (words.site slot)}, Fin (bits p.val) → Bool)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0) :
    (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot =
      fineFactor cell words.selected (cell (words.site slot)) (hidden _) ⟨words.site slot,rfl⟩
        (fun e i => a ⟨packing.channel e.val, e.property.imp
          ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x slot := by
  rw [grid_selected_eq words cell position hidden packing _ _ _ _ hp]
  simp only [unpackFactor,hosted,dite_true]

/-- The shared bottom bundle preserves the independently chosen physical word of
each copy, including false uses at a passing site. -/
theorem repeat_selected_eq {copies : ℕ} {tags' : Fin copies → N.Tables (Entry Param Gadget)}
    (parts : ∀ i, PowerWords Team Param Gadget b N (tags' i)) (v : N.Site) (a x)
    (slot : PowerSlot (Fin copies × Team) Param b) (hp : repeatedTags tags' v a x ≠ 0) :
    (repeated tags' parts).selected v a x slot =
      gridSlice slot.1.1 (parts slot.1.1).selected v a x (slot.1.2,slot.2) := by
  simp only [repeated,ite_eq_right hp]

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedGridRoutedUse
section
/-! # Following a successful original unary report through equality subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing Diagonal.CellEntries CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (routes : N.WireRoutes)

/-- At an old site the actual routed local tensor reads its original lanes at the
endpoint hops, including self-loops. -/
theorem routed_local_row {R : Type*} [Zero R] [One R] (t : N.Tables R) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) :
    CellBox.localRow (N.subdivide routes) (N.subdivideTables routes t) (.inl v) read =
      CellBox.localRow N t v (read ∘ endpointLane N routes v) := by
  dsimp only [CellBox.localRow,Network.subdivideTables,Function.comp_apply]
  congr 1
  funext e k
  by_cases h : N.src e.val = v <;> simp [endpointLane,h]

/-- An old rule's physical outcome uses precisely the old lane view of the supplied
new words. Only the selected bit is compared at an old unary source. -/
theorem routed_old_pass (r : ∀ v, Rule N v) (v : N.Site)
    (read : CellBox.Lane (N.subdivide routes) (.inl v) → Bool) (use : Port → Bool) :
    (routedRule N routes r (.inl v)).passes read use =
      (r v).passes (read ∘ endpointLane N routes v) use := by
  cases hr : r v <;> simp [routedRule,hr,Rule.passes,Function.comp_def]

variable {b : ℕ} {T Param Gadget : Type*} [Fintype T] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites T Param Gadget b N tags)

/-- Equality subdivision preserves the true or false unary bit at each named old
site, for all choices of the incident routed words. -/
theorem routed_old_selected (w : PowerSlot T Param b)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool) :
    CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
        (.inl (sites.site w)) read w =
      CellBox.localRow N sites.toWords.selected (sites.site w)
        (read ∘ endpointLane N routes (sites.site w)) w := by
  let v := sites.site w
  have own : (sites.subdivision routes).site w = .inl v := rfl
  have ht := routed_local_row N routes tags v read
  unfold CellBox.localRow at ht ⊢
  dsimp only [v] at own ht
  simp only [PowerSites.toWords, own, true_and]
  rw [ht]
  exact decide_eq_decide.mpr (and_iff_right rfl)

/-- An original unary report proven correct before routing is correct on the
actual local assignment of every surviving routed occurrence. -/
theorem report_at_routed_source (rules : ∀ v, Rule N v) (w : PowerSlot T Param b)
    (port : Port) (use : Port → Bool)
    (original : ∀ read, (rules (sites.site w)).passes read use = true →
      use port = CellBox.localRow N sites.toWords.selected (sites.site w) read w)
    (read : CellBox.Lane (N.subdivide routes) (.inl (sites.site w)) → Bool)
    (ok : (routedRule N routes rules (.inl (sites.site w))).passes read use = true) :
    use port = CellBox.localRow (N.subdivide routes) (sites.subdivision routes).toWords.selected
      (.inl (sites.site w)) read w :=
  (original _ ((routed_old_pass N routes rules _ read use).symm.trans ok)).trans
    (routed_old_selected N routes sites w read).symm

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReports
section
/-! # Staging the use reports of weighted unary sources

An original cell stores its factors once for a whole bottom bundle. Weighted
sources get consecutive private lanes at the end of each copy. A two-input
truth table compares each such lane to the selected wire. A compact list of
strided equalities connects precisely these lanes to the externally guessed
use bits in source-major, copy-minor order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Number of entries with a weighted unary source. -/
def count : List Factor → ℕ
  | [] => 0
  | .unary _ _ :: fs => count fs + 1
  | _ :: fs => count fs

/-- The private equality table checking a selected wire against its staged use. -/
def compareUse (wire staged : ℕ) : Factor := .truth [wire, staged] [true,false,false,true]

/-- The little-endian two-wire row passes exactly when the two bits agree. -/
theorem compareUse_observe (wire staged off copy : ℕ) (bank : ℕ → Bool) :
    (compareUse wire staged).observe bank off copy =
      if bank (off+wire) = bank (off+staged) then some (false,none) else none := by
  cases hw : bank (off+wire) <;> cases hs : bank (off+staged) <;>
    simp [compareUse,Factor.observe,word,hw,hs]

/-- Stored factors with all weighted checks made relative to the current box copy. -/
def stage : ℕ → List Factor → List Factor
  | _, [] => []
  | next, .unary wire _ :: fs => compareUse wire next :: stage (next+1) fs
  | next, f :: fs => f :: stage next fs

/-- The sparse sidecar records the source label and its relative staging address.
The label is the original unary tag and is never used as a bank address here. -/
def sidecar : ℕ → List Factor → List (Port × ℕ)
  | _, [] => []
  | next, .unary _ tag :: fs => (tag,next) :: sidecar (next+1) fs
  | next, _ :: fs => sidecar next fs

/-- The bottom metadata has the same number of factors after staging. -/
@[simp] theorem stage_length (next : ℕ) (fs : List Factor) :
    (stage next fs).length = fs.length := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage,ih]

/-- Only the designated weighted entries appear on the sidecar. -/
@[simp] theorem sidecar_length (next : ℕ) (fs : List Factor) :
    (sidecar next fs).length = count fs := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih]

/-- The staged relative lanes occupy exactly one consecutive prefix of the padding. -/
theorem sidecar_ranks (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.snd = List.range' next (count fs) := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih,List.range'_succ]

/-- The physical stride includes the reserved report region in every copy. -/
def bottomStride (originalStride publicCap : ℕ) := originalStride + publicCap

/-- Relative staged bit of the original box, translated to this cell's local bank. -/
def stagedPort (base stride rel : ℕ) : Port := ⟨base+rel,stride,1⟩

/-- Consecutive compact report bits for the copies of one listed original source. -/
def usePort (cursor : ℕ) : Port := ⟨cursor,1,1⟩

/-- Bind one actual sparse equality record per listed position; advance by copies. -/
def links (base stride copies : ℕ) : ℕ → List (Port × ℕ) → List Record
  | _, [] => []
  | cursor, (_,rel) :: ps =>
      .equal copies 1 (stagedPort base stride rel) (usePort cursor) ::
        links base stride copies (cursor+copies) ps

/-- Pin the entire unused suffix to zero, including in cells with no sources. -/
def padding (base originalStride publicCap copies used : ℕ) : Record :=
  .zero copies (publicCap-used)
    (stagedPort base (bottomStride originalStride publicCap) (originalStride+used))

/-- Binding and zero records for one bottom bundle. -/
def reportRows (base originalStride publicCap copies cursor : ℕ) (fs : List Factor) : List Record :=
  links base (bottomStride originalStride publicCap) copies cursor (sidecar originalStride fs) ++
    [padding base originalStride publicCap copies (count fs)]

/-- Reading a compact use port advances one bit per copy. -/
@[simp] theorem usePort_atBit (cursor copy : ℕ) : (usePort cursor).atBit copy 0 = cursor+copy := by
  simp [usePort,Port.atBit]

/-- The staged port reads the relative lane in the physical copy of its box. -/
@[simp] theorem stagedPort_atBit (base stride rel copy lane : ℕ) :
    (stagedPort base stride rel).atBit copy lane = base+copy*stride+rel+lane := by
  simp [stagedPort,Port.atBit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The original private factors with use guesses supplied in compact rank order. -/
def compactReads (bank : ℕ → Bool) (offset copy copies : ℕ) :
    ℕ → List Factor → List (Option (Bool × Option ℕ))
  | _, [] => []
  | cursor, .unary wire _ :: fs =>
      (if bank (offset+wire) = bank (cursor+copy) then some (false,none) else none) ::
        compactReads bank offset copy copies (cursor+copies) fs
  | cursor, f :: fs => f.observe bank offset copy :: compactReads bank offset copy copies cursor fs

/-- After the actual compact equality rows pass, every staged private read is the
original read with the guessed use bit of precisely that source and copy. -/
theorem stage_observe (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies copy : ℕ)
    (hi : copy < copies) (next cursor : ℕ) (fs : List Factor)
    (h : ∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) :
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      compactReads bank (base+copy*stride) copy copies cursor fs := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [stage,compactReads,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp] at h
      have hb := h.1 copy hi 0 (by decide)
      simp only [stagedPort_atBit,usePort_atBit,Nat.add_zero] at hb
      simp [stage,compactReads,compareUse_observe,hb,ih _ _ h.2]

/-- Zero padding and equality links force the assignment of every added bit. -/
def stageValue (use : ℕ → ℕ → Bool) (used copy rank : ℕ) : Bool :=
  if rank < used then use rank copy else false

private theorem links_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies : ℕ)
    (next cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) ↔
      ∀ t < count fs, ∀ i < copies, bank (base+i*stride+next+t) = bank (cursor+t*copies+i) := by
  induction fs generalizing next cursor with
  | nil => simp [sidecar,links,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simpa only [sidecar,count] using ih next cursor
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp,count]
      rw [ih]
      simp only [Record.Valid,equalValid]
      constructor
      · rintro ⟨hhead,htail⟩ t ht i hi
        cases t with
        | zero => simpa using hhead i hi 0 (by decide)
        | succ t =>
          have hh := htail t (by omega) i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
      · intro h
        constructor
        · intro i hi k hk
          have : k = 0 := by omega
          subst k
          simpa using h 0 (by omega) i hi
        · intro t ht i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
            using h (t+1) (by omega) i hi

/-- All the staged lanes of every copy have their unique required values exactly
when the emitted sparse records pass, for arbitrary surrounding bank data. -/
theorem reportRows_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base orig cap copies cursor : ℕ)
    (fs : List Factor) (hcap : count fs ≤ cap) :
    (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      ∀ i < copies, ∀ t < cap, bank (base+i*bottomStride orig cap+orig+t) =
        stageValue (fun u j => bank (cursor+u*copies+j)) (count fs) i t := by
  have splitRows : (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      (∀ r ∈ links base (bottomStride orig cap) copies cursor (sidecar orig fs), r.Valid boxes bank) ∧
      (padding base orig cap copies (count fs)).Valid boxes bank := by
    constructor
    · intro h
      exact ⟨fun r hr => h r (List.mem_append_left _ hr), h _ (List.mem_append_right _ (by simp))⟩
    · intro h r hr
      rcases List.mem_append.mp hr with hl | hr
      · exact h.1 r hl
      · simpa only [List.mem_singleton.mp hr] using h.2
  rw [splitRows,links_valid]
  simp only [padding,Record.Valid,zeroValid,stagedPort_atBit]
  constructor
  · rintro ⟨hused,hzero⟩ i hi t ht
    by_cases h : t < count fs
    · simpa [stageValue,h] using hused t h i hi
    · have hz := hzero i hi (t-count fs) (by omega)
      rw [stageValue,ite_eq_right h]
      convert hz using 2
      omega
  · intro h
    constructor
    · intro t ht i hi
      simpa [stageValue,ht] using h i hi t (lt_of_lt_of_le ht hcap)
    · intro i hi k hk
      have hn : ¬ count fs+k < count fs := by omega
      simpa [stageValue,hn,Nat.add_assoc] using h i hi (count fs+k) (by omega)

/-- Given the compact use bits, the private padding has exactly one possible
extension; false reports and all unused lanes are included in this statement. -/
theorem unique_staged (copies cap used : ℕ) (use : ℕ → ℕ → Bool) :
    ∃! b : Fin copies → Fin cap → Bool,
      (∀ i (t : Fin cap), t.val < used → b i t = use t.val i.val) ∧
      (∀ i (t : Fin cap), used ≤ t.val → b i t = false) := by
  refine ⟨fun i t => stageValue use used i t, ⟨?_,?_⟩,?_⟩
  · intro i t ht
    simp [stageValue,ht]
  · intro i t ht
    simp [stageValue,Nat.not_lt.mpr ht]
  · intro b h
    funext i t
    by_cases ht : t.val < used
    · simpa [stageValue,ht] using h.1 i t ht
    · simpa [stageValue,ht] using h.2 i t (Nat.le_of_not_lt ht)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomGridRepeat
section
/-! # Public strided incidence ties at an original bottom box

Each public cable or grouped external port contributes a single record. That
record routes every copy's complete subword into the copy's padded private box.
The work area can therefore use copy-major order while the public incident
words use cable-major order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse BottomReports
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

/-- The public bottom network with all internal and grouped external widths repeated. -/
abbrev wide (copies : ℕ) : Network D A (fun p => copies*width p) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := copies*N.width e
  attach := N.attach
  position := N.position
  in_ball := N.in_ball

/-- A public cable end or a grouped port attached to this site. -/
abbrev Row := Incident N v ⊕ Attached N v

/-- The one-copy width of the physical incidence word. -/
def rowWidth : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun a => width a.val)

/-- Base of the word in a one-copy canonical virtual site. -/
noncomputable def oneStart : Row N v → ℕ :=
  Sum.elim (wireStart N edges ports v) (portStart N edges ports v)

/-- Base in the repeated incidence area immediately following the private work slab. -/
noncomputable def wideStart (copies : ℕ) : Row N v → ℕ :=
  Sum.elim (wireStart (wide N copies) edges ports v) (portStart (wide N copies) edges ports v)

/-- The single public record for all copies and lanes of one physical word. -/
noncomputable def tie (copies capFine stride : ℕ) (r : Row N v) : Record :=
  .equal copies (rowWidth N v r)
    ⟨capFine+oneStart N edges ports v r,stride,1⟩
    ⟨copies*stride+wideStart N edges ports v copies r,rowWidth N v r,1⟩

/-- The public row directory contains exactly one record per physical incidence word. -/
noncomputable def ties (copies capFine stride : ℕ) : List Record :=
  Finset.univ.toList.map (tie N edges ports v copies capFine stride)

/-- The sparse public description is independent of the number of copies and widths. -/
@[simp] theorem ties_length (copies capFine stride : ℕ) :
    (ties N edges ports v copies capFine stride).length = Fintype.card (Row N v) := by
  simp [ties]

/-- The public equality reader fixes each staged word to its copy slice of the
current input, counting loop wires only once. -/
theorem ties_valid (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank) ↔
    ∀ r : Row N v, ∀ i : Fin copies, ∀ k : Fin (rowWidth N v r),
      bank (i.val*stride+capFine+oneStart N edges ports v r+k.val) =
        bank (copies*stride+wideStart N edges ports v copies r+i.val*rowWidth N v r+k.val) := by
  simp only [ties,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,forall_true_left,
    tie,Record.Valid,equalValid,Port.atBit,Nat.mul_one]
  constructor
  · intro h r i k
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r i.val i.isLt k.val k.isLt
  · intro h r i hi k hk
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h r ⟨i,hi⟩ ⟨k,hk⟩

/-- The exact repeated input lane from which the staged one-copy bit is read. -/
def repeatInput (copies : ℕ) (i : Fin copies) : InputLane N v → InputLane (wide N copies) v
  | .inl ⟨e,k⟩ => .inl ⟨e,finProdFinEquiv (i,k)⟩
  | .inr ⟨p,k⟩ => .inr ⟨p,finProdFinEquiv (i,k)⟩

/-- Every one-copy incidence lane, in the virtual-site ordering of the true
allocator, reads the slice for the same physical endpoint and copy. -/
theorem tie_reads (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ ties N edges ports v copies capFine stride, r.Valid boxes bank)
    (i : Fin copies) (k : InputLane N v) :
    bank (i.val*stride+capFine+(sourceOrder N edges ports v k).val) =
      bank (copies*stride+
        (sourceOrder (wide N copies) edges ports v (repeatInput N v copies i k)).val) := by
  have pair {a b : ℕ} (i : Fin a) (j : Fin b) : (finProdFinEquiv (i,j)).val = i.val*b+j.val := by
    change j.val+b*i.val = _
    ac_rfl
  have ht := (ties_valid N edges ports v copies capFine stride boxes bank).mp h
  rcases k with ⟨e,k⟩ | ⟨p,k⟩
  · simpa only [repeatInput,wireOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inl,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inl e) i k
  · simpa only [repeatInput,portOrdinal,oneStart,wideStart,rowWidth,Sum.elim_inr,
      pair,Nat.add_assoc,Nat.mul_comm] using ht (.inr p) i k

omit [Fintype A] in
/-- Specializing to the grouped physical deck gives exactly the bottom network's
actual copy layout. -/
theorem wide_grouped {P : Type} (G : Network D P (fun _ => 1))
    (owner : A → G.Site) (copies : ℕ) :
    wide (G.packExternal width owner) copies = G.groupedRepeat width owner copies := rfl

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomReportWindows
section
/-! # Relocating the two address windows of a supplemental report record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The source work and the use suffix can move by independent offsets. A
physical supplemental row still makes exactly the same comparison as the
birth site's private view, including each bit of the unused zero suffix. -/
theorem reportRows_rebase_iff (birth physical : ℕ → Bool) (boxes : List (List Factor))
    (base orig cap copies cursor realCursor : ℕ) (fs : List Factor) (fit : count fs ≤ cap)
    (workAt : ∀ (i : Fin copies) (k : Fin (bottomStride orig cap)),
      physical (base+i.val*bottomStride orig cap+k.val) = birth (i.val*bottomStride orig cap+k.val))
    (use : ∀ (i : Fin copies) (k : Fin (count fs)),
      birth (cursor+k.val*copies+i.val) = physical (realCursor+k.val*copies+i.val)) :
    (∀ r ∈ reportRows 0 orig cap copies cursor fs, r.Valid boxes birth) ↔
      ∀ r ∈ reportRows base orig cap copies realCursor fs, r.Valid boxes physical := by
  rw [reportRows_valid _ _ _ _ _ _ _ _ fit, reportRows_valid _ _ _ _ _ _ _ _ fit]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have src := workAt ⟨i,hi⟩ ⟨orig+k,Nat.add_lt_add_left hk orig⟩
  simp only [Nat.zero_add,Nat.add_assoc] at src ⊢
  rw [src]
  by_cases live : k < count fs
  · have read := use ⟨i,hi⟩ ⟨k,live⟩
    simpa only [stageValue,live,ite_true,Nat.add_assoc] using
      (Iff.of_eq (congrArg (birth (i*bottomStride orig cap+(orig+k)) = ·) read))
  · simp [stageValue,live]

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end
end
end

