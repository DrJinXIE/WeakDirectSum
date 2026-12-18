module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G009First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P039
section


-- ORIGINAL MODULE OAI.Fused.B0212
section


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalCommon
section
/-! # Removing zero padding from the original cell contraction

The sum with shared antipodal words is the same as the original fine
network's contraction. The correspondence uses the public bit-slot
injection and the private/public partition of the actual network edges.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 512
set_option maxRecDepth 3000

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Param Gadget E : Type*} [CommSemiring E]

private theorem split_sum {A U V R : Type*} [Fintype A] [Fintype U] [Fintype V] [AddCommMonoid R]
    (e : A ≃ U × V) (f : U → V → R) (g : A → R) (he : ∀ x y, f x y = g (e.symm (x,y))) :
    ∑ x, ∑ y, f x y = ∑ a, g a :=
  (Fintype.sum_prod_type (fun v : U × V => f v.1 v.2)).symm.trans
    (Fintype.sum_equiv e.symm _ g fun v => he v.1 v.2)

private theorem same_sum {A R : Type*} [AddCommMonoid R] (i j : Fintype A) (f : A → R) :
    ∑ x ∈ @Finset.univ A i, f x = ∑ x ∈ @Finset.univ A j, f x :=
  congrArg (fun t : Fintype A => ∑ x ∈ @Finset.univ A t, f x) (Subsingleton.elim i j)

private theorem pinned_explicit {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (bi : Fintype (B → Bool)) (ai : Fintype (A → Bool)) (e : A ↪ B) (w : (A → Bool) → R) :
    (∑ x ∈ @Finset.univ (B → Bool) bi, if ∀ j ∉ Set.range e, x j = false then w (x ∘ e) else 0) =
      ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  exact (same_sum bi _ _).trans ((sum_pinned e w).trans (same_sum _ ai w))

private theorem split_pinned {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (ai : Fintype (A → Bool)) (e : (B → Bool) ≃ U × V) (slot : A ↪ B)
    (f : U → V → R) (w : (A → Bool) → R)
    (hp : ∀ u v, (∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = w (e.symm (u,v) ∘ slot))
    (hn : ∀ u v, (¬∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = 0) :
    (∑ u, ∑ v, f u v) = ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  let g (x : B → Bool) := if ∀ i ∉ Set.range slot, x i = false then w (x ∘ slot) else 0
  have hg (u v) : f u v = g (e.symm (u,v)) := by
    unfold g
    split
    · exact hp _ _ ‹_›
    · exact hn _ _ ‹_›
  exact (split_sum e f g hg).trans (pinned_explicit inferInstance ai slot w)

/-- Fix the private assignments. The two equal end words of each antipodal
pair and the retained singleton wires are exactly the original exterior bits
after deleting the zero-filled tails. -/
theorem sum_host_common (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) :
    (∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    ∑ y : LiveBit N cell → Bool, interpret values (assignmentEntry N tags
      ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x) := by
  let w (y : LiveBit N cell → Bool) := interpret values (assignmentEntry N tags
    ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x)
  let f (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :=
    interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))
  apply split_pinned inferInstance (commonEquiv n d blocks width) slot f w
  · intro single pairs hp
    unfold f
    rw [host_common, ite_eq_left hp]
    rfl
  · intro single pairs hn
    unfold f
    rw [host_common, ite_eq_right hn, map_zero]

/-- Sum all shared crossing bits and all private cell assignments, counting
each full assignment once and reading the original exterior port values. -/
theorem sum_common_eq_value (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits) :
    (∑ privateBits, ∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    N.value (fun v r p => interpret values (tags v r p)) x := by
  simp_rw [sum_host_common N cell slot tags values x]
  rw [value_eq_tag_sum, Finset.sum_comm]
  let outer : (LiveBit N cell → Bool) ≃ N.CrossingAssignment cell :=
    Equiv.piCurry (fun e : N.CrossingEdge cell => fun _ : Fin (N.width e.val) => Bool)
  let e := (outer.prodCongr (Equiv.refl (∀ c, N.InsideAssignment cell c))).trans
    (N.cellAssignmentEquiv cell).symm
  let f (v : (LiveBit N cell → Bool) × (∀ c, N.InsideAssignment cell c)) :=
    interpret values (assignmentEntry N tags (e v) x)
  exact (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl)

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalContraction
section
/-! # The global tagged cube contraction in Sections 8 and 11

A path guesses private wire words once per cell, singleton bits once globally,
each cube's independent endpoint words and selector, and its shared internal
edge words. The product of the actual local records carries both parameter
exponents and all table-position multiplicities. Zero padding rejects extra
histories. This gives the coefficient identity (11.2) at every external input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial

open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {Param Gadget E : Type*} [CommRing E]
variable (N : Network D P bits) (cell : N.Site → Cell)

/-- One complete path after expanding all ordered label pairs at the
publicly chosen block width. Supply assignments depend on their actual selectors. -/
abbrev Path (n d blocks b h K s : ℕ) :=
  (∀ c, N.InsideAssignment cell c) × (SingleSlot n d blocks (h*b) → Bool) ×
    (Packet n d blocks → Ports (fun _ : Ends n => h*b)) ×
    ((u : Packet n d blocks → Selector n K h) × (∀ i, (packetNetwork D b s (u i)).Assignment))

/-- Multiply every cell and cube table event for this path. This includes
tagged unary factors and distinguishes a failed check from a zero scalar. -/
noncomputable def pathTag (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (a : Path N cell n d blocks b h K s) : Entry Param Gadget :=
  globalEntry pos D (host N cell slot tags x a.1) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

private theorem sum_two {A R : Type*} [AddCommMonoid R] {l r : Fintype A} {f g : A → R}
    (h : ∀ x, f x = g x) :
    ∑ x ∈ @Finset.univ A l, f x = ∑ x ∈ @Finset.univ A r, g x :=
  Finset.sum_congr (congrArg (@Finset.univ A) (Subsingleton.elim _ _)) (fun x _ => h x)

private theorem packet_explicit {I Sing : Type} [Fintype I] [Fintype Sing]
    (ww : Fintype (Sing → Bool)) (xx : Fintype (I → Ports (fun _ : Ends n => h*b)))
    (uu : Fintype (I → Selector n K h))
    (zz : ∀ u : I → Selector n K h, Fintype (∀ i, (packetNetwork D b s (u i)).Assignment))
    (yy : Fintype (I → Vertex n → Fin (h*b) → Bool))
    (pos : I → TableEntry n b h K s → Gadget) (values : Gadget → E)
    (ht : ∀ i, ValidTables (values ∘ pos i))
    (f : (Sing → Bool) → (I → Ports (fun _ : Ends n => h*b)) → Entry Param Gadget) :
    (∑ w ∈ @Finset.univ _ ww, ∑ x ∈ @Finset.univ _ xx, ∑ u ∈ @Finset.univ _ uu,
      ∑ z ∈ @Finset.univ _ (zz u), interpret values (globalEntry pos D f w x u z)) =
    ∑ w ∈ @Finset.univ _ ww, ∑ y ∈ @Finset.univ _ yy, interpret values (f w (fun i p => y i p.1)) := by
  refine Eq.trans ?_ ((packet_global_expansion pos values ht D f).trans ?_)
  · exact sum_two fun _ => sum_two fun _ => sum_two fun _ => sum_two fun _ => rfl
  · exact sum_two fun _ => sum_two fun _ => rfl

/-- Summing the actual physical paths over all local selectors recovers the
original tagged cell network as an equality of formal polynomials. -/
theorem value_eq_physical_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a : Path N cell n d blocks b h K s, interpret values (pathTag N cell slot tags x pos a) := by
  rw [← sum_common_eq_value N cell slot tags values x]
  simp only [Path, Fintype.sum_prod_type, Fintype.sum_sigma, pathTag]
  apply Finset.sum_congr rfl
  intro inside _
  exact (packet_explicit inferInstance inferInstance inferInstance (fun _ => inferInstance)
    inferInstance pos values ht (host N cell slot tags x inside)).symm

/-- Equation (11.2) with its literal passing path condition, exponent test
and scalar multiplicity product. A zero-valued selected scalar retains its
own address and count in the path record. -/
theorem coefficient_eq_passing_paths (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) (μ : Param →₀ ℕ) :
    let record := pathTag N cell slot tags x pos
    (N.value (fun v r p => interpret values (tags v r p)) x).coeff μ =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0 ∧ (counters (record a)).1 = μ),
        (counters (record a)).2.prod fun g m => values g ^ m := by
  intro tag
  rw [value_eq_physical_paths N cell slot tags x pos values ht, coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  change (interpret values (tag a)).coeff μ = _
  by_cases htag : tag a = 0
  · simp [htag]
  · have eq := congrArg (interpret values) (passed_counters htag)
    rw [← eq, interpret_passed, coeff_monomial]
    simp [htag, eq_comm]

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalTally
section
/-! # Team-owned parameter and gadget tallies for an actual cube path

A weighted host site can hold several original parameter occurrences. All
of them are read from the separated end words. The chosen cube entries add
only scalar multiplicities, at the team owning their concrete product-alphabet
label. Reconstructing the team tallies recovers the polynomial weight of
each passing path, including paths with a zero-valued selected table entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
variable (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Independent original host-site cable words read on the path. -/
noncomputable def pathEdges (a : Path N cell n d blocks b h K s) : PowerSites.LocalEdges N :=
  fun v i => siteWord N cell v i a.1 (fun dir bit => readEnd a.2.1 a.2.2.1 dir (slot bit))

/-- The chosen scalar event at one packet and one cube vertex. -/
noncomputable def pathExtra (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : Entry Param Gadget :=
  (packetNetwork D b s (a.2.2.2.1 pv.1)).read
    (packetTables (fun g => gadget (Param := Param) (pos pv.1 g)) D (a.2.2.2.1 pv.1))
    (a.2.2.2.2 pv.1) (a.2.2.1 pv.1) pv.2

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] [Fintype Gadget] in
private theorem pathExtra_scalar (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : (counters (pathExtra (Param := Param) pos a pv)).1 = 0 := rfl

omit [Fintype Param] [Fintype Gadget] in
/-- A passing path has exactly the product of its original cell factors
and the individual selected cube-position tags. -/
theorem pathTag_eq_product (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    pathTag N cell slot tags x pos a =
      (∏ v, tags v (pathEdges slot a v) (fun p => x p.val)) * ∏ pv, pathExtra pos a pv := by
  have eq : ∏ pv, pathExtra (Param := Param) pos a pv =
      ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
        (packetTables (fun g => gadget (Param := Param) (pos i g)) D (a.2.2.2.1 i))
        (a.2.2.2.2 i) (a.2.2.1 i) := Fintype.prod_prod_type _
  rw [eq]
  unfold pathTag globalEntry host at hpass ⊢
  split_ifs at hpass ⊢
  · exact congrArg (· * _) (Fintype.prod_fiberwise cell (fun v => tags v (pathEdges slot a v) (fun p => x p.val)))
  · simp at hpass

/-- Ownership of the actual physical factors for the chosen minimizing
coordinate. Both an original cell site and a cube vertex route by their
symbol in that coordinate. -/
def pathOwner (label : Cell → Label (n+1) d) (team : Fin d → Team)
    (a : Path N cell n d blocks b h K s) : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) → Team :=
  let i := chosen b s a.2.2.2.1
  Sum.elim (fun v => team (label (cell v) i)) (fun pv => team (vertexLabel pv.1 pv.2 i))

variable (words : PowerWords Team Param Gadget B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Team)

/-- Distributed tallies, using precisely one slot for each original weighted
occurrence, even when several occur in the same packed host box. -/
noncomputable def pathTally (a : Path N cell n d blocks b h K s) : Tally Team Param Gadget B :=
  words.localTally (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a) (pathOwner label team a)

/-- Each passing path's polynomial is the monomial reconstructed from its
team-owned multiplicities and original binary power choices. -/
theorem interpret_path_tally (values : Gadget → E) (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    interpret values (pathTag N cell slot tags x pos a) =
      monomial (pathTally slot tags x pos words label team a).exponents
        ((pathTally slot tags x pos words label team a).coefficient values) := by
  have eq := pathTag_eq_product slot tags x pos a hpass
  rw [eq]
  exact words.interpret_local_product (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) values (pathExtra_scalar pos a) (eq ▸ hpass)

/-- The actual polynomial contraction as the passing, team-tallied path sum. -/
theorem value_eq_tallied_paths (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => pathTag N cell slot tags x pos a ≠ 0),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : pathTag N cell slot tags x pos a = 0
  · simp [hz]
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x pos words label team values a hz

private theorem filters_same {A : Type*} (p : A → Prop) (d e : DecidablePred p) (i j : Fintype A) :
    @Finset.filter A p d (@Finset.univ A i) = @Finset.filter A p e (@Finset.univ A j) := by
  cases Subsingleton.elim d e
  cases Subsingleton.elim i j
  rfl

/-- The same expansion with the caller's enumeration of physical paths.
Enumerations arising from explicit public row orders and from abstract finite
networks agree on the finite set of accepted paths. -/
theorem value_eq_enumerated_tallies (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i))
    (paths : Fintype (Path N cell n d blocks b h K s))
    (test : DecidablePred (fun a => pathTag N cell slot tags x pos a ≠ 0)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ @Finset.filter _ (fun a => pathTag N cell slot tags x pos a ≠ 0) test (@Finset.univ _ paths),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  refine (value_eq_tallied_paths slot tags x pos words label team values ht).trans ?_
  exact Finset.sum_congr (filters_same _ _ _ _ _) fun _ _ => rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0223
section


-- SOURCE OAI.Computability.BorderVNP.TransmissionISA
section
/-!
# Physical transmissions and local wire guesses

For each seven-word range the evaluator skips unrelated teams before scanning its bits.
The origin of a remote delivery compares the physical link to its own data. The receiver
reads its corresponding endpoint. A local shared wire chooses a bit once and writes that
bit to both consumers. Registers 0 through 16 carry the persistent range state, and the
fixed endpoint-address routine occupies the upper register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

namespace Transmission

/-- Initialization of the local team, constants, range and prefix-directory cursors. -/
def setup : Code := .block [
  readFrame 0 27 28 0, .constant 1 1, .constant 2 0, readFrame 3 27 28 12,
  readFrame 4 27 28 13, .copy 5 2, readFrame 6 27 28 20]

/-- Load a directory word and advance the cursor by one. -/
def popWord (dst cursor : Reg) : Code := .seq (.load dst cursor) (.binary .add cursor cursor 1)

/-- The seven directory fields are kind, both teams, length, source, and two destinations.
The eighth word in the separate directory is this range's ordinal within its team pair. -/
def loadRange : Code := .block [
  popWord 8 3, popWord 9 3, popWord 10 3, popWord 11 3,
  popWord 12 3, popWord 13 3, popWord 14 3, popWord 15 6, .copy 16 2]

/-- Place the current bit at the same offset in one of the cell input arrays. -/
def writeBit (dest : Reg) : Code := .seq (.binary .add 17 dest 16) (.store 17 19)

/-- Fetch the origin's actual literal or prepared substituted pin bit. -/
def sourceBit : Code := .seq (.binary .add 17 12 16) (.load 19 17)

/-- Locally shared variables are unconstrained by physical links. Guess once, then fill both
slots from the same register. -/
def localShared : Code := .block [
  .choose (.copy 19 1) (.copy 19 2), writeBit 13, writeBit 14]

/-- When the delivery's two teams coincide, read the source directly. -/
def localData : Code := .seq sourceBit (writeBit 14)

/-- Call the physical address calculation for this range's current bit. -/
def endpoint (peer : Reg) : Code := .block [
  .copy 30 peer, .binary .add 31 15 16, endpointAddress]

/-- Copy a bit of the actual physical endpoint to a local consumer. -/
def receive (peer dest : Reg) : Code := .block [endpoint peer, .load 19 48, writeBit dest]

/-- A remote origin checks its data against the value supplied on the actual link. -/
def send : Code := .block [endpoint 10, .load 20 48, sourceBit, .ifEq 19 20 .nop .reject]

/-- Scan a range once, terminating after its declared number of bits. -/
def scan (bit : Code) : Code :=
  .whileLt 16 11 (.seq bit (.binary .add 16 16 1))

/-- A shared range uses two local slots, or one slot at each of two remote endpoints. -/
def shared : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localShared) (scan (receive 10 13)))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- A data range uses a source bit on team A and a single destination on team B. -/
def delivery : Code :=
  .ifEq 0 9 (.ifEq 9 10 (scan localData) (scan send))
    (.ifEq 0 10 (scan (receive 9 14)) .nop)

/-- Dispatch one decoded range, rejecting a malformed type tag. -/
def dispatch : Code := .ifEq 8 2 shared (.ifEq 8 1 delivery .reject)

/-- Load, process, and advance one public range descriptor. -/
def step : Code := .block [loadRange, dispatch, .binary .add 5 5 1]

end Transmission

/-- The fixed ISA program which handles every data and shared-wire range on one team. -/
def transmitRanges : Code := .seq Transmission.setup (.whileLt 5 4 Transmission.step)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAPartnerLoop
section
/-! # Checking all incident partners in the native routing program

Each outer iteration skips the local team, runs the supplied check on any other team, and
increments the physical partner register. The forward estimate and the converse below apply to
the same instruction loop, even when a partner's check rejects. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Completeness, time, and soundness of the check at one incident partner. -/
structure PartnerCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (teams team cost : ℕ) (c : Code) (Inv : Bank w → Prop) (ok : ℕ → Prop) : Prop where
  /-- A valid block passes within the declared allowance. -/
  complete : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ok i →
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ cost ∧ Inv t ∧ t 11 = s 11
  /-- A returning block has passed the test on its actual physical input. -/
  sound : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ∀ {es t mt},
    Runs pub macros c s m es t mt → mt = m ∧ Inv t ∧ t 11 = s 11 ∧ ok i

/-- The partner counter is independent of the persistent setup registers. -/
structure PartnerRegs (teams team : ℕ) (Inv : Bank w → Prop) : Prop where
  /-- Increment register, local team and total team count. -/
  values : ∀ s, Inv s → (s 1).val = 1 ∧ (s 2).val = team ∧ (s 3).val = teams
  /-- Overwriting the loop counter preserves the persistent setup. -/
  counter : ∀ s, Inv s → ∀ v, Inv (Function.update s 11 v)

/-- The literal outer loop, including the branch which skips the caller. -/
def partnerLoop (other : Code) : Code :=
  .whileLt 11 3 (.seq (.ifEq 11 2 .nop other) (.binary .add 11 11 1))

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryISA
section
/-! # Fixed team instruction table for the Section 7.3 delivery directory

The output pointer comes from frame word 8. The frame's words 64–70 hold the private and
live placement-table bases, bottom bundle/site count, site count, site block width, padded
description width and presence of the additional pin field. The preceding placement stage
writes two words per table entry, the final cell and the start of the slot range within its bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Load public layout words and compute the row-major loop dimensions. Register 19
counts candidates, 20 is the next output word, and 21 retains the start of the output. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 2,
  readFrame 3 62 63 1, readFrame 4 62 63 2, readFrame 5 62 63 3, readFrame 6 62 63 4,
  readFrame 7 62 63 67, readFrame 8 62 63 68, readFrame 9 62 63 69,
  readFrame 10 62 63 70, .binary .add 10 10 1,
  readFrame 11 62 63 64, readFrame 12 62 63 65, readFrame 13 62 63 66,
  .binary .mul 13 13 2, .binary .div 14 5 8, .binary .add 14 14 2,
  .binary .div 15 5 2, .binary .sub 17 3 1, .binary .mul 17 17 6,
  .binary .mul 16 10 5, .binary .add 16 16 17, .binary .add 17 5 17,
  .binary .mul 18 3 4, .binary .mul 18 18 10, .binary .mul 18 18 14, .binary .add 18 13 18,
  .copy 19 0, readFrame 21 62 63 8, .copy 20 21]

/-- Compute the overlap of one source field and one uniform block. The inputs 22–25
are the source start, source width, block width and candidate block step. The outputs
26, 27, 28 and 38 hold the absolute block number, block start, overlap start and width. -/
def intersection : Code := .block [
  .binary .div 26 22 24, .binary .add 26 26 25, .binary .mul 27 26 24,
  .ifLt 22 27 (.copy 28 27) (.copy 28 22),
  .binary .add 29 22 23, .binary .add 30 27 24,
  .ifLt 30 29 (.copy 29 30) .nop,
  .ifLt 29 28 (.copy 38 0) (.binary .sub 38 29 28)]

/-- Fetch a two-word placement. Register 31 holds the placement index and the
two results are delivered to the cell and destination-start registers 36 and 37. -/
def getPlacement (base : Reg) : Code := .block [
  .binary .mul 39 31 2, .binary .add 39 base 39, .load 36 39,
  .binary .add 39 39 1, .load 37 39]

/-- One private candidate addresses a suffix of a live literal. The first bit delivered
is the overlap start relative to the physical processor tail. -/
def privateCandidate : Code := .block [
  .binary .div 31 19 2, .binary .mod 25 19 2, .binary .mul 22 31 9,
  .copy 23 9, .copy 24 15, intersection,
  .binary .div 32 26 4, .binary .mod 33 26 4, .copy 34 0,
  .binary .sub 35 5 15, .binary .sub 40 28 27, .binary .add 35 35 40,
  getPlacement 11, .binary .sub 40 28 22, .binary .add 37 37 40]

/-- One live-field candidate transports a consecutive range from the actual literal
or pinned-field source to the correct occurrence of the initial site block. -/
def liveCandidate : Code := .block [
  .binary .sub 41 19 13, .binary .div 42 41 14, .binary .mod 25 41 14,
  .binary .div 43 42 10, .binary .div 32 43 4, .binary .mod 33 43 4,
  .binary .mod 34 42 10, .binary .mul 22 33 16, .binary .mul 41 34 17,
  .binary .add 22 22 41, .copy 23 5, .copy 24 8, intersection,
  .binary .sub 35 28 22, .binary .mul 31 32 7, .binary .add 31 31 26,
  getPlacement 12, .binary .sub 40 28 27, .binary .add 37 37 40]

/-- Seven consecutive output words are calculated in registers 32–38. -/
def candidate : Code := .ifLt 19 13 privateCandidate liveCandidate

/-- Store a list of source registers at consecutive word addresses, advancing the cursor
once after every store. The emitted instruction sequence has fixed length. -/
def pushWords : List Reg → Code
  | [] => .nop
  | r :: rs => .seq (.store 20 r) (.seq (.binary .add 20 20 1) (pushWords rs))

/-- Emit a candidate if and only if it contains at least one bit, then advance to the
next candidate. -/
def rowStep : Code := .block [
  candidate, .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop,
  .binary .add 19 19 1]

/-- Compute the output row count and the address of frame word nine. -/
def finishCalc : Code := .block [.binary .sub 40 20 21,.constant 41 7,.binary .div 40 40 41,
  .publicWord 62 0,.constant 63 9,.binary .add 62 62 63]

/-- Store the populated row count in frame word 9 using the displacement of the
seven-word-aligned output cursor. -/
def finish : Code := .seq finishCalc (.store 62 40)

/-- The complete length-independent assembly fragment generating private, literal and
extra pinned-field demands from the reconstructed placements. -/
def program : Code := .block [setup, .whileLt 19 18 rowStep, finish]

/-- The delivery directory makes no guesses and calls no private subroutine. -/
theorem deterministic : program.deterministic = true := by decide

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryEval
section
/-! # Register semantics of the placement directory's candidate calculation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Immutable loop registers loaded from the common public frame. -/
structure Prepared (d : Layout) (privateBase liveBase : ℕ) (s : Reg → ℕ) : Prop where
  /-- The zero, one and two registers. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2
  /-- Scalar fields in registers 3–10. -/
  sizes : s 3 = d.teams ∧ s 4 = d.processors ∧ s 5 = d.literal ∧ s 6 = d.link ∧
    s 7 = d.sites ∧ s 8 = d.block ∧ s 9 = d.description ∧ s 10 = d.fields
  /-- Public array bases. -/
  bases : s 11 = privateBase ∧ s 12 = liveBase
  /-- Cached candidate counts and input strides. -/
  derived : s 13 = 2*d.entries ∧ s 14 = d.literal/d.block+2 ∧ s 15 = d.literal/2 ∧
    s 16 = d.stride ∧ s 17 = d.literal+(d.teams-1)*d.link ∧ s 18 = d.candidates

/-- Decode the public scalar parameters installed by the layout stage. -/
def frameLayout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨f 1, f 2, f 3, f 4, f 67, f 68, f 69, f 66, f 70 + 1⟩

/-- The read-only setup computes all the loop sizes and points the writer at the
public output bank. Its starting candidate is zero. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let t := setup.evalNat pub mem s
    Prepared (frameLayout pub mem) (frameField pub mem 64) (frameField pub mem 65) t ∧
      t 19 = 0 ∧ t 20 = frameField pub mem 8 ∧ t 21 = frameField pub mem 8 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp (config := { decide := true }) [setup, Code.block, Code.evalNat, readFrameFixed, addressOp,
      frameLayout, Layout.stride, Layout.candidates, Nat.mul_comm]

/-- Read the pair of words at the indexed placement entry. -/
def placement (mem : ℕ → ℕ) (base j : ℕ) : ℕ × ℕ :=
  (mem (base + j*2), mem (base + j*2 + 1))

/-- The seven native result registers in their wire order. -/
def result (s : Reg → ℕ) : Row := ⟨s 32,s 33,s 34,s 35,s 36,s 37,s 38⟩

/-- The overlap fragment returns the actual start, end and saturated width. -/
theorem intersect_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let i := s 22/s 24+s 25
    let left := i*s 24
    let lo := max (s 22) left
    let hi := min (s 22+s 23) (left+s 24)
    intersection.evalNat pub mem s =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 26 i) 27 left) 28 lo) 30 (left+s 24)) 29 hi) 38
          (if hi < lo then s 0 else hi-lo) := by
  dsimp only
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, addressOp,
      left, right, max_def_lt, min_def_lt', Function.update_comm (show (29 : Reg) ≠ 30 by decide),
      Function.update_idem] <;> split <;> simp_all

/-- Every seven-word candidate calculated by the public machine agrees with the
corresponding private-tail or live-site intersection, including zero-width candidates. -/
theorem candidate_eval {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d p l s) :
    result (candidate.evalNat pub mem s) = d.row (placement mem p) (placement mem l) (s 19) := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries <;>
    simp (config := { decide := true }) [candidate, Code.block, Code.evalNat, privateCandidate,
      liveCandidate, intersect_eval, getPlacement, addressOp, result, Layout.row, Layout.privateRow,
      Layout.liveRow, placement, slice, priv, h0,h1,h2,h4,h5,h7,h8,h9,h10,h11,h12,h13,
      h14,h15,h16,h17] <;> omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryFit
section
/-! # Public word-fit tests for the compact delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- For one candidate it suffices to fit its half-open field and block endpoints.
The explicit index bound also covers a zero-width block during setup. -/
structure EndpointsFit (w start len block step : ℕ) : Prop where
  /-- Positive width is the Euclidean divisor. -/
  positive : 0 < block
  /-- Absolute block number. -/
  index : start/block+step < 2^w
  /-- End of the source field. -/
  fieldEnd : start+len < 2^w
  /-- End of the addressed uniform block. -/
  blockEnd : (start/block+step)*block+block < 2^w

private theorem intersection_safe_iff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    intersection.safeReadOnly w pub mem s ↔ EndpointsFit w (s 22) (s 23) (s 24) (s 25) := by
  have iff : ∀ a b c e, EndpointsFit w a b c e ↔ 0 < c ∧ a/c+e < 2^w ∧
      a+b < 2^w ∧ (a/c+e)*c+c < 2^w := fun a b c e =>
    ⟨fun h => ⟨h.positive,h.index,h.fieldEnd,h.blockEnd⟩,fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits,addressOp,left,right,iff] <;> omega

/-- The private case uses the end of the actual two-word descriptor and both output
offsets. These numerical inequalities only refer to the original public layout. -/
def LayoutFitsPrivate (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i/2
  let start := j*d.description
  let block := d.literal/2
  let step := i%2
  let beginAt := max start ((start/block+step)*block)
  EndpointsFit w start d.description block step ∧
    base+j*2+1 < 2^w ∧ d.literal + beginAt < 2^w ∧ (dest j).2+beginAt < 2^w

/-- The live case uses its team/site entry in the two-word public placement array.
The stored offset and both intersection endpoints are checked before writing a row. -/
def LayoutFitsLive (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i - 2*d.entries
  let k := d.literal/d.block+2
  let u := j/k
  let a := u/d.fields
  let team := a/d.processors
  let start := a%d.processors*d.stride + u%d.fields*(d.literal+(d.teams-1)*d.link)
  let site := start/d.block+j%k
  let entry := team*d.sites+site
  let beginAt := max start (site*d.block)
  EndpointsFit w start d.literal d.block (j%k) ∧
    base+entry*2+1 < 2^w ∧ (dest entry).2+(beginAt-site*d.block) < 2^w

private theorem componentFits {x y base cap : ℕ} (h : base+(x+y)*2+1 < cap) : x < cap := by omega

/-- A finite list of ordinary coordinate inequalities certifies each candidate's
actual fixed-word computation, including all subtractions and Euclidean divisors. -/
theorem candidate_safe {w : ℕ} {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) (h : Prepared d p l s) (hp : 0 < d.processors) (hf : 0 < d.fields)
    (hrow : if s 19 < 2*d.entries then LayoutFitsPrivate d w p (placement mem p) (s 19)
      else LayoutFitsLive d w l (placement mem l) (s 19)) :
    candidate.safeReadOnly w pub mem s := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries
  · simp only [priv,ite_true,LayoutFitsPrivate,placement] at hrow
    obtain ⟨he,ha,ho,hd⟩ := hrow
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,privateCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h15,h4,h5,h9,h1,h2,h11,hp,intersect_eval,getPlacement,
      intersection_safe_iff,room]
    omega
  · simp only [priv,ite_false,LayoutFitsLive,placement] at hrow
    obtain ⟨he,ha,hd⟩ := hrow
    have hx := componentFits ha
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,liveCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h14,h8,h10,h4,h16,h17,h5,h7,h1,h2,h12,hp,hf,intersect_eval,
      getPlacement,intersection_safe_iff,room]
    repeat' apply And.intro
    all_goals omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAEdge
section
/-!
# Native per-cable mean update in a label trial

The two outputs are the contributions before and after pinning the current cell,
in units of the common denominator `Z²`. Each cable has two distinct endpoints.
Register 5 is zero when the current cell is its source. Registers 3 and 4 hold
the source and destination bins. The other endpoint has been pinned precisely
when its index in register 6 is below the current index in register 1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Scaled cable mean before choosing the current label. -/
def edgeBefore (z c other otherLabel otherBin width : ℕ) : ℕ :=
  if other < c then if otherLabel = otherBin then width*z else 0 else width

/-- Pinning the current endpoint multiplies a matching contribution by the label count. -/
def edgeAfter (z v ownBin before : ℕ) : ℕ := if v = ownBin then before*z else 0

def bins : Code :=
  .ifEq 5 11 (.seq (.copy 12 3) (.copy 13 4)) (.seq (.copy 12 4) (.copy 13 3))

def before : Code :=
  .ifLt 6 1 (.ifEq 7 13 (.binary .mul 9 8 0) (.copy 9 11)) (.seq (.copy 9 8) .nop)

def after : Code :=
  .ifEq 2 12 (.binary .mul 10 9 0) (.copy 10 11)

/-- Fixed table for one incident descriptor. Registers 9 and 10 receive the two
scaled means, register 11 holds zero, and registers 12 and 13 hold the oriented bins. -/
def edgeContrib : Code := .block [.constant 11 0, bins, before, after]

/-- No choice, sign change, or call occurs in the edge contribution. -/
theorem edgeContrib_deterministic : edgeContrib.deterministic = true := rfl

/-- All registers outside the two outputs and three scratch words are preserved. -/
theorem edgeContrib_keeps (k : Reg) (h : k.val < 9 ∨ 13 < k.val) :
    edgeContrib.keeps k = true := by
  have ne (d : Reg) (lo : 9 ≤ d.val) (hi : d.val ≤ 13) : k ≠ d := by
    rintro rfl
    omega
  simp [edgeContrib, Code.block, bins, before, after, Code.keeps, ne 9 (by decide) (by decide),
    ne 10 (by decide) (by decide), ne 11 (by decide) (by decide), ne 12 (by decide) (by decide),
    ne 13 (by decide) (by decide)]

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem bins_run (s : Bank w) :
    ∃ t, Runs pub macros bins s m (List.replicate 3 (tick w)) t m ∧
      t 12 = (if s 5 = s 11 then s 3 else s 4) ∧
      t 13 = (if s 5 = s 11 then s 4 else s 3) ∧
      ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
  have branch (i j : Reg) (hj : j ≠ 12) :
      ∃ t, Runs pub macros (.seq (.copy 12 i) (.copy 13 j)) s m [tick w, tick w] t m ∧
        t 12 = s i ∧ t 13 = s j ∧ ∀ k, k ≠ 12 → k ≠ 13 → t k = s k := by
    let s' := Function.update s 12 (s i)
    have a : Runs pub macros (.copy 12 i) s m [tick w] s' m := Runs.localStep m rfl rfl
    have b : Runs pub macros (.copy 13 j) s' m [tick w] (Function.update s' 13 (s' j)) m :=
      Runs.localStep m rfl rfl
    exact ⟨_, a.seq b, by simp (config := {decide := true}) [s'], by simp [s',hj],
      fun k h₁ h₂ => by simp [s',h₁,h₂]⟩
  by_cases h : s 5 = s 11
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 3 4 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩
  · obtain ⟨t,run,h₁,h₂,rest⟩ := branch 4 3 (by decide)
    exact ⟨t, Runs.ifEq (by simpa [h] using run), by simpa [h] using h₁,
      by simpa [h] using h₂, rest⟩

private theorem before_run (s : Bank w) :
    let b := if s 6 < s 1 then (if s 7 = s 13 then s 8 * s 0 else s 11) else s 8
    Runs pub macros before s m (List.replicate 3 (tick w)) (Function.update s 9 b) m := by
  dsimp only
  apply Runs.ifLt
  by_cases h : s 6 < s 1
  · simp only [h, ite_true]
    apply Runs.ifEq
    by_cases he : s 7 = s 13 <;> simp only [he, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl
  · simp only [h, ite_false]
    have a : Runs pub macros (.copy 9 8) s m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    have b : Runs pub macros .nop _ m [tick w] (Function.update s 9 (s 8)) m :=
      Runs.localStep m rfl rfl
    exact a.seq b

private theorem after_run (s : Bank w) :
    let b := if s 2 = s 12 then s 9 * s 0 else s 11
    Runs pub macros after s m (List.replicate 2 (tick w)) (Function.update s 10 b) m := by
  dsimp only
  apply Runs.ifEq
  by_cases h : s 2 = s 12 <;> simp only [h, ite_true, ite_false] <;> exact Runs.localStep m rfl rfl

/-- Execute the oriented edge calculation on actual words. The scale bound ensures
that both multiplications agree with natural arithmetic. Every path takes nine
ordinary plus ticks and leaves shared memory untouched. -/
theorem edgeContrib_run (s : Bank w) (hz : 0 < (s 0).val)
    (fit : (s 8).val * (s 0).val^2 < 2^w) :
    let own := if (s 5).val = 0 then (s 3).val else (s 4).val
    let other := if (s 5).val = 0 then (s 4).val else (s 3).val
    let b := edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val
    ∃ t, Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) t m ∧
      (t 9).val = b ∧ (t 10).val = edgeAfter (s 0).val (s 2).val own b ∧
      ∀ k : Reg, k.val < 9 ∨ 13 < k.val → t k = s k := by
  let s₀ := Function.update s 11 (0 : Word w)
  have r₀ : Runs pub macros (.constant 11 0) s m [tick w] s₀ m := Runs.localStep m rfl rfl
  obtain ⟨s₁,r₁,h₁₂,h₁₃,hrest⟩ := bins_run (pub := pub) (macros := macros) (m := m) s₀
  let b := if s₁ 6 < s₁ 1 then (if s₁ 7 = s₁ 13 then s₁ 8 * s₁ 0 else s₁ 11) else s₁ 8
  let s₂ := Function.update s₁ 9 b
  let a := if s₂ 2 = s₂ 12 then s₂ 9 * s₂ 0 else s₂ 11
  let s₃ := Function.update s₂ 10 a
  have run : Runs pub macros edgeContrib s m (List.replicate 9 (tick w)) s₃ m :=
    r₀.seq (r₁.seq ((before_run s₁).seq (after_run s₂)))
  have hr (k : Reg) (hk : k.val < 11) : s₁ k = s k := by
    have h₁ : k ≠ 11 := by rintro rfl; norm_num at hk
    have h₂ : k ≠ 12 := by rintro rfl; norm_num at hk
    have h₃ : k ≠ 13 := by rintro rfl; norm_num at hk
    simpa [s₀, h₁] using hrest k h₂ h₃
  have hzero : s₁ 11 = 0 := by simpa [s₀] using hrest 11 (by decide) (by decide)
  simp (config := {decide := true}) [s₀] at h₁₂ h₁₃
  have hmul : (s 8).val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  let own := if (s 5).val = 0 then (s 3).val else (s 4).val
  let other := if (s 5).val = 0 then (s 4).val else (s 3).val
  have orient : s 5 = 0 ↔ (s 5).val = 0 := Fin.ext_iff
  have hown : (s₁ 12).val = own := by simp only [h₁₂,apply_ite Fin.val, orient,own]
  have hother : (s₁ 13).val = other := by simp only [h₁₃,apply_ite Fin.val, orient,other]
  have hb : b.val = edgeBefore (s 0).val (s 1).val (s 6).val (s 7).val other (s 8).val := by
    simp only [b,hr 6 (by decide),hr 1 (by decide),hr 7 (by decide),hr 8 (by decide),
      hr 0 (by decide),hzero,apply_ite Fin.val,Fin.lt_def,Fin.ext_iff,Fin.val_mul,
      Nat.mod_eq_of_lt hmul,hother,edgeBefore,Fin.val_zero]
  have hb_le : b.val ≤ (s 8).val * (s 0).val := by
    rw [hb,edgeBefore]; split
    · split <;> omega
    · exact Nat.le_mul_of_pos_right _ hz
  have ha_fit : b.val * (s 0).val < 2^w := by
    rw [pow_two, ← Nat.mul_assoc] at fit
    exact (Nat.mul_le_mul_right _ hb_le).trans_lt fit
  rw [hb] at ha_fit
  refine ⟨s₃,run,?_,?_,fun k hk => run.keepsReg (edgeContrib_keeps k hk)⟩
  · change (s₃ 9).val = edgeBefore _ _ _ _ other _
    simpa (config := {decide := true}) [s₃,s₂] using hb
  · change (s₃ 10).val = edgeAfter _ _ own (edgeBefore _ _ _ _ other _)
    simp (disch := decide) only [s₃,s₂,a,Function.update_self,Function.update_of_ne,
      hr 2 (by decide),hr 0 (by decide),hzero,apply_ite Fin.val,Fin.ext_iff,Fin.val_mul,
      hown,Nat.mod_eq_of_lt ha_fit,hb,edgeAfter,Fin.val_zero]
end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAEdgeRows
section
/-! # Identifying native cable contributions with the public mean numerators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice

/-- The width descriptor viewed from its source (direction zero) or its destination. -/
def orientedCable {C : Type*} (dir : ℕ) (c other : C) (width : ℕ) : Traffic C :=
  if dir = 0 then .cable c other width else .cable other c width

/-- The two integers computed by the native edge fragment are the scaled
conditional bin means before and after the trial. The old prefix fixes the
opposite endpoint exactly when its ordinal precedes the current cell. -/
theorem edgeContrib_rows {n z : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin (z+1))
    (c other : Fin n) (v u j : Fin (z+1)) (dir width : ℕ) (hc : c ∉ s)
    (hne : other ≠ c) (hprefix : other ∈ s ↔ other < c) :
    let own := if dir = 0 then u.val else j.val
    let opp := if dir = 0 then j.val else u.val
    let b := edgeBefore (z+1) c.val other.val (x other).val opp width
    let row := orientedCable dir c other width
    b = rowNat s x (.inl (u,j)) row ∧
      edgeAfter (z+1) v.val own b =
        rowNat (insert c s) (Function.update x c v) (.inl (u,j)) row := by
  dsimp only
  by_cases hd : dir = 0 <;> by_cases ho : other < c
  all_goals
    have hm : other ∈ s ↔ other.val < c.val := hprefix
    simp only [hd,ite_true,ite_false,orientedCable,rowNat,edgeBefore,edgeAfter,factor,
      hc,Finset.mem_insert,Function.update_self,Function.update_of_ne hne,hne,
      hm,Fin.ext_iff,← Fin.lt_def,ho,false_or,or_false]
  all_goals split_ifs <;> simp_all

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISASelect
section
/-! # Native least-minimizer scan of the label trials

The first candidate initializes the incumbent. Subsequent candidates replace it
only on strict score improvement, so ties are resolved by the public label order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def saveBest : Code := .seq (.copy 17 2) (.copy 18 16)

def compareBest : Code := .ifLt 16 18 saveBest .nop

def selectBody (candidate : Code) : Code :=
  .seq candidate (.seq compareBest (.binary .add 2 2 20))

/-- Fixed label scan. Register 0 holds the positive alphabet size, 20 holds one,
and 23 holds zero. A candidate fragment receives its label in 2 and returns its
score in 16. The final least minimizing label and score are left in 17 and 18. -/
def select (candidate : Code) : Code :=
  .block [.copy 2 23, candidate, saveBest, .copy 2 20, .whileLt 2 0 (selectBody candidate)]

/-- The selection instructions introduce writes only to the label cursor and
the two incumbent registers. -/
theorem select_keeps {candidate : Code} {r : Reg} (h : candidate.keeps r = true)
    (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) : (select candidate).keeps r = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.keeps,h,h₂,h₁₇,h₁₈]

/-- Selection introduces no nondeterminism. -/
theorem select_deterministic {candidate : Code} (h : candidate.deterministic = true) :
    (select candidate).deterministic = true := by
  simp [select,Code.block,selectBody,compareBest,saveBest,Code.deterministic,h]

variable {w z : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {candidate : Code} {cost : ℕ} {f : Fin (z+1) → ℕ} {Ready : Bank w → Prop}

/-- The candidate fragment's required register and cost interface. Persistent
input registers, the label cursor, and the two incumbents survive each trial. -/
structure SelectionTrial (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (candidate : Code) (cost : ℕ) (f : Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) : Prop where
  /-- The alphabet size and the constants used by the scan are present. -/
  values : ∀ s, Ready s → (s 0).val = z+1 ∧ (s 20).val = 1 ∧ (s 23).val = 0
  /-- Cursor and incumbent assignments preserve the candidate input invariant. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 →
    ∀ v, Ready (Function.update s r v)
  /-- Candidate evaluation preserves the registers owned by the minimizer. -/
  keeps : ∀ r : Reg, r = 2 ∨ r = 17 ∨ r = 18 → candidate.keeps r = true
  /-- A fitted trial returns the actual natural score in register 16. -/
  run : ∀ (i : Fin (z+1)) s, Ready s → (s 2).val = i.val →
    ∃ es t, Runs pub macros candidate s m es t m ∧ traceCost es ≤ cost ∧ Ready t ∧ (t 16).val = f i

private def Best (f : Fin (z+1) → ℕ) (k : ℕ) (b : Fin (z+1)) : Prop :=
  b.val < k ∧ ∀ j : Fin (z+1), j.val < k → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem best_next {i b : Fin (z+1)} (h : Best f i.val b) :
    Best f (i.val+1) (if f i < f b then i else b) := by
  obtain ⟨hb,hmin⟩ := h
  by_cases hlt : f i < f b
  · simp only [hlt,ite_true,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨le_rfl,fun _ => le_rfl⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      have h' := (hmin j (by omega)).1
      exact ⟨by omega,fun hj' => by omega⟩
  · simp only [hlt,ite_false,Best]
    refine ⟨by omega,fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; exact ⟨by omega,fun _ => Fin.le_def.mpr (by omega)⟩
    · have hne : j.val ≠ i.val := fun e => he (Fin.ext e)
      exact hmin j (by omega)

private def saved (s : Bank w) : Bank w :=
  Function.update (Function.update s 17 (s 2)) 18 (s 16)

private theorem save_run (s : Bank w) :
    Runs pub macros saveBest s m [tick w,tick w] (saved s) m := by
  let u := Function.update s 17 (s 2)
  have a : Runs pub macros (.copy 17 2) s m [tick w] u m := Runs.localStep m rfl rfl
  have b : Runs pub macros (.copy 18 16) u m [tick w] (Function.update u 18 (u 16)) m :=
    Runs.localStep m rfl rfl
  simpa (config := {decide := true}) [u,saved,saveBest] using a.seq b

private theorem saved_ready (ctx : SelectionTrial pub macros m candidate cost f Ready)
    {s : Bank w} (hr : Ready s) : Ready (saved s) :=
  ctx.write _ (ctx.write _ hr 17 (by simp) _) 18 (by simp) _

private theorem compare_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) {b i : Fin (z+1)}
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b)
    (hi : (s 2).val = i.val) (hf : (s 16).val = f i) :
    let b' := if f i < f b then i else b
    ∃ es t, Runs pub macros compareBest s m es t m ∧ traceCost es ≤ 3 ∧ Ready t ∧
      (t 17).val = b'.val ∧ (t 18).val = f b' ∧ t 2 = s 2 := by
  dsimp only
  by_cases h : f i < f b
  · have guard : s 16 < s 18 := Fin.lt_def.mpr (by simpa [hf,hs] using h)
    simp only [h,ite_true]
    refine ⟨_,saved s,Runs.ifLt (by simpa [guard] using save_run s),by rfl, saved_ready ctx hr,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) [saved,hi,hf]
  · have guard : ¬ s 16 < s 18 := fun he => h (by simpa [hf,hs] using Fin.lt_def.mp he)
    have no : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
    simp only [h,ite_false]
    exact ⟨_,s,Runs.ifLt (by simpa [guard] using no), by change 2 ≤ 3; decide, hr,hb,hs,rfl⟩

private theorem select_loop (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) (hle : (s 2).val ≤ z+1) (b : Fin (z+1))
    (hb : (s 17).val = b.val) (hs : (s 18).val = f b) (best : Best f (s 2).val b) :
    ∃ es t, Runs pub macros (.whileLt 2 0 (selectBody candidate)) s m es t m ∧
      traceCost es ≤ (z+1-(s 2).val)*(cost+5)+1 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  by_cases hlt : (s 2).val < z+1
  · let i : Fin (z+1) := ⟨_,hlt⟩
    have guard : s 2 < s 0 := Fin.lt_def.mpr ((ctx.values s hr).1.symm ▸ hlt)
    obtain ⟨es,u,ru,eu,hu,fu⟩ := ctx.run i s hr rfl
    have keep (r : Reg) (h : r = 2 ∨ r = 17 ∨ r = 18) : u r = s r :=
      ru.keepsReg (ctx.keeps r h)
    have hu₂ : (u 2).val = i.val := congrArg Fin.val (keep 2 (by simp))
    obtain ⟨fs,v,rv,ev,hv,bv,sv,hv₂⟩ := compare_run ctx u hu
      ((congrArg Fin.val (keep 17 (by simp))).trans hb)
      ((congrArg Fin.val (keep 18 (by simp))).trans hs) hu₂ fu
    let t := Function.update v 2 (v 2 + v 20)
    have rt : Runs pub macros (.binary .add 2 2 20) v m [tick w] t m := Runs.localStep m rfl rfl
    have ht : Ready t := ctx.write _ hv 2 (by simp) _
    have hfit : z+1 < 2^w := (ctx.values v hv).1 ▸ (v 0).isLt
    have hvval := (congrArg Fin.val hv₂).trans hu₂
    have ht₂ : (t 2).val = i.val+1 := by
      simp only [t,Function.update_self,Fin.val_add,(ctx.values v hv).2.1,hvval]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    let b' := if f i < f b then i else b
    have ht₁₇ : (t 17).val = b'.val := by simpa (config := {decide := true}) [t,b'] using bv
    have ht₁₈ : (t 18).val = f b' := by simpa (config := {decide := true}) [t,b'] using sv
    obtain ⟨rest,out,rr,er,ho,bo,so⟩ := select_loop ctx t ht (by rw [ht₂]; exact i.isLt) b'
      ht₁₇ ht₁₈ (ht₂.symm ▸ best_next (i := i) best)
    refine ⟨_,out,Runs.whileStep guard (ru.seq (rv.seq rt)) rr,?_,ho,bo,so⟩
    change 1 + traceCost ((es ++ (fs ++ [tick w])) ++ rest) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    have hdec : z+1-(s 2).val = (z+1-(t 2).val)+1 := by dsimp [i] at ht₂; omega
    rw [hdec,Nat.add_mul,one_mul]
    change 1+(traceCost es + (traceCost fs + 1) + traceCost rest) ≤ _
    omega
  · have he : (s 2).val = z+1 := by omega
    have guard : ¬ s 2 < s 0 := fun h => hlt ((ctx.values s hr).1 ▸ Fin.lt_def.mp h)
    have hfirst : Cube.firstMinimum f = b := (Cube.firstMinimum_eq_iff f b).mpr
      ⟨fun j => (best.2 j (he.symm ▸ j.isLt)).1,fun j => (best.2 j (he.symm ▸ j.isLt)).2⟩
    exact ⟨_,s,Runs.whileDone guard,by change 1 ≤ _; omega, hr,hfirst.symm ▸ hb,hfirst.symm ▸ hs⟩
termination_by z+1-(s 2).val
decreasing_by
  change z+1-(t 2).val < z+1-(s 2).val
  dsimp only [i] at ht₂
  rw [ht₂]
  omega

/-- A genuine native traversal of all candidates returns the mathematical least
minimizer, using one call to the scoring fragment per label. -/
theorem select_run (ctx : SelectionTrial pub macros m candidate cost f Ready)
    (s : Bank w) (hr : Ready s) :
    ∃ es t, Runs pub macros (select candidate) s m es t m ∧
      traceCost es ≤ (z+1)*(cost+5)+4 ∧ Ready t ∧
      (t 17).val = (Cube.firstMinimum f).val ∧ (t 18).val = f (Cube.firstMinimum f) := by
  let u := Function.update s 2 (s 23)
  have ru : Runs pub macros (.copy 2 23) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu := ctx.write s hr 2 (by simp) (s 23)
  have hu₂ : (u 2).val = (0 : Fin (z+1)).val := by simpa [u] using (ctx.values s hr).2.2
  obtain ⟨es,v,rv,ev,hv,hf⟩ := ctx.run 0 u hu hu₂
  have hv₂ : (v 2).val = (0 : Fin (z+1)).val := (congrArg Fin.val (rv.keepsReg (ctx.keeps 2 (by simp)))).trans hu₂
  let a := saved v
  have ra := save_run (pub := pub) (macros := macros) (m := m) v
  have ha : Ready a := saved_ready ctx hv
  let t := Function.update a 2 (a 20)
  have rt : Runs pub macros (.copy 2 20) a m [tick w] t m := Runs.localStep m rfl rfl
  have ht : Ready t := ctx.write a ha 2 (by simp) _
  have ht₂ : (t 2).val = 1 := by simpa [t] using (ctx.values a ha).2.1
  have best : Best f (t 2).val 0 := by
    rw [ht₂]
    refine ⟨by simp,fun j hj => ?_⟩
    have hj₀ : j = 0 := Fin.ext (by simpa using (show j.val = 0 by omega))
    subst j
    exact ⟨le_rfl,fun _ => le_rfl⟩
  obtain ⟨rest,out,ro,er,ho,bo,so⟩ := select_loop ctx t ht (by omega) 0
    (by simpa (config := {decide := true}) [t,a,saved] using hv₂)
    (by simpa (config := {decide := true}) [t,a,saved] using hf) best
  refine ⟨_,out,ru.seq (rv.seq (ra.seq (rt.seq ro))),?_,ho,bo,so⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1 + (traceCost es + (2 + (1 + traceCost rest))) ≤ _
  rw [ht₂, Nat.add_sub_cancel] at er
  rw [Nat.add_mul,one_mul]
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISAProgram
section
/-! # Traversal and memory readback of the native cube-label program

Each cell first scans every label. It commits the winning trial's bin numerators,
stores the winning word at the cell's own address, and advances its ordinal.
Per-cell costs are summed over the remaining public ordinals, allowing the work
to depend on the individual incidence-list lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

def storeLabel : Code := .block [
  .binary .add 22 21 1, .store 22 17, .binary .add 1 1 20]

/-- Select the first minimum, commit its bin cache, and write the label to memory. -/
def step (candidate commit : Code) : Code :=
  .block [select candidate,.copy 2 17,commit,storeLabel]

/-- Iterate from the current cell ordinal in register 1 to the exclusive bound in 19. -/
def assign (candidate commit : Code) : Code := .whileLt 1 19 (step candidate commit)

/-- The surrounding cell traversal adds writes to the cell counter, address
scratch, cursor, and incumbents of the label selector. -/
theorem assign_keeps {a b : Code} {r : Reg} (ha : a.keeps r = true) (hb : b.keeps r = true)
    (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) (h₂₂ : r ≠ 22) :
    (assign a b).keeps r = true := by
  simp [assign,step,storeLabel,Code.block,Code.keeps,select_keeps ha h₂ h₁₇ h₁₈,hb,h₁,h₂,h₂₂]

/-- Deterministic trial and commit code give a deterministic cell traversal. -/
theorem assign_deterministic {a b : Code} (ha : a.deterministic = true)
    (hb : b.deterministic = true) : (assign a b).deterministic = true := by
  simp [assign,step,storeLabel,Code.block,Code.deterministic,select_deterministic ha,hb]

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Interface between the cell loop and the fitted scoring and cache fragments.
The two memory images describe the state before a cell and immediately after
committing its cache. Writing its selected label links the latter to the next cell. -/
structure AssignmentPass (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a b : Code) (cells base : ℕ) (trialCost commitCost : ℕ → ℕ) (f : ℕ → Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) (Image Committed : ℕ → Memory w → Prop) : Prop where
  /-- Fixed bound, unit increment and base address of the label array. -/
  values : ∀ s, Ready s → (s 19).val = cells ∧ (s 20).val = 1 ∧ (s 21).val = base
  /-- Scratch assignments of the outer loop preserve the static parameters. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 1 ∨ r = 2 ∨ r = 22 → ∀ v, Ready (Function.update s r v)
  /-- Each label store fits in the word-addressed array. -/
  room : ∀ c < cells, base+c < 2^w
  /-- Every trial at the current physical cache computes the corresponding score. -/
  trial : ∀ c < cells, ∀ m, Image c m →
    SelectionTrial pub macros m a (trialCost c) (f c) (fun s => Ready s ∧ (s 1).val = c)
  /-- The bin commit leaves the current ordinal and winning label in place. -/
  keeps : b.keeps 1 = true ∧ b.keeps 17 = true
  /-- Committing the winner updates the cache and preserves already assigned label words. -/
  commit : ∀ c < cells, ∀ s m, Ready s → (s 1).val = c → Image c m →
    (s 2).val = (Cube.firstMinimum (f c)).val →
    ∃ es t mt, Runs pub macros b s m es t mt ∧ traceCost es ≤ commitCost c ∧
      Ready t ∧ Committed c mt ∧ ∀ j < c, mt (base+j) = m (base+j)
  /-- The single label store produces the next mathematical prefix and cache image. -/
  advance : ∀ c < cells, ∀ m, Committed c m → ∀ v : Word w, v.val = (Cube.firstMinimum (f c)).val →
    Image (c+1) (Function.update m (base+c) v)

/-- Prefix of the public labels already realized at their true word addresses. -/
def Prefix (base : ℕ) (f : ℕ → Fin (z+1) → ℕ) (c : ℕ) (m : Memory w) : Prop :=
  ∀ j < c, (m (base+j)).val = (Cube.firstMinimum (f j)).val

private theorem append_prefix {m m' : Memory w} {c : ℕ} (h : Prefix base f c m)
    (old : ∀ j < c, m' (base+j) = m (base+j)) {v : Word w}
    (hv : v.val = (Cube.firstMinimum (f c)).val) :
    Prefix base f (c+1) (Function.update m' (base+c) v) := by
  intro j hj
  by_cases he : j = c
  · simpa [he] using hv
  · have hl : j < c := by omega
    rw [Function.update_of_ne (show base+j ≠ base+c by omega),old j hl]
    exact h j hl

private theorem store_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) :
    ∃ es t, Runs pub macros storeLabel s m es t (Function.update m (base+c) (s 17)) ∧
      traceCost es = 3 ∧ Ready t ∧ (t 1).val = c+1 := by
  let addr := s 21 + s 1
  let u := Function.update s 22 addr
  have rv : Runs pub macros (.binary .add 22 21 1) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu : Ready u := ctx.write _ hr 22 (by simp) _
  have huaddr : (u 22).val = base+c := by
    simp only [u,Function.update_self,addr,Fin.val_add,(ctx.values s hr).2.2,h₁,
      Nat.mod_eq_of_lt (ctx.room c hc)]
  have huword : u 17 = s 17 := Function.update_of_ne (by decide) ..
  have sw := Runs.store pub macros 22 17 u m
  rw [huaddr,huword] at sw
  let t := Function.update u 1 (u 1 + u 20)
  let m' := Function.update m (base+c) (s 17)
  have inc : Runs pub macros (.binary .add 1 1 20) u m' [tick w] t m' := Runs.localStep m' rfl rfl
  have hu₁ : (u 1).val = c := by simpa (config := {decide := true}) [u] using h₁
  have fit : cells < 2^w := (ctx.values s hr).1 ▸ (s 19).isLt
  refine ⟨_,t,rv.seq (sw.seq inc),rfl,ctx.write _ hu 1 (by simp) _,?_⟩
  simp only [t,Function.update_self,Fin.val_add,hu₁,(ctx.values u hu).2.1,
    Nat.mod_eq_of_lt (show c+1 < 2^w by omega)]

/-- Tick allowance of one cell, including its loop guard. Only the incidence
costs for the current cell enter this expression. -/
def cellTicks (z : ℕ) (trialCost commitCost : ℕ → ℕ) (c : ℕ) : ℕ :=
  (z+1)*(trialCost c+5)+4 + commitCost c + 5

/-- One cell's native trace establishes the next cache image and the extended
prefix of least-minimum labels. The allowance includes its enclosing loop guard. -/
theorem step_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (step a b) s m es t mt ∧
      1+traceCost es ≤ cellTicks z trialCost commitCost c ∧ Ready t ∧
      (t 1).val = c+1 ∧ Image (c+1) mt ∧ Prefix base f (c+1) mt := by
  obtain ⟨es,u,sel,et,⟨hu,hu₁⟩,hwin,_⟩ := select_run (ctx.trial c hc m image) s ⟨hr,h₁⟩
  let v := Function.update u 2 (u 17)
  have copy : Runs pub macros (.copy 2 17) u m [tick w] v m := Runs.localStep m rfl rfl
  have hv := ctx.write u hu 2 (by simp) (u 17)
  have hv₁ : (v 1).val = c := by simpa (config := {decide := true}) [v] using hu₁
  have hv₂ : (v 2).val = (Cube.firstMinimum (f c)).val := by simpa [v] using hwin
  obtain ⟨fs,p,mp,com,ft,hp,im',old⟩ := ctx.commit c hc v m hv hv₁ image hv₂
  have hp₁ := (congrArg Fin.val (com.keepsReg ctx.keeps.1)).trans hv₁
  have hp₁₇ : (p 17).val = (Cube.firstMinimum (f c)).val := by
    rw [com.keepsReg ctx.keeps.2]
    simpa (config := {decide := true}) [v] using hwin
  obtain ⟨gs,t,st,gt,ht,ht₁⟩ := store_run ctx hc p mp hp hp₁
  refine ⟨_,t,_,sel.seq (copy.seq (com.seq st)),?_,ht,ht₁,ctx.advance c hc mp im' _ hp₁₇,
    append_prefix pre old hp₁₇⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1+(traceCost es + (1+(traceCost fs + traceCost gs))) ≤ _
  unfold cellTicks
  omega

/-- The outer program returns after the last cell. Readback at each address is
exactly the first minimizing label for that stage's score, with the final cache
image present in the same memory. Its total work is the sum of the actual
per-cell allowances and the terminating guard. -/
theorem assign_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c ≤ cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (assign a b) s m es t mt ∧
      traceCost es ≤ (∑ j ∈ Finset.Ico c cells, cellTicks z trialCost commitCost j)+1 ∧
      Ready t ∧ (t 1).val = cells ∧ Image cells mt ∧ Prefix base f cells mt := by
  by_cases live : c < cells
  · have guard : s 1 < s 19 := Fin.lt_def.mpr (by simpa only [h₁,(ctx.values s hr).1] using live)
    obtain ⟨es,u,mu,one,et,hu,hu₁,im',pre'⟩ := step_run ctx live s m hr h₁ image pre
    obtain ⟨fs,t,mt,rest,ft,ht,ht₁,im'',pre''⟩ := assign_run ctx live u mu hu hu₁ im' pre'
    refine ⟨_,t,mt,Runs.whileStep guard one rest,?_,ht,ht₁,im'',pre''⟩
    change 1+traceCost (es++fs) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,Finset.sum_eq_sum_Ico_succ_bot live]
    change 1+(traceCost es + traceCost fs) ≤ _
    change traceCost fs ≤ (∑ j ∈ Finset.Ico (c+1) cells, cellTicks z trialCost commitCost j)+1 at ft
    omega
  · obtain rfl : c = cells := by omega
    have guard : ¬ s 1 < s 19 := by simp only [Fin.lt_def,h₁,(ctx.values s hr).1,lt_self_iff_false,not_false_eq_true]
    exact ⟨_,s,m,Runs.whileDone guard,by simp; rfl,hr,h₁,image,pre⟩
termination_by cells-c

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISATicks
section
/-! # Closed sparse tick count for the public label pass

All terms involving the number of cable descriptors add over the incidence
lists. The remaining terms are charged once per cell or once for setup.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Finset

/-- Allowance for scoring one candidate on the cache and its incident lists. -/
def scoreTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+3

/-- Allowance for committing the least minimizing candidate on the same bins. -/
def commitTicks (Z degree : ℕ) := (Z^2+Z)*(24*degree+18)+2

/-- The fitted scoring and commit allowances in one complete iteration, including
its loop guard. The dependence on the number of incident descriptors is linear. -/
theorem cellTicks_exact (z c : ℕ) (degree : ℕ → ℕ) :
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c =
      let Z := z+1
      let G := Z^2+Z
      24*(Z+1)*G*degree c + (18*(Z+1)*G+8*Z+11) := by
  dsimp [cellTicks,scoreTicks,commitTicks]
  ring

/-- Complete allowance for the setup, ordinal loop, and terminating guard. -/
def assignmentTicks (setupSlots z cells : ℕ) (degree : ℕ → ℕ) : ℕ :=
  setupSlots + ((∑ c ∈ Ico 0 cells,
    cellTicks z (fun i => scoreTicks (z+1) (degree i)) (fun i => commitTicks (z+1) (degree i)) c)+1)

/-- The loop's allowance is an explicit affine function of the number of cells
and the total number of incidences, with no maximal-degree replacement. -/
theorem assignmentTicks_exact (setupSlots z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree =
      let Z := z+1
      let G := Z^2+Z
      setupSlots+1 + 24*(Z+1)*G*(∑ c ∈ range cells, degree c) +
        (18*(Z+1)*G+8*Z+11)*cells := by
  simp only [assignmentTicks,cellTicks_exact,Nat.Ico_zero_eq_range,sum_add_distrib,
    ← mul_sum, sum_const,card_range,smul_eq_mul]
  ring

private theorem coefficients (Z : ℕ) :
    24*(Z+1)*(Z^2+Z) ≤ 200*(Z+1)^3 ∧ 18*(Z+1)*(Z^2+Z)+8*Z+11 ≤ 200*(Z+1)^3 := by
  constructor <;> nlinarith only [Nat.zero_le (Z^3), Nat.zero_le (Z^2), Nat.zero_le Z]

/-- A fixed setup of fewer than 200 slots and the sparse public scan together
fit a cubic alphabet factor times one plus the cell and incidence counts. -/
theorem assignmentTicks_le {setupSlots : ℕ} (hs : setupSlots < 200) (z cells : ℕ) (degree : ℕ → ℕ) :
    assignmentTicks setupSlots z cells degree ≤
      200*(1+cells+(∑ c ∈ range cells, degree c))*((z+1)+1)^3 := by
  rw [assignmentTicks_exact]
  let Z := z+1
  let D := ∑ c ∈ range cells, degree c
  have hz : 1 ≤ (Z+1)^3 := Nat.one_le_pow _ _ (by omega)
  have hsetup : setupSlots+1 ≤ 200*(Z+1)^3 := Nat.le_trans hs (Nat.le_mul_of_pos_right _ hz)
  obtain ⟨hd,hc⟩ := coefficients Z
  calc
    _ ≤ 200*(Z+1)^3 + 200*(Z+1)^3*D + 200*(Z+1)^3*cells :=
      Nat.add_le_add (Nat.add_le_add hsetup (Nat.mul_le_mul_right _ hd)) (Nat.mul_le_mul_right _ hc)
    _ = _ := by dsimp [Z,D]; ring

/-- The same complete program fits the manuscript's previously established
asymptotic clock when all degrees are bounded by the indicated sparse cap. -/
theorem assignmentTicks_le_scanEnvelope {setupSlots : ℕ} (hs : setupSlots < 200) (z cells cap : ℕ)
    (degree : ℕ → ℕ) (bounded : ∀ c < cells, degree c ≤ cap) :
    assignmentTicks setupSlots z cells degree ≤ Cube.MeanChoice.scanEnvelope 200 cells cap (z+1) := by
  have total : (∑ c ∈ range cells, degree c) ≤ cells*cap := by
    calc
      _ ≤ ∑ _c ∈ range cells, cap := sum_le_sum fun c hc => bounded c (mem_range.mp hc)
      _ = _ := by simp
  apply (assignmentTicks_le hs z cells degree).trans
  unfold Cube.MeanChoice.scanEnvelope
  have rows : 1+cells+(∑ c ∈ range cells, degree c) ≤ (cells+1)*(cap+1) := by
    rw [Nat.add_mul,Nat.mul_add,one_mul]
    omega
  calc
    _ ≤ 200*((cells+1)*(cap+1))*((z+1)+1)^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ rows) (Nat.pow_le_pow_right (by omega) (by decide))
    _ = _ := by ring

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPaddingPublic
section
/-! # Public label selection for a packed network

The rational balancing scan runs on the actual oriented crossing edges and
incoming data descriptors. Its numeric labels are decoded into base-`d`
coordinates. The two bounds of Lemma 8.2 then hold for these product labels,
so the rounded block capacity embeds every actual crossing bit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Volume, incidence, and variance bounds on the live crossing and incoming
bits. The bound `M` is on bit incidence at a cell, while the algorithm itself
operates on cable and data descriptors. -/
structure PackedLabelBudget (W : ℝ) (M Z : ℕ) : Prop where
  /-- Total live crossing width is at most twice the volume budget. -/
  cableVolume : (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W
  /-- Total incoming bit volume is at most the volume budget. -/
  dataVolume : (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W
  /-- Live bits incident at either end of a given cell. -/
  cableIncidence : ∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
    c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M
  /-- Incoming bits delivered to a given cell. -/
  dataIncidence : ∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M
  /-- The sum of variance bounds is within the squared slack in Lemma 8.2. -/
  variance : (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2

omit [Fintype Cell] in
open Filter in
/-- At the paper's alphabet and cell scales the variance inequality follows
uniformly from the volume lower bound and incidence cap. The threshold is
chosen before the packed network, its partition, and its incoming descriptors. -/
theorem eventually_packedLabelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ (W : ℝ) (M : ℕ), (k : ℝ)^(1-ξ)/2 ≤ W → (M : ℝ) ≤ (k : ℝ)^(1/4 : ℝ) →
      ∀ (N : Network D P bits) (cell : N.Site → Cell) (recv : A → Cell) (dataWidth : A → ℕ),
        (Fintype.card (LiveBit N cell) : ℝ) ≤ 2*W → (Fintype.card (Balancing.Bits dataWidth) : ℝ) ≤ W →
        (∀ c : Cell, (univ.filter (fun b : LiveBit N cell =>
          c ∈ ({crossSrc N cell b.1, crossDst N cell b.1} : Finset Cell))).card ≤ M) →
        (∀ c : Cell, (univ.filter (fun b : Balancing.Bits dataWidth => c = recv b.1)).card ≤ M) →
        PackedLabelBudget N cell recv dataWidth W M (labelCount α a k) := by
  filter_upwards [eventually_balancing_slack hα a hgap] with k hk
  intro W M hW hM N cell recv dataWidth hvol hdata hc ha
  exact ⟨hvol, hdata, hc, ha, hk W M hW (Nat.cast_nonneg _) hM⟩

/-- Decode a label code into its base-`d` digits. -/
def decodeProduct (n d : ℕ) (hd : 0 < d) : Fin (d^(n+1)-1+1) ≃ Label (n+1) d :=
  (finCongr (by have := pow_pos hd (n+1); omega)).trans finFunctionFinEquiv.symm

variable [DecidableEq A] [DecidableEq N.Edge]

/-- The integer cell codes output by the public rational label scan. -/
def packedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  let bins := Balancing.labelBins (z := z) (crossSrc N cell) (crossDst N cell) recv
    (crossWidth N cell) dataWidth
  Balancing.publicLabels bins (fun j => Balancing.index (bins j)) cs ∅ (fun _ => 0)
    (Balancing.initialMoments bins ∅ (fun _ => 0))

/-- The product labels used to allocate packet intervals for this network. -/
def publicPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ packedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- On the real packed network the public product labels simultaneously balance
every ordered cable bin and every incoming data bin. -/
theorem publicPackedLoads (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have hnum := h.variance
  change (Z : ℝ)^2 * (4*W*M) + Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at hnum
  rw [← hzR] at hnum
  obtain ⟨hc,ha⟩ := Balancing.public_labels_balanced (z := z) (crossSrc N cell) (crossDst N cell)
    recv (crossWidth N cell) dataWidth cs hcs W M (fun e => e.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence hnum
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (packedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    publicPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, packedCodes, z, Z] using hx

/-- The actual crossing bits embed into the rounded common block capacity using
the deterministically selected labels. -/
noncomputable def publicPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (publicPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (publicPackedLoads N cell recv dataWidth
      cs hcs n d hd h).1

/-- A real crossing bit is placed in the bin of its two public labels, at its
within-edge ordinal after the widths of preceding edges in the same bin. -/
theorem publicPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d) {bc : ℕ} (hb : 0 < bc)
    {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let s := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalPublicContraction
section
/-! # Publicly selected layouts and physical path tallies

The layout uses the actual conditional-moment cell-label scan and cable-order
offsets, at the rounded common capacity. A single fixed table is used in every
packet and every profile; the resulting path sum preserves formal parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d m b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {A : Type} [Fintype A] [DecidableEq A]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]

/-- For a real packed network satisfying Lemma 8.2's numerical hypotheses,
the public wire intervals, cell labels and selected coordinate give the
team-owned path expansion with no free choice of an embedding or a label.
The tag addresses may identify equal table entries, while the counts preserve
every selected position with its prescribed address. -/
theorem public_value_eq_tallied_paths (N : Network D P bits) (cell : N.Site → Cell) [DecidableEq N.Edge]
    (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (hcs : cs.toFinset = Finset.univ) (hd : 0 < d) (hb : 0 < h*b)
    {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (tags : N.Tables (Entry Param Gadget)) (x : Ports bits)
    (pos : TableEntry n b h K s → Gadget) (values : Gadget → E) (valid : ValidTables (values ∘ pos))
    (words : PowerWords Team Param Gadget B N tags) (team : Fin d → Team) :
    let slot := publicPackedEmbedding N cell recv dataWidth ord cs hcs n d hd hb budget
    let label := publicPackedLabel N cell recv dataWidth cs n d hd
    let record := pathTag N cell slot tags x (fun _ => pos)
    let tally := pathTally slot tags x (fun _ => pos) words label team
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => record a ≠ 0), monomial (tally a).exponents ((tally a).coefficient values) := by
  intro slot label record tally
  exact value_eq_enumerated_tallies slot tags x (fun _ => pos) words label team values (fun _ => valid)
    inferInstance inferInstance

/-- All fields admit fixed physical cube tables at arbitrarily large block
widths, with the actual least-minimizing declaration satisfying (8.1) for
every selector path and every positive product alphabet. -/
theorem exists_physical_tables (E : Type*) [Field E] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h*b ∧ 0 < h*b ∧ 1 ≤ K ∧
      ∃ table : TableEntry n b h K s → E, ValidTables table ∧
        ∀ d blocks : ℕ, 0 < d → ∀ select : Packet n d blocks → Selector n K h,
          (cutWidth b s select (chosen b s select) : ℝ) +
            ∑ _p : Packet n d blocks,
              (VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤
            padded n d blocks (h*b) * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨b, h, K, s, hB, hb, hK, hid, hbudget⟩ := exists_identity_with_chosen_budget E n B η hη
  obtain ⟨table, htable⟩ := exists_validTables_iff.mpr hid
  exact ⟨b, h, K, s, hB, hb, hK, table, htable, hbudget⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeMeanPacked
section
/-! # Packing the crossing bits with the incident-row label chooser

The algorithm visits every cell once in a prescribed order. Its choices balance the
live cable widths and incoming data simultaneously, and therefore determine an injection
of the live bits into the common packet capacity in Section 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset

variable {D m : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Integer labels selected using the two sets of actual bits. -/
noncomputable def meanPackedCodes (cs : List Cell) (z : ℕ) : Cell → Fin (z+1) :=
  MeanChoice.follow (MeanChoice.loads (fun b : LiveBit N cell => crossSrc N cell b.1)
    (fun b : LiveBit N cell => crossDst N cell b.1) (fun b : Balancing.Bits dataWidth => recv b.1))
    cs ∅ (fun _ => 0)

/-- Product labels decoded from the chosen numeric codes. -/
noncomputable def meanPackedLabel (cs : List Cell) (n d : ℕ) (hd : 0 < d) : Cell → Label (n+1) d :=
  decodeProduct n d hd ∘ meanPackedCodes N cell recv dataWidth cs (d^(n+1)-1)

/-- The incident-row chooser satisfies both capacity inequalities on the packed network. -/
theorem meanPackedLoads (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ)
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u)
      label ≤ 4*W/(d^(n+1) : ℕ) := by
  let Z := d^(n+1)
  let z := Z-1
  have hZ : 0 < Z := pow_pos hd _
  have hz : z+1 = Z := by dsimp only [z]; omega
  have hzR : (z : ℝ)+1 = Z := by exact_mod_cast hz
  have slack := h.variance
  change (Z : ℝ)^2*(4*W*M)+Z*(W*M) ≤ (W/(Z : ℝ)^2)^2 at slack
  rw [← hzR] at slack
  obtain ⟨hc,ha⟩ := MeanChoice.balanced (z := z)
    (fun b : LiveBit N cell => crossSrc N cell b.1) (fun b : LiveBit N cell => crossDst N cell b.1)
    (fun b : Balancing.Bits dataWidth => recv b.1) cs nodup cover W M (fun b => b.1.property)
    h.cableVolume h.dataVolume h.cableIncidence h.dataIncidence slack
  rw [hzR] at hc ha
  refine ⟨balanced_decode (decodeProduct n d hd) (crossSrc N cell) (crossDst N cell)
    (crossWidth N cell) (meanPackedCodes N cell recv dataWidth cs z) (fun e => e.property) _ hc, ?_⟩
  intro u
  have hx := ha ((decodeProduct n d hd).symm u)
  simpa only [Balancing.load, Balancing.datum, Balancing.hit, mem_singleton, forall_eq,
    meanPackedLabel, Function.comp_apply, ← Equiv.eq_symm_apply, meanPackedCodes, z, Z] using hx

/-- The physical crossing-bit embedding obtained by the incident-row chooser. -/
noncomputable def meanPackedEmbedding (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    LiveBit N cell ↪ Slot n d (blocksFor W bc (d^(n+1))) bc :=
  balancedPackedEmbedding N cell ord (meanPackedLabel N cell recv dataWidth cs n d hd)
    ((Nat.cast_nonneg _).trans h.dataVolume) hb (pow_pos hd _) (meanPackedLoads N cell recv dataWidth
      cs nodup cover n d hd h).1

/-- Exact bin and offset after labeling. This applies also to an edge whose endpoint labels agree. -/
theorem meanPackedEmbedding_address (ord : N.CrossingEdge cell ≃ Fin m)
    (cs : List Cell) (nodup : cs.Nodup) (cover : cs.toFinset = univ) (n d : ℕ) (hd : 0 < d)
    {bc : ℕ} (hb : 0 < bc) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1)))
    (e : N.CrossingEdge cell) (j : Fin (N.width e.val)) :
    let label := meanPackedLabel N cell recv dataWidth cs n d hd
    let s := meanPackedEmbedding N cell recv dataWidth ord cs nodup cover n d hd hb h ⟨e,j⟩
    s.1 = (label (crossSrc N cell e), label (crossDst N cell e)) ∧
      s.2.val = intervalStart (cablePair ord (crossSrc N cell) (crossDst N cell) label)
        (crossWidth N cell ∘ ord.symm) (ord e) + j.val := by
  exact packedSlot_address N cell ord _ _ _ _ e j

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeCommonVolume
section
/-! # One physical packet reservation for every terminal history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Finset Filter TeamScales

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
    {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
    {recv : A → Cell} {dataWidth : A → ℕ} {M Z : ℕ}

/-- Once the balancing inequality holds at a positive volume, it also holds
at a larger volume. Incidence at each actual cell stays bounded by the same M. -/
theorem PackedLabelBudget.enlarge {W X : ℝ} (budget : PackedLabelBudget N cell recv dataWidth W M Z)
    (positive : 0 < W) (room : W ≤ X) : PackedLabelBudget N cell recv dataWidth X M Z := by
  let t := X/W
  have ht : 1 ≤ t := (one_le_div positive).mpr room
  have nonneg : 0 ≤ t := zero_le_one.trans ht
  have eq : t*W = X := div_mul_cancel₀ X positive.ne'
  refine ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans room,
    budget.cableIncidence,budget.dataIncidence,?_⟩
  calc
    _ = t*((Z:ℝ)^2*(4*W*M) + Z*(W*M)) := by rw [← eq]; ring
    _ ≤ t*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_left budget.variance nonneg
    _ ≤ t^2*(W/(Z:ℝ)^2)^2 := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg nonneg (sub_nonneg.mpr ht)]) (sq_nonneg _)
    _ = _ := by rw [← eq,mul_div_assoc,mul_pow]

/-- A common threshold gives the same reservation to every network and every
history at a fixed processor length. The genuine volume and incidence bounds
can come from a smaller initial budget, including an empty network. -/
theorem eventually_common_label_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (gap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r R : ℕ), 1 ≤ r → 1 ≤ R →
      let X := (R*exterior ξ r n : ℕ)
      ∀ {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [DecidableEq Cell]
        {A : Type*} [Fintype A] {N : Network D P bits} {cell : N.Site → Cell}
        {recv : A → Cell} {width : A → ℕ} {M : ℕ} {W : ℝ},
        PackedLabelBudget N cell recv width W M (labelCount α a n) →
        W ≤ X → (M:ℝ) ≤ (n:ℝ)^(1/4:ℝ) →
        PackedLabelBudget N cell recv width X M (labelCount α a n) := by
  have pos : 0 < 1-ξ := (by positivity : 0 < 24*α*a+1/4).trans gap
  filter_upwards [eventually_balancing_slack hα a gap,eventually_exterior_volume_lower pos] with n slack volume
  intro r R hr hR X D P bits Cell eqCell A finiteA N cell recv width M W budget small incidence
  have lower : (n:ℝ)^(1-ξ)/2 ≤ X := by simpa only [X,Nat.mul_comm R] using volume r R hr hR
  exact ⟨budget.cableVolume.trans (by gcongr),budget.dataVolume.trans small,budget.cableIncidence,
    budget.dataIncidence,slack X M lower (Nat.cast_nonneg _) incidence⟩

end Cube.Physical

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFixedCube
section
/-! # A prime-field cube selected before any possible small border circuit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cube Cube.Physical VPVNP MvPolynomial

/-- The one fixed cube used in every length of the stretch argument. Its table
positions, packet widths, selection cost and budget for every product alphabet
are all chosen over the original prime field. -/
structure FixedCube (K : Type*) [Field K] where
  /-- Logarithm of the fixed cube dimension. -/
  power : ℕ
  /-- Predecessor of the cube dimension, used to index its antipodal pairs. -/
  pred : ℕ
  dimension : pred+1 = 2^power
  /-- Selector fraction allowed in the physical cut budget. -/
  tolerance : ℝ
  positive : 0 < tolerance
  scale : 100*(2*((2 : ℝ)^power)^(-1/2 : ℝ)+tolerance) < 1/10^6
  /-- Number of target bits per wire in one copy. -/
  b : ℕ
  /-- Number of selected profiles per block. -/
  h : ℕ
  /-- Multiplicity of the ordinary tensor sum. -/
  copies : ℕ
  /-- Width assigned to one selected oriented edge. -/
  width : ℕ
  block_pos : 0 < h*b
  copies_pos : 1 ≤ copies
  /-- Scalar at each local matrix position of the fixed cube. -/
  table : TableEntry pred b h copies width → K
  valid : ValidTables table
  cost : ∀ d blocks : ℕ, 0 < d → ∀ select : Packet pred d blocks → Selector pred copies h,
    (cutWidth b width select (chosen b width select) : ℝ) +
      ∑ _p : Packet pred d blocks, (MotifWidths.selectorBits copies (Fintype.card (Edge (pred+1))) h : ℝ) ≤
      padded pred d blocks (h*b) * (2/Real.sqrt (pred+1) + (pred+1)/d + tolerance)

/-- The cube can be selected at any prescribed minimum width. -/
theorem exists_fixedCube (K : Type*) [Field K] (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b := by
  obtain ⟨power,η,hη,hscale⟩ := TeamScales.exists_cube_dimension
  let pred := 2^power-1
  have hd : pred+1 = 2^power := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨b,h,copies,width,hmin,hpos,hcopies,table,valid,cost⟩ :=
    exists_physical_tables K pred minimum η hη
  exact ⟨⟨power,pred,hd,η,hη,hscale,b,h,copies,width,hpos,hcopies,table,valid,cost⟩,hmin⟩

/-- Scalar extension to the field containing the fixed shortening preserves the
same tuple of actual cube matrices. -/
theorem FixedCube.extend_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F) :
    ValidTables (f ∘ cube.table) := by
  apply cube.valid.specialize
  intro z hz
  have h := congrArg f hz
  rw [map_zero] at h
  have hf : f.comp (Int.castRingHom K) = Int.castRingHom F := Subsingleton.elim _ _
  simpa only [map_eval₂Hom, hf, Function.comp_def] using h

/-- In the finite branch field both the fixed shortening and every actual cube
entry have the jointly specialized values, independently of the later layout. -/
theorem FixedCube.chart_valid {K F : Type*} [Field K] [Field F] (cube : FixedCube K) (f : K →+* F)
    {D m q k s : ℕ} {G : Crossing.PaidIdentity F D m}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G (f ∘ cube.table) q k s ord} (chart : AdvisedBranch R) :
    ValidTables (fun i => algebraMap R.E₀ chart.E (R.entry (Sum.inr i))) :=
  chart.cube_tables (cube.extend_valid f)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMSteps
section
/-!
# Executing one row of the residue interpreter

Symbolic execution of straight-line assembly computes the exact register bank,
memory, and chronological probe trace. It uses the native `Runs` relation,
including the identity of a binary guess and the old word observed by a store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Result of one straight-line assembly fragment on a specified branch. -/
structure Effect (w : ℕ) where
  /-- Register bank at the next program counter. -/
  bank : Bank w
  /-- Shared memory at the next program counter. -/
  mem : Memory w
  /-- Ordinary and choice instructions in chronological order. -/
  trace : List (TeamRAM.Event w)

/-- Instructions used inside the three finite straight-line fragments. -/
def straight : Code → Bool
  | .constant .. | .copy .. | .load .. | .store .. | .nop => true
  | .binary op .. => !(op == .div || op == .mod)
  | .seq a b | .choose a b => straight a && straight b
  | _ => false

/-- Symbolic native execution of straight-line code, at a specified Boolean
branch. For a compound containing multiple guesses it chooses this bit at
each of them. The interpreter uses this only for fragments with at most one. -/
def effect {w : ℕ} (b : Bool) (s : Bank w) (m : Memory w) : Code → Effect w
  | .nop => ⟨s, m, [tick w]⟩
  | .constant d v => ⟨Function.update s d (Fin.ofNat _ v.val), m, [tick w]⟩
  | .copy d x => ⟨Function.update s d (s x), m, [tick w]⟩
  | .binary op d x y => ⟨Function.update s d (op.eval (s x) (s y)), m, [tick w]⟩
  | .load d a => ⟨Function.update s d (m (s a).val), m,
    [⟨.ordinary (some ((s a).val, none)), [m (s a).val], [], .plus⟩]⟩
  | .store a x => ⟨s, Function.update m (s a).val (s x),
    [⟨.ordinary (some ((s a).val, some (s x))), [m (s a).val], [], .plus⟩]⟩
  | .seq a c =>
    let e := effect b s m a
    let f := effect b e.bank e.mem c
    { f with trace := e.trace ++ f.trace }
  | .choose a c =>
    let e := if b then effect b s m a else effect b s m c
    { e with trace := choiceTick w b :: e.trace }
  | _ => ⟨s,m,[]⟩

/-- Every supported symbolic execution is an execution of the actual
structured ISA, with exactly the same events and final registers. -/
theorem effect_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) (c : Code) (hc : straight c = true) :
    let e := effect b s m c
    Runs pub macros c s m e.trace e.bank e.mem := by
  induction c generalizing s m with
  | nop | constant | copy => exact Runs.localStep _ rfl rfl
  | binary op d x y =>
    exact Runs.localStep _ rfl (by
      cases op <;> simp [straight] at hc <;> rfl)
  | load d a => exact Runs.load _ _ d a _ _
  | store a x => exact Runs.store _ _ a x _ _
  | seq a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    exact .seq (iha _ _ hh.1) (ihc _ _ hh.2)
  | choose a c iha ihc =>
    have hh : straight a = true ∧ straight c = true := by simpa [straight] using hc
    cases b with
    | false => exact .choose false (ihc _ _ hh.2)
    | true => exact .choose true (iha _ _ hh.1)
  | _ => contradiction

/-- Correctness of straight-line setup for the residue reader. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m setup
    Runs pub macros setup s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m setup (by decide)

/-- Correctness of the nondeterministic single-bit store. -/
theorem guessBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (b : Bool) (s : Bank w) (m : Memory w) :
    let e := effect b s m guessBody
    Runs pub macros guessBody s m e.trace e.bank e.mem :=
  effect_runs pub macros b s m guessBody (by decide)

/-- Correctness of the two indirect loads, two word operations and gate store. -/
theorem gateBody_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let e := effect false s m gateBody
    Runs pub macros gateBody s m e.trace e.bank e.mem :=
  effect_runs pub macros false s m gateBody (by decide)

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.B0233x0
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMFrame
section
/-! # Register and memory effects of the fixed residue-reader loop bodies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- All recorded signs are positive, with exactly the given sequence of
binary choices and the given number of ticks. -/
def TraceOK (es : List (TeamRAM.Event w)) (bits : List Bool) (ticks : ℕ) : Prop :=
  es.length = ticks ∧ es.flatMap TeamRAM.Event.choices = bits ∧ ∀ e ∈ es, e.sign = .plus

/-- Combining two fragments concatenates choices and adds ticks. -/
theorem TraceOK.append {es fs : List (TeamRAM.Event w)} {bs cs : List Bool} {k l : ℕ}
    (h : TraceOK es bs k) (j : TraceOK fs cs l) : TraceOK (es ++ fs) (bs ++ cs) (k+l) := by
  rcases h with ⟨he,hb,hs⟩
  rcases j with ⟨je,jb,js⟩
  exact ⟨by simp [he,je], by simp [hb,jb], fun e h => (List.mem_append.mp h).elim (hs e) (js e)⟩

/-- An ordinary branch test contributes one tick and no guess. -/
theorem TraceOK.cons_tick {es : List (TeamRAM.Event w)} {bs : List Bool} {k : ℕ}
    (h : TraceOK es bs k) : TraceOK (tick w :: es) bs (k+1) := by
  rcases h with ⟨he,hb,hs⟩
  exact ⟨by simp [he], by simp [tick, hb], by simp [tick]; exact hs⟩

/-- Embed a natural address or counter into the current machine width. -/
def word (w n : ℕ) : Word w := Fin.ofNat _ n

@[simp] theorem word_zero (w : ℕ) : word w 0 = 0 := rfl

@[simp] theorem word_one (w : ℕ) : word w 1 = 1 := rfl

@[simp] theorem word_two (w : ℕ) : word w 2 = 2 := rfl

@[simp] theorem word_add (w i j : ℕ) : word w (i+j) = word w i + word w j := Fin.ext (Nat.add_mod ..)

theorem word_val (w n : ℕ) (h : n < 2^w) : (word w n).val = n := Nat.mod_eq_of_lt h

/-- The six externally supplied registers of the reader. -/
structure Frame where
  /-- Number of Boolean gates. -/
  gates : ℕ
  /-- Number of private binary guesses. -/
  guesses : ℕ
  /-- Address of the first three-word gate record. -/
  advice : ℕ
  /-- Address of the constant zero, at the start of the valuation bank. -/
  base : ℕ
  /-- Absolute address selected as output. -/
  output : ℕ
  /-- Number of query bits before the private guesses. -/
  query : ℕ

/-- The input frame is installed in the agreed register bank. -/
def Frame.loaded (d : Frame) (s : Bank w) : Prop :=
  s 32 = word w d.gates ∧ s 33 = word w d.guesses ∧ s 34 = word w d.advice ∧ s 35 = word w d.base ∧ s 36 = word w d.output ∧
    s 37 = word w d.query

/-- The invariant common to both loops: operand registers and scratch constants. -/
def Frame.stable (d : Frame) (s : Bank w) : Prop := d.loaded s ∧ s 38 = 1 ∧ s 39 = 0

/-- The valuation bank precedes the advice bank, and the end sentinel for the
last three-word record fits in a word. -/
def Frame.fits (d : Frame) (w : ℕ) : Prop :=
  gateBase d.base d.query d.guesses + d.gates ≤ d.advice ∧ d.advice + 3 * d.gates < 2^w

/-- The six setup instructions put the first guess address and the zero
counter into their live registers. -/
theorem setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s) :
    let e := effect false s m setup
    d.stable e.bank ∧ e.bank 40 = word w (d.base + 2 + d.query) ∧ e.bank 41 = 0 ∧
      e.mem = m ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  simp [setup, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, h₀,h₁,h₂,h₃,h₄,h₅]; rfl

/-- Guess body writes one raw bit at the current cursor and increments both
counters. Its branch takes five ticks for either bit value. -/
theorem guess_effect (d : Frame) (s : Bank w) (m : Memory w) (b : Bool) (hs : d.stable s)
    (cursor i : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hfit : cursor < 2^w) :
    let e := effect b s m guessBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.mem = Function.update m cursor (wordBit w b) ∧ TraceOK e.trace [b] 5 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  cases b <;>
    simp [guessBody, Code.block, effect, Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
      TraceOK, tick, choiceTick, wordBit, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi, word_val _ _ hfit]; rfl

/-- The three actual shared words at a gate's instruction pointer. -/
def Row.atAddress (r : Row) (m : Memory w) (ip : ℕ) : Prop :=
  m ip = word w r.left ∧ m (ip + 1) = word w r.right ∧ m (ip + 2) = wordBit w r.invert

/-- Word-level implementation of a row using its three advised operands and
the two indirectly addressed values. -/
theorem gate_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (cursor i ip : ℕ) (hc : s 40 = word w cursor) (hi : s 41 = word w i) (hp : s 42 = word w ip)
    (r : Row) (hr : r.atAddress m ip) (hl : r.left < 2^w) (hright : r.right < 2^w)
    (hfit : cursor < 2^w) (hip : ip + 2 < 2^w) :
    let e := effect false s m gateBody
    d.stable e.bank ∧ e.bank 40 = word w (cursor + 1) ∧ e.bank 41 = word w (i + 1) ∧
      e.bank 42 = word w (ip + 3) ∧ e.mem = Function.update m cursor (r.value m) ∧
      TraceOK e.trace [] 13 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩, h₆, h₇⟩
  rcases hr with ⟨hr₀,hr₁,hr₂⟩
  have ip₀ : ip < 2^w := by omega
  have ip₁ : ip+1 < 2^w := by omega
  have hstep (j : ℕ) : word w j + 1 = word w (j+1) := (word_add w j 1).symm
  simp only [gateBody, Code.block, effect]
  simp [Frame.stable, Frame.loaded, Function.update, BinaryOp.eval,
    TraceOK, tick, Row.value, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,hi,hp,
    hstep, -word_add, word_val _ _ hfit, word_val _ _ hip, word_val _ _ ip₀, word_val _ _ ip₁,
    word_val _ _ hl, word_val _ _ hright, hr₀,hr₁,hr₂, Nat.add_assoc]

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalResidueRAMScan
section
/-!
# Sequential scans of binary choices and shared gate records

The first scan consumes exactly one branch per private input bit. The second
scan is deterministic. Neither scans the exponential set of possible grid
points or uses a full pin as an address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA
variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- One complete structured execution with prescribed positive weight, binary
choices, clock and final memory. -/
def Exact (c : Code) (s : Bank w) (m : Memory w) (bs : List Bool) (k : ℕ)
    (z : Bank w) (mz : Memory w) : Prop :=
  ∃ es, Runs pub macros c s m es z mz ∧ TraceOK es bs k

variable {pub macros}

/-- Concatenation of positive-weight executions. -/
theorem Exact.seq {c d : Code} {s t z : Bank w} {m mt mz : Memory w} {bs cs : List Bool}
    {a b : ℕ} (h : Exact pub macros c s m bs a t mt)
    (j : Exact pub macros d t mt cs b z mz) :
    Exact pub macros (.seq c d) s m (bs++cs) (a+b) z mz := by
  obtain ⟨es,he,ke⟩ := h
  obtain ⟨fs,hf,kf⟩ := j
  exact ⟨es++fs,.seq he hf,ke.append kf⟩

/-- Sequentially store the guessed words at consecutive addresses. -/
def putBits (m : Memory w) (start : ℕ) : List Bool → Memory w
  | [] => m
  | b :: bs => putBits (Function.update m start (wordBit w b)) (start+1) bs

/-- Sequentially evaluate gate rows, assigning their fresh destinations. -/
def putRows (m : Memory w) (start : ℕ) : List Row → Memory w
  | [] => m
  | r :: rs => putRows (Function.update m start (r.value m)) (start+1) rs

/-- Advice records at the given start and all their source addresses fit. -/
def loadedRows (m : Memory w) (ip : ℕ) : List Row → Prop
  | [] => True
  | r :: rs => r.atAddress m ip ∧ r.left < 2^w ∧ r.right < 2^w ∧ loadedRows m (ip+3) rs

/-- Memory strictly below the first record is independent of all advice words. -/
theorem loadedRows_congr {m m' : Memory w} (ip : ℕ) (rs : List Row)
    (h : ∀ j ≥ ip, m' j = m j) (hs : loadedRows m ip rs) : loadedRows m' ip rs := by
  induction rs generalizing ip with
  | nil => trivial
  | cons r rs ih =>
    rcases hs with ⟨⟨h₀,h₁,h₂⟩, hl, hr, rest⟩
    exact ⟨⟨(h _ le_rfl).trans h₀, (h _ (by omega)).trans h₁, (h _ (by omega)).trans h₂⟩, hl, hr,
      ih _ (fun j hj => h _ (by omega)) rest⟩

variable (pub macros)

/-- The loop over private binary words has exactly one execution for the
specified choices, including its final guard test. -/
theorem guess_loop (d : Frame) (bs : List Bool) (s : Bank w) (m : Memory w) (i start : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start)
    (hn : i + bs.length = d.guesses) (hbound : d.guesses < 2^w)
    (hspace : start + bs.length < 2^w) :
    ∃ z, Exact pub macros (.whileLt 41 33 guessBody) s m bs (6 * bs.length + 1) z
      (putBits m start bs) ∧ d.stable z ∧ z 40 = word w (start+bs.length) := by
  induction bs generalizing s m i start with
  | nil =>
    have eq : i = d.guesses := by simpa using hn
    have endLoop : ¬s 41 < s 33 := by simp [hi,hs.1.2.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs, by simpa using hc⟩
  | cons b bs ih =>
    have hit : i < d.guesses := by simp at hn; omega
    have guard : s 41 < s 33 := by
      change (s 41).val < (s 33).val
      rw [hi,hs.1.2.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    let e := effect b s m guessBody
    obtain ⟨hs', hc', hi', hm', ht⟩ := guess_effect d s m b hs start i hc hi (by simp at hspace; omega)
    obtain ⟨z,⟨es,hr,he⟩,hstable,hcursor⟩ := ih e.bank e.mem (i+1) (start+1) hs' hi' hc'
      (by simp at hn; omega) (by simp at hspace; omega)
    have step := Runs.whileStep guard (guessBody_runs pub macros b s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable, ?_⟩
    · simpa only [putBits, ← hm'] using step
    · rw [show 6 * (b :: bs).length + 1 = 5 + (6*bs.length+1) + 1 by simp; omega]
      exact tr
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hcursor

/-- The deterministic loop scans the actual three-word gate records.
Writes to the preceding valuation bank preserve the remaining advice. -/
theorem gate_loop (d : Frame) (rs : List Row) (s : Bank w) (m : Memory w) (i start ip : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start) (hp : s 42 = word w ip)
    (hn : i + rs.length = d.gates) (hbound : d.gates < 2^w)
    (hspace : start + rs.length ≤ ip) (hip : ip + 3 * rs.length < 2^w)
    (ha : loadedRows m ip rs) :
    ∃ z, Exact pub macros (.whileLt 41 32 gateBody) s m [] (14 * rs.length + 1) z
      (putRows m start rs) ∧ d.stable z := by
  induction rs generalizing s m i start ip with
  | nil =>
    have eq : i = d.gates := by simpa using hn
    have endLoop : ¬s 41 < s 32 := by simp [hi,hs.1.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs⟩
  | cons r rs ih =>
    have hit : i < d.gates := by simp at hn; omega
    have guard : s 41 < s 32 := by
      change (s 41).val < (s 32).val
      rw [hi,hs.1.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    rcases ha with ⟨hrow, hl, hright, htail⟩
    let e := effect false s m gateBody
    obtain ⟨hs', hc', hi', hp', hm', ht⟩ := gate_effect d s m hs start i ip hc hi hp r hrow hl hright
      (by simp at hspace hip; omega) (by simp [Nat.mul_succ] at hip; omega)
    have ha' : loadedRows e.mem (ip+3) rs := by
      apply loadedRows_congr _ _ _ htail
      intro j hj
      rw [show e.mem = _ from hm', Function.update_of_ne (by simp at hspace; omega : j ≠ start)]
    obtain ⟨z,⟨es,hr,he⟩,hstable⟩ := ih e.bank e.mem (i+1) (start+1) (ip+3) hs' hi' hc' hp'
      (by simp at hn; omega) (by simp at hspace; omega) (by simp [Nat.mul_succ] at hip; omega) ha'
    have step := Runs.whileStep guard (gateBody_runs pub macros s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable⟩
    · simpa only [putRows, ← hm'] using step
    · rw [show 14 * (r :: rs).length + 1 = 13 + (14*rs.length+1) + 1 by simp; omega]
      exact tr

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyScatter
section
/-!
# Native accumulation of the team's private monomial exponents

The input stream alternates a coordinate with its nonnegative increment. Registers
48, 49, 50, 51, and 63 hold the tally base, dimension, current record pointer,
end pointer, and one. The fragment uses registers 52 through 56 for scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK effect effect_runs)

/-- The pair of instructions reading a word at the record cursor and advancing it. -/
def readNext (dst : Reg) : Code := .seq (.load dst 50) (.binary .add 50 50 63)

/-- Compute the prospective new value before the unsigned overflow test. -/
def sumStep : Code := .seq (.load 55 54) (.binary .add 56 55 53)

/-- Read a complete record, check its coordinate and both additions, then store
the new tally. Each check occupies an actual instruction in the fixed ISA. -/
def body : Code := .seq (readNext 52) (.ifLt 50 51
  (.seq (readNext 53) (.ifLt 52 49
    (.seq (.binary .add 54 48 52) (.ifLt 54 48 .reject
      (.seq sumStep (.ifLt 56 55 .reject (.store 54 56)))))
    .reject))
  .reject)

/-- Fall through only after the record cursor reaches the precise end pointer. -/
def scatter : Code := .seq (.whileLt 50 51 body) (.ifEq 50 51 .nop .reject)

/-- All registers outside the designated writable scratch/cursor range are preserved. -/
def Preserved {w : ℕ} (s t : Bank w) : Prop :=
  ∀ j, j ≠ 50 → j ≠ 52 → j ≠ 53 → j ≠ 54 → j ≠ 55 → j ≠ 56 → t j = s j

/-- The input and preserved registers identify a valid scatter call. -/
def Loaded {w : ℕ} (s : Bank w) (base dim cursor stop : ℕ) : Prop :=
  (s 48).val = base ∧ (s 49).val = dim ∧ (s 50).val = cursor ∧
    (s 51).val = stop ∧ (s 63).val = 1

/-- Coordinate and increment words at the successive record addresses. -/
def RecordsAt {w : ℕ} (m : Memory w) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | p, r :: rs => (m p).val = r.1 ∧ (m (p+1)).val = r.2 ∧ RecordsAt m (p+2) rs

/-- Total natural increment delivered to one physical tally address. -/
def incrementAt (base a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => (if base+r.1 = a then r.2 else 0) + incrementAt base a rs

/-- Initial tally values plus the specified increments, as a word-addressed memory.
An address outside the record coordinates receives zero total increment. -/
def after {w : ℕ} (base : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w) : Memory w :=
  fun a => m a + word w (incrementAt base a rs)

/-- Every tally address is disjoint from the contiguous advice records. -/
def Separate (base dim cursor stop : ℕ) : Prop :=
  ∀ i < dim, base+i < cursor ∨ stop ≤ base+i

private theorem add_val {w : ℕ} (x y : Word w) (h : x.val + y.val < 2^w) :
    (x+y).val = x.val+y.val := Nat.mod_eq_of_lt h

/-- Register preservation composes across successive records. -/
theorem Preserved.trans {w : ℕ} {s t u : Bank w} (h : Preserved s t)
    (h' : Preserved t u) : Preserved s u :=
  fun i a b c d e f => (h' i a b c d e f).trans (h i a b c d e f)

/-- One complete in-range record consumes twelve ticks, including all three
arithmetic/coordinate guards and the check that the second record word exists. -/
theorem body_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {base dim p stop i v : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2 ≤ stop) (hi : i < dim) (haddr : base+i < 2^w)
    (hv : (m (base+i)).val + v < 2^w) (hrec : (m p).val = i) (hinc : (m (p+1)).val = v) :
    ∃ es t, Runs pub mac body s m es t (Function.update m (base+i) (m (base+i) + m (p+1))) ∧
      Loaded t base dim (p+2) stop ∧ Preserved s t ∧ TraceOK es [] 12 := by
  rcases hs with ⟨hb,hd,hp,he,hone⟩
  have hstop : stop < 2^w := he ▸ (s 51).isLt
  let u := Function.update (Function.update s (52 : Reg) (m p)) (50 : Reg) (s 50+s 63)
  let t := Function.update (Function.update u (53 : Reg) (m (p+1))) (50 : Reg) (u 50+u 63)
  let y := Function.update t (54 : Reg) (t 48+t 52)
  let z := Function.update (Function.update y (55 : Reg) (m (base+i))) (56 : Reg) (m (base+i)+m (p+1))
  let e₁ := (effect false s m (readNext 52)).trace
  let e₂ := (effect false u m (readNext 53)).trace
  let e₃ := (effect false y m sumStep).trace
  have up : (u 50).val = p+1 := by
    simp only [u, Function.update_self]
    rw [add_val _ _ (by omega),hp,hone]
  have tp : (t 50).val = p+2 := by
    have ho : (u 63).val = 1 := by simpa [u,Function.update] using hone
    simp only [t, Function.update_self]
    rw [add_val _ _ (by omega), up, ho]
  have ya : (y 54).val = base+i := by
    simp only [y, Function.update_self]
    have a : (t 48).val = base := by simpa [t,u,Function.update] using hb
    have c : (t 52).val = i := by simpa [t,u,Function.update] using hrec
    rw [add_val _ _ (by omega),a,c]
  have run₁ : Runs pub mac (readNext 52) s m e₁ u m := by
    simpa [readNext, effect, u, e₁, hp, BinaryOp.eval, Function.update] using
      effect_runs pub mac false s m (readNext 52) (by decide)
  have run₂ : Runs pub mac (readNext 53) u m e₂ t m := by
    simpa [readNext, effect, t, e₂, up, BinaryOp.eval, Function.update] using
      effect_runs pub mac false u m (readNext 53) (by decide)
  have run₃ : Runs pub mac (.binary .add 54 48 52) t m [tick w] y m :=
    Runs.localStep m rfl rfl
  have run₄ : Runs pub mac sumStep y m e₃ z m := by
    have yi : y 53 = m (p+1) := by simp [y,t,Function.update]
    simpa [sumStep, effect, z, e₃, ya, yi, Function.update, BinaryOp.eval] using
      effect_runs pub mac false y m sumStep (by decide)
  have guard₁ : u 50 < u 51 := by
    change (u 50).val < (u 51).val
    have h : (u 51).val = stop := by simpa [u, Function.update] using he
    omega
  have guard₂ : t 52 < t 49 := by
    change (t 52).val < (t 49).val
    simp [t,u,Function.update,hrec,hd,hi]
  have guard₃ : ¬ y 54 < y 48 := by
    change ¬ (y 54).val < (y 48).val
    have h : (y 48).val = base := by simpa [y,t,u,Function.update] using hb
    omega
  have guard₄ : ¬ z 56 < z 55 := by
    change ¬ (z 56).val < (z 55).val
    simp only [z, Function.update_self]
    have hsum := add_val (m (base+i)) (m (p+1)) (by omega)
    simp [Function.update, hsum]
  let e₄ : TeamRAM.Event w := ⟨.ordinary (some (base+i, some (m (base+i)+m (p+1)))), [m (base+i)], [], .plus⟩
  have store : Runs pub mac (.store 54 56) z m [e₄] z (Function.update m (base+i) (m (base+i)+m (p+1))) := by
    have za : (z 54).val = base+i := by simpa [z,Function.update] using ya
    have zv : z 56 = m (base+i)+m (p+1) := by simp [z]
    simpa only [za, zv, e₄] using Runs.store pub mac 54 56 z m
  have branch₄ := Runs.ifLt (pub := pub) (macros := mac) (s := z) (m := m) (x := 56) (y := 55) (a := .reject) (b := .store 54 56)
    (by simpa only [ite_eq_right guard₄] using store)
  have branch₃ := Runs.ifLt (pub := pub) (macros := mac) (s := y) (m := m) (x := 54) (y := 48) (a := .reject) (b := .seq sumStep _)
    (by simpa only [ite_eq_right guard₃] using Runs.seq run₄ branch₄)
  have branch₂ := Runs.ifLt (pub := pub) (macros := mac) (s := t) (m := m) (x := 52) (y := 49) (a := .seq (.binary .add 54 48 52) _) (b := .reject)
    (by simpa only [ite_eq_left guard₂] using Runs.seq run₃ branch₃)
  have branch₁ := Runs.ifLt (pub := pub) (macros := mac) (s := u) (m := m) (x := 50) (y := 51) (a := .seq (readNext 53) _) (b := .reject)
    (by simpa only [ite_eq_left guard₁] using Runs.seq run₂ branch₂)
  refine ⟨_, z, Runs.seq run₁ branch₁, ?_, ?_, ?_⟩
  · simp [Loaded,z,y,t,u,Function.update,hb,hd,he,hone] at tp ⊢
    exact tp
  · intro j h₀ h₂ h₃ h₄ h₅ h₆
    simp [z,y,t,u,Function.update,h₀,h₂,h₃,h₄,h₅,h₆]
  · simp [TraceOK, e₁,e₂,e₃,e₄, effect, readNext, sumStep, tick]

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallyRAMCompare
section
/-! # Native check of the team's claimed subtotal row

Each check reads the claimed broadcast word and the independently accumulated local
counter. It advances both pointers exactly once on equality and rejects on disagreement.
Neither the instruction table nor the number of registers depends on the array length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- The current local word and the corresponding proposed broadcast word. -/
def readPair : Code := .block [.load 54 48, .load 55 50]

/-- Advance the local and broadcast cursors. Register 63 holds one. -/
def advancePair : Code := .block [.binary .add 48 48 63, .binary .add 50 50 63]

/-- One pair of word probes, followed by the equality guard. -/
def checkPair : Code := .seq readPair (.ifEq 54 55 advancePair .reject)

/-- Compare a contiguous local counter array to the team's row in the shared broadcast.
Registers 48,49 are the start and end of the local array, and 50 is the broadcast cursor. -/
def verifyRow : Code := .whileLt 48 49 checkPair

private theorem readPair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m readPair
    e.bank 54 = m (s 48).val ∧ e.bank 55 = m (s 50).val ∧
    e.bank 48 = s 48 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 ∧ e.bank 63 = s 63 ∧
    e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [readPair, effect, Code.block, TraceOK, Function.update]

private theorem advancePair_effect (s : Bank w) (m : Memory w) :
    let e := effect false s m advancePair
    e.bank 48 = s 48 + s 63 ∧ e.bank 49 = s 49 ∧ e.bank 50 = s 50 + s 63 ∧
    e.bank 63 = s 63 ∧ e.mem = m ∧ TraceOK e.trace [] 2 := by
  simp [advancePair, effect, Code.block, BinaryOp.eval, TraceOK, tick, Function.update]

private theorem checkPair_runs (s : Bank w) (m : Memory w) (hc : m (s 48).val = m (s 50).val) :
    ∃ es t, Runs pub macros checkPair s m es t m ∧ TraceOK es [] 5 ∧
      t 48 = s 48+s 63 ∧ t 49 = s 49 ∧ t 50 = s 50+s 63 ∧ t 63 = s 63 := by
  let e := effect false s m readPair
  let a := effect false e.bank m advancePair
  obtain ⟨h54,h55,h48,h49,h50,h63,hem,hTrace⟩ := readPair_effect s m
  obtain ⟨ha48,ha49,ha50,ha63,ham,haTrace⟩ := advancePair_effect e.bank m
  change e.mem = m at hem
  change a.mem = m at ham
  have read := effect_runs pub macros false s m readPair (by decide)
  change Runs pub macros readPair s m e.trace e.bank e.mem at read
  rw [hem] at read
  have inc := effect_runs pub macros false e.bank m advancePair (by decide)
  change Runs pub macros advancePair e.bank m a.trace a.bank a.mem at inc
  rw [ham] at inc
  have heq : e.bank 54 = e.bank 55 := h54.trans (hc.trans h55.symm)
  refine ⟨_,_, .seq read (.ifEq (by simpa only [heq, ite_true] using inc)), ?_, ?_⟩
  · simpa using hTrace.append haTrace.cons_tick
  · exact ⟨ha48.trans (congrArg₂ (·+·) h48 h63), ha49.trans h49,
      ha50.trans (congrArg₂ (·+·) h50 h63), ha63.trans h63⟩

/-- Equal arrays give an actual native returning path. Six ticks per coordinate suffice,
plus the final loop test. The check performs no guesses or stores. -/
theorem verifyRow_runs (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    (hmatch : ∀ i < len, m (localAddr+i) = m (claimAddr+i)) :
    ∃ es t, Runs pub macros verifyRow s m es t m ∧ TraceOK es [] (6*len+1) ∧
      t 48 = word w (localAddr+len) ∧ t 49 = s 49 ∧ t 50 = word w (claimAddr+len) ∧ t 63 = 1 := by
  induction len generalizing s localAddr claimAddr with
  | zero =>
    refine ⟨_,_, .whileDone (by rw [hs,he]; simp), ?_, ?_⟩
    · simp [TraceOK, tick]
    · exact ⟨hs, rfl, hclaimreg, hone⟩
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    have hm : m (s 48).val = m (s 50).val := by
      rw [hs,hclaimreg,word_val _ _ (by omega),word_val _ _ (by omega)]
      simpa using hmatch 0 (by omega)
    obtain ⟨es,t,hr,ht,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
    have h48' : t 48 = word w (localAddr+1) := by rw [h48,hs,hone,word_add,word_one]
    have h50' : t 50 = word w (claimAddr+1) := by rw [h50,hclaimreg,hone,word_add,word_one]
    obtain ⟨tail,z,hr',ht',hz48,hz49,hz50,hz63⟩ :=
      ih (localAddr+1) (claimAddr+1) t (by omega) (by omega) h48'
        (by rw [h49,he]; congr 1; omega) h50' (h63.trans hone)
        (fun i hi => by simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hmatch (i+1) (by omega))
    refine ⟨_,_,.whileStep hguard hr hr', ?_, ?_⟩
    · rw [show 6*(len+1)+1 = (5+(6*len+1))+1 by omega]
      exact (ht.append ht').cons_tick
    · refine ⟨?_, hz49.trans h49, ?_, hz63⟩
      · rw [hz48]; congr 1; omega
      · rw [hz50]; congr 1; omega

private theorem checkPair_necessary {s t : Bank w} {m mt : Memory w} {es}
    (hr : Runs pub macros checkPair s m es t mt) : m (s 48).val = m (s 50).val := by
  unfold checkPair at hr
  cases hr with
  | atom ha _ _ => cases ha
  | seq pre post =>
    let e := effect false s m readPair
    have he := effect_runs pub macros false s m readPair (by decide)
    obtain ⟨_, hbank, _⟩ := he.unique_of_deterministic (by decide) pre
    rw [← hbank] at post
    cases post with
    | atom ha _ _ => cases ha
    | ifEq run =>
      obtain ⟨h54,h55,_⟩ := readPair_effect s m
      by_contra hbad
      have hne : e.bank 54 ≠ e.bank 55 := fun eq => hbad (h54.symm.trans (eq.trans h55))
      rw [ite_eq_right hne] at run
      cases run with | atom ha _ _ => cases ha

/-- A normally returning check forces equality at every physical word.
The assertion holds for arbitrary claimed words and every genuine trace. -/
theorem verifyRow_sound (len localAddr claimAddr : ℕ) (s : Bank w) (m : Memory w)
    (hlocal : localAddr+len < 2^w) (hclaim : claimAddr+len < 2^w)
    (hs : s 48 = word w localAddr) (he : s 49 = word w (localAddr+len))
    (hclaimreg : s 50 = word w claimAddr) (hone : s 63 = 1)
    {t mt es} (hr : Runs pub macros verifyRow s m es t mt) :
    ∀ i < len, m (localAddr+i) = m (claimAddr+i) := by
  induction len generalizing s localAddr claimAddr es with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ len ih =>
    have hguard : s 48 < s 49 := by
      change (s 48).val < (s 49).val
      rw [hs,he,word_val _ _ (by omega),word_val _ _ hlocal]; omega
    unfold verifyRow at hr
    cases hr with
    | atom ha _ _ => cases ha
    | whileDone hg => contradiction
    | whileStep _ step loop =>
      have hm := checkPair_necessary step
      obtain ⟨fs,v,run,_,h48,h49,h50,h63⟩ := checkPair_runs (pub := pub) (macros := macros) s m hm
      obtain ⟨_, rfl, rfl⟩ := run.unique_of_deterministic (by decide) step
      intro i hi
      cases i with
      | zero => simpa [hs, hclaimreg, word_val _ _ (show localAddr < 2^w by omega),
          word_val _ _ (show claimAddr < 2^w by omega)] using hm
      | succ i =>
        have hx := ih (localAddr+1) (claimAddr+1) v (by omega) (by omega)
          (by rw [h48,hs,hone,word_add,word_one]) (by rw [h49,he]; congr 1; omega)
          (by rw [h50,hclaimreg,hone,word_add,word_one]) (h63.trans hone) loop i (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hx

/-- Every row check has at most one execution, including the old words at all probes. -/
theorem verifyRow_unique {s t u : Bank w} {m mt mu : Memory w} {es fs}
    (a : Runs pub macros verifyRow s m es t mt) (b : Runs pub macros verifyRow s m fs u mu) :
    es = fs ∧ t = u ∧ mt = mu := a.unique_of_deterministic (by decide) b

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDirectoryWriter
section
/-! # Native stores for the seven-word placement directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- Chronological stores at consecutive natural addresses. -/
def putWords (m : Memory w) (atWord : ℕ) : List (Word w) → Memory w
  | [] => m
  | x::xs => putWords (Function.update m atWord x) (atWord+1) xs

/-- The seven-word writer fills just the declared interval. -/
theorem putWords_outside (m : Memory w) (a j : ℕ) (xs : List (Word w))
    (outside : j < a ∨ a + xs.length ≤ j) : putWords m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [putWords, ih (Function.update m a x) (a+1) (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- The output directory can be appended by emitting successive record intervals. -/
theorem putWords_append (m : Memory w) (a : ℕ) (xs ys : List (Word w)) :
    putWords m a (xs++ys) = putWords (putWords m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [putWords]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, putWords, ih]; congr 1; omega

/-- The word at any written address is the matching source-list element. -/
theorem putWords_read (m : Memory w) (a : ℕ) (xs : List (Word w)) (i : Fin xs.length) :
    putWords m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putWords]
      rw [putWords_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putWords]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterDigits
section
/-! # Scattering routed and locally chosen bits to one physical packet

The selector and crossing words have separate read cursors. Every visited packet
position advances the write cursor, including unused reserved positions. Only a
private position issues a binary choice. The ordinary assembly trace, including
the old value observed at each store, is determined by these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

/-- Origin of a bit in the owned part of the fixed packet reservation. -/
inductive Mode
  | selector | crossing | privateBit | unused
  deriving DecidableEq

/-- Realization of a position. A private position supplies exactly one Boolean choice. -/
inductive Digit
  | selector | crossing | privateBit (bit : Bool) | unused
  deriving DecidableEq

/-- Instruction kind determined before guessing a local bit. -/
def Digit.mode : Digit → Mode
  | .selector => .selector | .crossing => .crossing | .privateBit _ => .privateBit | .unused => .unused

/-- Ordered nondeterministic input consumed by this one instruction fragment. -/
def Digit.choices : Digit → List Bool
  | .privateBit b => [b] | _ => []

/-- The fixed code for one locally guessed bit once its branch is selected. -/
def writeLocal (b : Bool) : Code := .block [
  .constant 60 (if b then 1 else 0), .store 38 60, .binary .add 38 38 59]

/-- One physical source word is loaded at the source cursor and stored at the packet cursor. -/
def copyDigit (src : Reg) : Code := .block [
  .load 60 src, .store 38 60, .binary .add src src 59, .binary .add 38 38 59]

/-- Read cursors are 36 and 37, the destination cursor is 38, and 59 contains one. -/
def Mode.code : Mode → Code
  | .selector => copyDigit 36 | .crossing => copyDigit 37
  | .privateBit => .choose (writeLocal true) (writeLocal false)
  | .unused => .binary .add 38 38 59

/-- Symbolic result of the native opcodes, including chronological read and write events. -/
def Digit.step {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) : Effect w :=
  effect (match d with | .privateBit b => b | _ => false) s m d.mode.code

/-- Each selected digit has its actual physical execution. -/
theorem step_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (d : Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac d.mode.code s m (d.step s m).trace (d.step s m).bank (d.step s m).mem := by
  apply effect_runs
  cases d <;> rfl

/-- Every returning single-slot execution is the realization of one matching digit. -/
theorem step_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {k : Mode} {s : Bank w} {m es t mt} (run : Runs pub mac k.code s m es t mt) :
    ∃ d : Digit, d.mode = k ∧ es = (d.step s m).trace ∧ t = (d.step s m).bank ∧ mt = (d.step s m).mem := by
  cases k with
  | selector => exact ⟨.selector,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .selector ..)⟩
  | crossing => exact ⟨.crossing,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .crossing ..)⟩
  | unused => exact ⟨.unused,rfl,run.unique_of_deterministic (by decide) (step_run _ _ .unused ..)⟩
  | privateBit =>
    cases run with
    | atom ha _ _ => cases ha
    | choose bit body =>
      cases bit
      all_goals
        have equal := body.unique_of_deterministic (by decide)
          (effect_runs _ _ false s m _ (by decide))
        obtain ⟨rfl,rfl,rfl⟩ := equal
      · exact ⟨.privateBit false,rfl,rfl,rfl,rfl⟩
      · exact ⟨.privateBit true,rfl,rfl,rfl,rfl⟩

/-- A digit contributes at most four positive ordinary events. -/
theorem Digit.trace_spec {w : ℕ} (d : Digit) (s : Bank w) (m : Memory w) :
    let tr := (d.step s m).trace
    TraceOK tr d.choices tr.length ∧ tr.length ≤ 4 ∧ traceCost tr = tr.length := by
  cases d with
  | privateBit bit => cases bit <;> simp [Digit.step, Digit.mode, Digit.choices, Mode.code,
      writeLocal,Code.block,effect,TraceOK,choiceTick,tick,traceCost,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra]
  | _ => simp [Digit.step, Digit.mode, Digit.choices, Mode.code,copyDigit,Code.block,
      effect,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]

/-- A fixed packet layout compiles into actual byte-ISA statements, one per reserved word. -/
def program : List Mode → Code
  | [] => .nop
  | a::as => .seq a.code (program as)

/-- Execution on the stream of locally chosen bits. -/
def result {w : ℕ} : List Digit → Bank w → Memory w → Effect w
  | [],s,m => ⟨s,m,[tick w]⟩
  | d::ds,s,m =>
    let head := d.step s m
    let tail := result ds head.bank head.mem
    {tail with trace := head.trace++tail.trace}

/-- Every local-choice assignment realizes a path with exactly the corresponding memory image. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (ds : List Digit) (s : Bank w) (m : Memory w) :
    Runs pub mac (program (ds.map Digit.mode)) s m (result ds s m).trace (result ds s m).bank
      (result ds s m).mem := by
  induction ds generalizing s m with
  | nil => exact Runs.localStep _ rfl rfl
  | cons d ds ih => exact (step_run _ _ _ _ _).seq (ih _ _)

/-- Conversely, every returning run determines the local bit assignment and its complete trace. -/
theorem program_run_inv {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ks : List Mode) {s : Bank w} {m es t mt} (h : Runs pub mac (program ks) s m es t mt) :
    ∃ ds, ds.map Digit.mode = ks ∧ es = (result ds s m).trace ∧ t = (result ds s m).bank ∧
      mt = (result ds s m).mem := by
  induction ks generalizing s m es t mt with
  | nil => exact ⟨[],rfl,h.unique_of_deterministic (by decide) (program_run _ _ [] ..)⟩
  | cons k ks ih =>
    obtain ⟨_,_,_,_,he,h1,h2⟩ := Runs.seq_iff.mp h
    obtain ⟨d,hd,rfl,rfl,rfl⟩ := step_inv h1
    obtain ⟨ds,hs,rfl,rfl,rfl⟩ := ih h2
    exact ⟨d::ds,by simp [hd,hs],he,rfl,rfl⟩

/-- Native choices, sign, and word-operation cost of a packet layout with all reserved positions. -/
theorem result_trace {w : ℕ} (ds : List Digit) (s : Bank w) (m : Memory w) :
    let tr := (result ds s m).trace
    TraceOK tr (ds.flatMap Digit.choices) tr.length ∧ traceCost tr ≤ 4*ds.length+1 := by
  induction ds generalizing s m with
  | nil => simp [result,TraceOK,tick,traceCost,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra]
  | cons d ds ih =>
    obtain ⟨h₁,h₂,h₃⟩ := d.trace_spec s m
    obtain ⟨t₁,t₂⟩ := ih (d.step s m).bank (d.step s m).mem
    refine ⟨by simpa [result] using h₁.append t₁, ?_⟩
    simp only [result, traceCost, VPVNP.RAMBuckets.cost_append, List.length_cons]
    change traceCost (d.step s m).trace + traceCost _ ≤ _
    omega

/-- Once the fixed layout is known, the sequence of private choices distinguishes every realization. -/
theorem choices_injective {a b : List Digit} (hm : a.map Digit.mode = b.map Digit.mode)
    (hc : a.flatMap Digit.choices = b.flatMap Digit.choices) : a = b := by
  induction a generalizing b with
  | nil => simpa using hm.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at hm
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hm
      obtain ⟨hh,ht⟩ := hm
      cases x <;> cases y <;> simp [Digit.mode] at hh <;>
        simp [Digit.choices] at hc <;> first
        | exact congrArg (List.cons _) (ih ht hc)
        | exact congrArg₂ List.cons (congrArg Digit.privateBit hc.1) (ih ht hc.2)

end Cube.Scatter

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Fused.B0222
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAAddressFit
section
/-! # Arithmetic fit at the physical routing addresses

These tests refer to the sizes of the public tables and the physical memory
positions, and do not quantify over machine traces.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

/-- Physical word-space assumptions for a single two-hop table lookup. -/
structure LegRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop where
  /-- The frame contains the ordered-leg total directory field. -/
  frame : pub 0 + 18 < 2^w
  /-- At least one team. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive processor exterior width. -/
  linkPos : 0 < frameField pub mem 4
  /-- The partner computed for this call differs from the local team. -/
  distinct : (if frameField pub mem 0 = u then v else u) ≠ frameField pub mem 0
  /-- The two literal-width fields and all exterior fields fit in one word. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w
  /-- Address of the accessed prefix table entry. -/
  triple : tripleIndex (frameField pub mem 17) (frameField pub mem 1) u v y < 2^w
  /-- Address of the accessed reverse total if this is the reverse orientation. -/
  pair : v < u → pairIndex (frameField pub mem 18) (frameField pub mem 1) v u < 2^w
  /-- The bit offset including broadcast, direction and preceding partners. -/
  position : legPosition pub mem u v y q < 2^w
  /-- The final word address in actual processor initialization memory. -/
  address : routedAddress pub mem u v y q < 2^w

/-- Physical array space, the fitted block position and fitted final address give
all no-wrap and division checks in the compiled leg address program. -/
theorem legAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (room : LegRoom w pub mem (s 32) (s 33) (s 34) (s 35)) :
    legAddress.safeReadOnly w pub mem s := by
  obtain ⟨frame,teamsPos,linkPos,distinct,stride,triple,pair,position,address⟩ := room
  have mulBound : s 32 * frameField pub mem 1 + s 33 ≤
      (s 32 * frameField pub mem 1 + s 33) * frameField pub mem 1 :=
    Nat.le_mul_of_pos_right _ teamsPos
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameSafe, readFrameFixed,
      Code.safeReadOnly, Code.evalNat, pairAddress, tripleAddress, addressOpFits, addressOp, reverse, localEnd] <;>
    simp only [tripleIndex, pairIndex, legPosition, routedAddress, reverse, localEnd, ite_true, ite_false,
      add_zero, true_implies, false_implies] at distinct triple pair position address
  all_goals repeat' first | apply physicalAddress_safe | apply And.intro
  all_goals first | assumption | omega | (simp (config := { decide := true }); rwa [localEnd])

/-- The positive relay period and fitted team count keep the quotient and both
ordinal skips in range. The selected leg then satisfies its own space checks. -/
theorem endpointAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (teams : 2 < frameField pub mem 1) (fits : frameField pub mem 1 < 2^w)
    (room : LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31)) (s 30)
      (s 31 / (frameField pub mem 1 - 2))) :
    endpointAddress.safeReadOnly w pub mem s := by
  have frame := room.frame
  have nonzero : w ≠ 0 := by rintro rfl; simp at frame
  have modBound := Nat.mod_lt (s 31) (by omega : 0 < frameField pub mem 1 - 2)
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_left side.le, max_eq_right side.le, Routing.skip, first, second,
        ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_right (le_of_not_gt side), max_eq_left (le_of_not_gt side), Routing.skip,
        first, second, ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingWireMessages
section
/-! # A bijection on the actual exterior wire assignment

For an unordered pair the RAM layout concatenates the common prefix, the leg
with the lower-numbered endpoint, the opposite leg, and the zero-padding
suffix. The two-leg order and the quotients agree with the computed addresses.
This identifies the physical processor-by-partner bit variables with precisely
the message variables used in the multiplicity proof.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

/-- A leg starts at an endpoint distinct from its relay. -/
theorem hop_ne_relay {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {u v : Fin R} (p : Hop hR width u v) : u ≠ v := by
  obtain ⟨j,i,hi⟩ := p
  by_cases h : u = j
  · simp only [pairBits,dite_eq_right (not_ne_iff.mpr h),Finset.notMem_empty] at hi
  · rw [pairBits,dite_eq_left h] at hi
    exact (Finset.mem_filter.mp hi).2 ▸ (relay_ne_endpoints hR h i).1.symm

/-- Geometry of the four consecutive regions in every unordered physical block. -/
structure WireLayout (R r link : ℕ) where
  /-- Enough teams for a nonempty relay pool. -/
  three : 2 < R
  /-- All teams use the same public unordered demand lists. -/
  width : Fin R → Fin R → ℕ
  /-- Length of the common broadcast in each block. -/
  header : ℕ
  /-- Both directed uses and the header fit in the real physical block. -/
  fits (b : Block R) : header + legLoad three width b.val.1 b.val.2 +
    legLoad three width b.val.2 b.val.1 ≤ r*link

namespace WireLayout

variable {R r link : ℕ} (L : WireLayout R r link)

/-- The number of unused physical bits on one block. -/
def slack (b : Block R) : ℕ :=
  r*link-(L.header+legLoad L.three L.width b.val.1 b.val.2+legLoad L.three L.width b.val.2 b.val.1)

/-- Every unused physical bit carries its unordered block and its suffix index. -/
abbrev Padding := (b : Block R) × Fin (L.slack b)

/-- The logical variable occupying a word of the physical unordered block. -/
abbrev Slot (b : Block R) :=
  Fin L.header ⊕ Hop L.three L.width b.val.1 b.val.2 ⊕
  Hop L.three L.width b.val.2 b.val.1 ⊕ Fin (L.slack b)

/-- The four regions, in the exact order tested by the word RAM. -/
def position (b : Block R) : L.Slot b ≃ Fin (r*link) :=
  let hi := (Equiv.sumCongr (legEquiv L.three L.width b.val.2 b.val.1) (Equiv.refl _)).trans finSumFinEquiv
  let lo := (Equiv.sumCongr (legEquiv L.three L.width b.val.1 b.val.2) hi).trans finSumFinEquiv
  ((Equiv.sumCongr (Equiv.refl _) lo).trans finSumFinEquiv).trans (finCongr (by
    dsimp [slack]
    have := L.fits b
    omega))

/-- Header bits occupy the unshifted prefix. -/
theorem position_header (b : Block R) (i : Fin L.header) :
    (L.position b (.inl i)).val = i.val := rfl

/-- Ordinal of a used leg with the lower team as its endpoint. -/
theorem position_low (b : Block R) (p : Hop L.three L.width b.val.1 b.val.2) :
    (L.position b (.inr (.inl p))).val = L.header + (legEquiv L.three L.width _ _ p).val := rfl

/-- Ordinal of a used leg with the higher team as its endpoint. -/
theorem position_high (b : Block R) (p : Hop L.three L.width b.val.2 b.val.1) :
    (L.position b (.inr (.inr (.inl p)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 + (legEquiv L.three L.width _ _ p).val) := rfl

/-- Unused bits start immediately after both complete legs. -/
theorem position_padding (b : Block R) (i : Fin (L.slack b)) :
    (L.position b (.inr (.inr (.inr i)))).val =
      L.header + (legLoad L.three L.width b.val.1 b.val.2 +
        (legLoad L.three L.width b.val.2 b.val.1 + i.val)) := rfl

/-- The actual bit-coordinate space, per block, is processor number times
local link position in row-major order. -/
def coordinates (b : Block R) : L.Slot b ≃ Fin r × Fin link :=
  (L.position b).trans finProdFinEquiv.symm

/-- The typed message value in each of the four regions. -/
def regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding)
    (b : Block R) : L.Slot b → Bool :=
  Sum.elim (m.broadcast b) (Sum.elim (m.hop b.val.1 b.val.2)
    (Sum.elim (m.hop b.val.2 b.val.1) (fun i ↦ m.padding ⟨b,i⟩)))

/-- Recover a typed message from the bit values on the four regions. -/
def fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  broadcast b i := value b (.inl i)
  hop u v p := if h : u < v then value ⟨(u,v),h⟩ (.inr (.inl p))
    else if h' : v < u then value ⟨(v,u),h'⟩ (.inr (.inr (.inl p)))
    else false
  padding i := value i.1 (.inr (.inr (.inr i.2)))

theorem values_fromRegions (value : (b : Block R) → L.Slot b → Bool) :
    L.regionValues (L.fromRegions value) = value := by
  funext b s
  rcases s with a | a | a | a
  · rfl
  · simp [regionValues,fromRegions,b.property]
  · simp [regionValues,fromRegions,b.property,not_lt.mpr b.property.le]
  · rfl

theorem from_regionValues (m : Messages L.three L.width (Fin L.header → Bool) L.Padding) :
    L.fromRegions (L.regionValues m) = m := by
  cases m with
  | mk broadcast hop pad =>
    unfold fromRegions
    congr 1
    funext u v p
    rcases lt_or_gt_of_ne (hop_ne_relay p) with h | h
    · simp [regionValues,h]
    · simp [regionValues,h,not_lt.mpr h.le]

/-- No physical wire bits or message variables are gained or lost when
partitioning the actual exterior array into common headers, both legs, and padding. -/
def exteriorEquiv : (Block R × Fin r × Fin link → Bool) ≃
    Messages L.three L.width (Fin L.header → Bool) L.Padding where
  toFun ext := L.fromRegions (fun b s ↦ ext (b,L.coordinates b s))
  invFun m := fun x ↦ L.regionValues m x.1 ((L.coordinates x.1).symm x.2)
  left_inv ext := by
    funext x
    dsimp only
    rw [L.values_fromRegions]
    simp
  right_inv m := by
    have h : (fun b s ↦ L.regionValues m b ((L.coordinates b).symm (L.coordinates b s))) =
        L.regionValues m := by funext b s; simp
    dsimp only
    rw [h,L.from_regionValues]

/-- Every logical term has exactly one actual exterior bit assignment, with
all unused wire bits forced to zero by the checked message conditions. -/
theorem existsUnique_exterior (fixedBlock : Block R) (header : Fin L.header → Bool)
    (sourceHigh : Fin R → Fin R → ℕ → Bool) (payload : Fin R → Fin R → ℕ → Bool) :
    ∃! ext : Block R × Fin r × Fin link → Bool,
      Checks L.three L.width fixedBlock header sourceHigh payload (L.exteriorEquiv ext) := by
  obtain ⟨m,valid,unique⟩ := existsUnique_messages (Pad := L.Padding) L.three L.width fixedBlock
    header sourceHigh payload
  exact ⟨L.exteriorEquiv.symm m,by simpa using valid, fun ext h ↦
    L.exteriorEquiv.injective (by simpa using unique (L.exteriorEquiv ext) h)⟩

end WireLayout
end Routing

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableState
section
/-! # Straight-line natural semantics for the scheduling table

The scheduler writes memory in its loop bodies. The pair of register and memory
functions here records the result of every store. The guard for each arithmetic
instruction checks its actual operands before using the unsigned word operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Unbounded natural readings of a register bank and its addressed shared memory. -/
structure NatState where
  /-- All 64 register values. -/
  reg : Reg → ℕ
  /-- Value at each shared-memory address. -/
  mem : ℕ → ℕ

/-- Read the physical words into the natural state. -/
def NatState.ofWords {w : ℕ} (s : Bank w) (m : Memory w) : NatState :=
  ⟨readings s, readings m⟩

/-- Natural state returned by a straight-line block with conditional branches and stores. -/
def Code.fixedEval (pub : Arg → ℕ) : Code → NatState → NatState
  | .seq a b, s => b.fixedEval pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .store a v, s => ⟨s.reg, Function.update s.mem (s.reg a) (s.reg v)⟩
  | c, s => ⟨c.evalNat pub s.mem s.reg, s.mem⟩

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

/-- No rejection, overflow or unsupported instruction on the taken straight-line path. -/
def Code.fixedSafe (w : ℕ) (pub : Arg → ℕ) : Code → NatState → Prop
  | .seq a b, s => a.fixedSafe w pub s ∧ b.fixedSafe w pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .store .., _ => True
  | c, s => c.safeReadOnly w pub s.mem s.reg

/-- Bounded native execution reaching a postcondition on the full physical state. -/
def BoundedRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bound : ℕ) (post : NatState → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ traceCost es ≤ bound ∧ post (.ofWords t mt)

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableModel
section
/-! # Allocated arrays and their mathematical scheduling image

The input frame names all six disjoint address intervals. Transmission records use seven
words. The scheduler reads their kind, endpoints, and width. The remaining fields describe
payload locations and are left untouched. The output width table is upper triangular and
the ordinal of a record is the prefix width of its endpoint pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory intervals occupied by the scheduler. -/
inductive TableArray where
  | frame | records | widths | offsets | used | ordinals
  deriving DecidableEq

/-- Addresses and dimensions carried by the packed scheduling frame. -/
structure TableLayout where
  /-- Base of the public frame. -/
  frame : ℕ
  /-- Number of physical teams. -/
  teams : ℕ
  /-- Number of transmission records. -/
  count : ℕ
  /-- Base of the array of seven-word transmission records. -/
  records : ℕ
  /-- Base of the square table of pair widths. -/
  widths : ℕ
  /-- Base of the cubic table of partner offsets. -/
  offsets : ℕ
  /-- Base of the square table of oriented leg totals. -/
  used : ℕ
  /-- Base of the transmission record prefix ordinals. -/
  ordinals : ℕ

/-- Initial address of an allocated interval. -/
def TableLayout.base (l : TableLayout) : TableArray → ℕ
  | .frame => l.frame
  | .records => l.records
  | .widths => l.widths
  | .offsets => l.offsets
  | .used => l.used
  | .ordinals => l.ordinals

/-- Number of words occupied by the corresponding interval. -/
def TableLayout.length (l : TableLayout) : TableArray → ℕ
  | .frame => 21
  | .records => 7*l.count
  | .widths | .used => l.teams^2
  | .offsets => l.teams^3
  | .ordinals => l.count

/-- Membership in the allocated half-open interval, using ordinary word addresses. -/
def TableLayout.contains (l : TableLayout) (a : TableArray) (i : ℕ) : Prop :=
  l.base a ≤ i ∧ i < l.base a+l.length a

/-- The six intervals are disjoint and addressable, including the square loop bound
stored as a word and the positive relay period `teams-2`. -/
structure TableLayout.Allocated (l : TableLayout) (w : ℕ) : Prop where
  /-- At least three teams are available. -/
  teamCount : 2 < l.teams
  /-- The squared team count itself fits a register. -/
  square : l.teams^2 < 2^w
  /-- Every occupied address fits an unsigned word. -/
  fits : ∀ a, l.base a + l.length a ≤ 2^w
  /-- Distinct arrays occupy disjoint intervals. -/
  separate : ∀ a b i, a ≠ b → l.contains a i → ¬ l.contains b i

/-- Public transmission columns accessed during schedule construction. -/
structure TableRow where
  /-- Kind zero or one. -/
  kind : ℕ
  /-- First team endpoint. -/
  first : ℕ
  /-- Second team endpoint. -/
  second : ℕ
  /-- The number of wire bits carried by this record. -/
  width : ℕ

/-- Register values shared by the setup and the scheduling loops. -/
def TableLayout.regValue (l : TableLayout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.teams | 4 => l.teams*l.teams | 5 => l.teams-2
  | 6 => l.records | 7 => l.count | 8 => l.widths | 9 => l.offsets | 10 => l.used
  | 11 => l.ordinals | 12 => 7 | _ => 0

/-- The thirteen persistent configuration registers have their declared contents. -/
def TableLayout.ready (l : TableLayout) (s : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → s.reg j = l.regValue j.val

/-- Straight-line code writing only scratch registers preserves the scheduling configuration. -/
theorem TableLayout.ready_fixed {l : TableLayout} {z : NatState} (h : l.ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.ready (c.fixedEval pub z) := by
  intro j hj
  exact (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- The frame slot values loaded by the scheduler. -/
def TableLayout.frameFields (l : TableLayout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+1) = l.teams ∧ mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.count ∧
  mem (l.frame+16) = l.widths ∧ mem (l.frame+17) = l.offsets ∧ mem (l.frame+18) = l.used ∧
  mem (l.frame+20) = l.ordinals

/-- Contents of the four columns of the transmission record used by the public pass. -/
def TableLayout.recordsMatch (l : TableLayout) (row : ℕ → TableRow) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.count, let b := 7*i+l.records
    mem b = (row i).kind ∧ mem (b+1) = (row i).first ∧
      mem (b+2) = (row i).second ∧ mem (b+3) = (row i).width

/-- Row-major unordered pair key, always in the upper triangle. -/
def TableLayout.pairKey (l : TableLayout) (u v : ℕ) : ℕ := min u v*l.teams+max u v

/-- Width contributed to a specific pair by a prefix of the descriptor table. -/
def TableLayout.pairWidth (l : TableLayout) (row : ℕ → TableRow) (i key : ℕ) : ℕ :=
  ∑ j ∈ range i, if (row j).first ≠ (row j).second ∧ l.pairKey (row j).first (row j).second = key
    then (row j).width else 0

/-- The starting ordinal assigned to a transmission interval by the public pass. -/
def TableLayout.ordinal (l : TableLayout) (row : ℕ → TableRow) (i : ℕ) : ℕ :=
  if (row i).first = (row i).second then 0 else l.pairWidth row i (l.pairKey (row i).first (row i).second)

/-- One partner's length on an oriented leg, from the actual round-robin schedule. -/
def TableLayout.partnerLength (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  if h : u < l.teams ∧ v < l.teams ∧ j < l.teams then
    Routing.scheduledLength ⟨u,h.1⟩ ⟨j,h.2.2⟩ ⟨v,h.2.1⟩ (l.pairWidth row l.count (l.pairKey u j))
  else 0

/-- Offset of partner `j`, or total length at the terminal index `j=teams`. -/
def TableLayout.legPrefix (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  ∑ k ∈ range j, l.partnerLength row u v k

/-- Well-formed public endpoint descriptors with addressable total widths. -/
structure TableLayout.RowsFit (l : TableLayout) (w : ℕ) (row : ℕ → TableRow) : Prop where
  /-- All records have a valid kind and two in-range endpoints. -/
  labels : ∀ i < l.count, (row i).kind < 2 ∧ (row i).first < l.teams ∧ (row i).second < l.teams
  /-- Sum of every recorded width fits in one word. -/
  widths : (∑ i ∈ range l.count, (row i).width) < 2^w

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

/-- Prefix pair width is at most the sum of the original widths, independent of the number
of represented bits. -/
theorem TableLayout.pairWidth_le_sum (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i ≤ l.count) (key : ℕ) : l.pairWidth row i key ≤ ∑ j ∈ range l.count, (row j).width :=
  (Finset.sum_le_sum fun j _ => by split <;> omega).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableEvents
section
/-! # Choice-free, positive traces of the native scheduling instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An ordinary unsigned fragment has no private calls, binary choices, or sign operations. -/
def Code.unsigned : Code → Bool
  | .sign .. | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.unsigned && b.unsigned
  | .whileLt _ _ a => a.unsigned
  | _ => true

private theorem atom_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (hc : c.unsigned = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) :
    bs = [] ∧ z = .plus := by
  cases c with
  | binary op d x y =>
    by_cases h : (op = .div ∨ op = .mod) ∧ s y = 0
    · simp only [Code.atom, ite_eq_left h, TeamRAM.Instr.advance, reduceCtorEq] at ha
    · simp only [Code.atom, ite_eq_right h] at ha
      cases bs <;> cases v <;> simp_all [TeamRAM.Instr.advance]
  | load | store =>
    cases bs <;> cases v with
    | nil => simp_all [Code.atom, TeamRAM.Instr.advance]
    | cons v vs => cases vs <;> simp_all [Code.atom, TeamRAM.Instr.advance]
  | _ => cases bs <;> cases v <;> simp_all [Code.unsigned, Code.atom, TeamRAM.Instr.advance]

/-- Every recorded event in a successfully executed unsigned program consumes no
choices and contributes positive sign. This includes all loop guards. -/
theorem Runs.unsigned_events {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.unsigned = true) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  induction r with
  | atom _ _ ha =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact atom_positive hc ha
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih hl e) (ih' hr e)
  | ifLt _ ih | ifEq _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hc e) (ih' hc e)

/-- The scheduling program has only deterministic unsigned opcodes. -/
theorem scheduleTable_unsigned : scheduleTable.unsigned = true := by decide

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.LabelIndex
section
/-! # Sparse incidence directories for the public label chooser (§8.1)

The input consists of three-word oriented cables and seven-word deliveries. Two
four-word incidence nodes are reserved per cable. A node stores the previous head,
orientation, opposite endpoint and full width. Zero is the empty list and node
ordinal `j` is referenced by `j+1`. Per-cell data demand is aggregated in one
word. Both mean tables use denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Addressed input and output arrays of the chooser. -/
structure Layout where
  /-- Oriented cable triples. -/
  cables : ℕ
  /-- Cable count. -/
  cableCount : ℕ
  /-- Seven-word delivery rows. -/
  deliveries : ℕ
  /-- Delivery count. -/
  deliveryCount : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Per-cell incidence heads. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Per-cell total delivery width. -/
  data : ℕ
  /-- Ordered-pair cable mean numerators. -/
  cableMean : ℕ
  /-- Per-label data mean numerators. -/
  dataMean : ℕ
  /-- Number of labels. -/
  labels : ℕ

/-- Decode the words used by the reconstruction and chooser. -/
def layout (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let f j := m (frame+j)
  ⟨f 6,f 7,f 8,f 9,f 11,f 49,f 50,f 51,f 52,f 53,f 56⟩

/-- A persistent sparse-list insertion in the natural memory model. -/
def push (m : ℕ → ℕ) (heads nodes ordinal cell dir other width : ℕ) : ℕ → ℕ :=
  let b := nodes+ordinal*4
  let h := heads+cell
  Function.update (Function.update (Function.update (Function.update
    (Function.update m b (m h)) (b+1) dir) (b+2) other) (b+3) width) h (ordinal+1)

/-- Working memory and the two original total volumes. -/
structure Acc where
  /-- Sparse directory in ordinary addressed memory. -/
  mem : ℕ → ℕ
  /-- Cumulative cable volume. -/
  cableTotal : ℕ
  /-- Cumulative data volume. -/
  dataTotal : ℕ

/-- The five passes of the directory builder. -/
inductive Phase where
  | clear | cable | delivery | cableBins | dataBins
  deriving DecidableEq

/-- Number of rows scanned in each pass. -/
def Phase.count (l : Layout) : Phase → ℕ
  | .clear => l.cells
  | .cable => l.cableCount
  | .delivery => l.deliveryCount
  | .cableBins => l.labels*l.labels
  | .dataBins => l.labels

/-- One reference row, reading its actual input columns and writing only its
heads, nodes, demand, or initial means. -/
def Phase.step (p : Phase) (l : Layout) (i : ℕ) (a : Acc) : Acc :=
  let m := a.mem
  match p with
  | .clear => { a with mem := Function.update (Function.update m (l.heads+i) 0) (l.data+i) 0 }
  | .cable =>
    let b := l.cables+i*3
    let x := m b
    let y := m (b+1)
    let d := m (b+2)
    let m' := push m l.heads l.nodes (i*2) x 0 y d
    if x = y then a else { a with mem := push m' l.heads l.nodes (i*2+1) y 1 x d, cableTotal := a.cableTotal+d }
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+m (b+4)
    let d := m (b+6)
    { a with mem := Function.update m dest (m dest+d), dataTotal := a.dataTotal+d }
  | .cableBins => { a with mem := Function.update m (l.cableMean+i) a.cableTotal }
  | .dataBins => { a with mem := Function.update m (l.dataMean+i) (a.dataTotal*l.labels) }

/-- Memory and volumes after a prefix of a pass. -/
def Phase.prefix (p : Phase) (l : Layout) (a : Acc) : ℕ → Acc
  | 0 => a
  | i+1 => p.step l i (p.prefix l a i)

/-- Full addressed result including preservation outside the written locations. -/
def image (l : Layout) (m : ℕ → ℕ) : Acc :=
  ([.clear,.cable,.delivery,.cableBins,.dataBins] : List Phase).foldl
    (fun a p => p.prefix l a (p.count l)) ⟨m,0,0⟩

/-- Registers 0–17 hold the constants, addresses and dimensions during all passes. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.cables | 7 => l.cableCount | 8 => l.deliveries | 9 => l.deliveryCount
  | 10 => l.cells | 11 => l.heads | 12 => l.nodes | 13 => l.data
  | 14 => l.cableMean | 15 => l.dataMean | 16 => l.labels | 17 => l.labels*l.labels | _ => 0

/-- The physical registers and memory agree with the sparse directory and its totals. -/
def Ready (l : Layout) (a : Acc) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 18 → z.reg j = l.param j.val) ∧
    z.reg 18 = a.cableTotal ∧ z.reg 19 = a.dataTotal ∧ z.mem = a.mem

/-- Load the actual public frame and initialize both volumes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 11,readFrame 11 62 63 49,readFrame 12 62 63 50,readFrame 13 62 63 51,
  readFrame 14 62 63 52,readFrame 15 62 63 53,readFrame 16 62 63 56,.binary .mul 17 16 16,
  .copy 18 0,.copy 19 0]

/-- Prepend the node with ordinal in register 25 to the incidence list of `cell`. -/
def insertNode (cell other dir : Reg) : Code := .block [
  .binary .add 26 11 cell,.load 27 26,.binary .mul 28 25 4,.binary .add 28 12 28,
  .store 28 27,.binary .add 28 28 1,.store 28 dir,.binary .add 28 28 1,.store 28 other,
  .binary .add 28 28 1,.store 28 24,.binary .add 29 25 1,.store 26 29]

/-- Native calculation for one compressed descriptor or initial bin. -/
def Phase.row : Phase → Code
  | .clear => .block [.binary .add 21 11 20,.store 21 0,.binary .add 21 13 20,.store 21 0]
  | .cable => .block [
    .binary .mul 21 20 3,.binary .add 21 6 21,.load 22 21,.binary .add 21 21 1,
    .load 23 21,.binary .add 21 21 1,.load 24 21,.ifEq 22 23 .nop (.block [.binary .mul 25 20 2,
      insertNode 22 23 0,.binary .add 25 25 1,insertNode 23 22 1,.binary .add 18 18 24])]
  | .delivery => .block [
    .binary .mul 21 20 5,.binary .add 21 8 21,.binary .add 21 21 4,.load 22 21,
    .binary .add 21 21 2,.load 24 21,.binary .add 26 13 22,.load 27 26,
    .binary .add 27 27 24,.store 26 27,.binary .add 19 19 24]
  | .cableBins => .block [.binary .add 21 14 20,.store 21 18]
  | .dataBins => .block [.binary .add 21 15 20,.binary .mul 24 19 16,.store 21 24]

/-- Register that holds a pass's length. -/
def Phase.boundReg : Phase → Reg
  | .clear => 10 | .cable => 7 | .delivery => 9 | .cableBins => 17 | .dataBins => 16

/-- One pass is a zero-initialized counted loop with a single cursor advance per row. -/
def Phase.scan (p : Phase) : Code := .seq (.constant 20 0)
  (.whileLt 20 p.boundReg (.seq p.row (.binary .add 20 20 1)))

/-- Fixed program that initializes the adjacency, per-cell loads and means. -/
def program : Code := .block [setup,Phase.clear.scan,Phase.cable.scan,Phase.delivery.scan,
  Phase.cableBins.scan,Phase.dataBins.scan]

/-- Initialization never branches nondeterministically or calls a private macro. -/
theorem program_deterministic : program.deterministic = true := by decide

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISARowAccum
section
/-! # Counting the selected directions of one physical cube packet

The selector supplies one directed edge per slot. A word encodes its vertex
followed by its direction in mixed radix, so its remainder modulo the cube
dimension is the candidate cut. Each slot causes one increment by the edge
width in the contiguous row array, irrespective of the size of the tensor table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RowAccum

open RoutingISA VPVNP.BurstRAM VPVNP.MotifBase Physical
open scoped BigOperators

/-- The physical edge-width sum in a direction is the sum of selector slots in that direction. -/
theorem packet_direction_sum {n d blocks h K : ℕ} (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (j : Fin (n+1)) :
    crossCount b s select (.inl p) j = ∑ k : Fin h, if ((select p).2 k).2 = j then s else 0 := by
  classical
  simp only [crossCount,payload]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨v,c⟩ := (select p).2 k
  by_cases eq : c = j
  · subst c
    simp [onEdge]
  · simp [onEdge, Ne.symm eq,eq]

/-- RAM image after the first `i` selected directions have been tallied. -/
def packetImage (original : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i a : ℕ) : ℕ :=
  original a + ∑ k ∈ Finset.range i, if a = base + dir k then width else 0

private theorem packetImage_succ (old : ℕ → ℕ) (base width : ℕ) (dir : ℕ → ℕ) (i : ℕ) :
    Function.update (packetImage old base width dir i) (base+dir i)
      (packetImage old base width dir i (base+dir i) + width) =
      packetImage old base width dir (i+1) := by
  funext a
  by_cases eq : a = base+dir i <;>
    simp [packetImage,eq,Finset.sum_range_succ,Nat.add_assoc]

/-- The final RAM image adds exactly the physical packet's contribution in each candidate cut. -/
theorem packetImage_crossCount {n d blocks K h : ℕ} (b s base : ℕ)
    (select : Packet n d blocks → Selector n K h) (p : Packet n d blocks) (old dir : ℕ → ℕ)
    (digits : ∀ k : Fin h, dir k = ((select p).2 k).2.val) (j : Fin (n+1)) :
    packetImage old base s dir h (base+j) = old (base+j) + crossCount b s select (.inl p) j := by
  rw [packet_direction_sum, packetImage, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [digits, Nat.add_left_cancel_iff, Fin.val_inj]
  split <;> split <;> simp_all

/-- A fixed packet step. Registers 45–49 contain row base, dimension, selector base,
slot count and width. The cursor is 50, and 55 holds one. -/
def packetStep : RoutingISA.Code := .block [
  .binary .add 51 47 50, .load 52 51, .binary .mod 52 52 46,
  .binary .add 53 45 52, .load 54 53, .binary .add 54 54 49, .store 53 54,
  .binary .add 50 50 55]

/-- Initialize the two private loop registers and tally every selected slot. -/
def packetLoop : RoutingISA.Code := .seq (.block [.constant 50 0,.constant 55 1])
  (.whileLt 50 48 packetStep)

private def packetReady (base dim src count width : ℕ) (z : NatState) : Prop :=
  z.reg 45 = base ∧ z.reg 46 = dim ∧ z.reg 47 = src ∧ z.reg 48 = count ∧ z.reg 49 = width

private theorem packetReady_keep {base dim src count width : ℕ} {z : NatState} {c : RoutingISA.Code}
    (hz : packetReady base dim src count width z) (hc : c.protects 50 = true) (env : Arg → ℕ) :
    packetReady base dim src count width (c.fixedEval env z) := by
  obtain ⟨a,b,d,e,f⟩ := hz
  exact ⟨(c.fixedEval_protected env z hc 45 (by decide)).trans a,
    (c.fixedEval_protected env z hc 46 (by decide)).trans b,
    (c.fixedEval_protected env z hc 47 (by decide)).trans d,
    (c.fixedEval_protected env z hc 48 (by decide)).trans e,
    (c.fixedEval_protected env z hc 49 (by decide)).trans f⟩

/-- The actual packet fragment reads every compact edge ordinal and writes its width to
the corresponding candidate total. It leaves every other address intact. -/
theorem packetLoop_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base dim src count width : ℕ)
    (rb : (r 45).val = base) (rd : (r 46).val = dim) (rs : (r 47).val = src)
    (rc : (r 48).val = count) (rwth : (r 49).val = width)
    (hd : 0 < dim) (room : base+dim ≤ 2^w) (inputs : src+count ≤ 2^w)
    (disjoint : src+count ≤ base ∨ base+dim ≤ src)
    (fit : ∀ j < dim, readings m (base+j) + count*width < 2^w) :
    BoundedRun pub macros packetLoop r m (9*count+3) (fun z =>
      z.mem = packetImage (readings m) base width (fun k => (m (src+k)).val % dim) count) := by
  let old := readings m
  let dir k := (m (src+k)).val % dim
  let image := packetImage old base width dir
  let P i z := packetReady base dim src count width z ∧ z.reg 50 = i ∧ z.reg 55 = 1 ∧ z.mem = image i
  have dlt (i) : dir i < dim := Nat.mod_lt _ hd
  have oneFit : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt (rd ▸ (r 46).isLt)
  have regs i z (hz : P i z) : z.reg 50 = i ∧ z.reg 48 = count := ⟨hz.2.1,hz.1.2.2.2.1⟩
  have step (i : ℕ) (hi : i < count) (t : Bank w) (mt : Memory w) (hp : P i (.ofWords t mt)) :
      BoundedRun pub macros packetStep t mt 8 (P (i+1)) := by
    let z := NatState.ofWords t mt
    have hz : packetReady base dim src count width z := hp.1
    obtain ⟨b,d,s,_,v⟩ := hz
    have idx : z.reg 50 = i := hp.2.1
    have one : z.reg 55 = 1 := hp.2.2.1
    have mem : z.mem = image i := hp.2.2.2
    have no (k : ℕ) : src+i ≠ base+dir k := by have := dlt k; omega
    have input : z.mem (src+i) = (m (src+i)).val := by simp [mem,image,packetImage,no,old,readings]
    have da : z.mem (src+i) % dim = dir i := congrArg (· % dim) input
    have acc : z.mem (base+dir i) + width < 2^w := by
      have le : ∑ k ∈ Finset.range i, (if base+dir i = base+dir k then width else 0) ≤ i*width := by
        simpa using Finset.sum_le_sum (s := Finset.range i)
          (g := fun _ => width) (f := fun k => if base+dir i = base+dir k then width else 0)
          (fun _ _ => by split <;> omega)
      have mul := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at mul
      have cap := fit _ (dlt i)
      change readings m _ + _ < _ at cap
      rw [mem]
      change readings m _ + _ + width < _
      omega
    have aFit : src+i < 2^w := by omega
    have bFit : base+dir i < 2^w := by have := dlt i; omega
    have iFit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (rc ▸ (r 48).isLt)
    have safe : packetStep.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [packetStep, RoutingISA.Code.block,RoutingISA.Code.fixedSafe,
        RoutingISA.Code.fixedEval,RoutingISA.Code.safeReadOnly,RoutingISA.Code.evalNat,
        addressOpFits,addressOp,b,d,s,v,idx,one,da,hd,aFit,bFit,acc,iFit]
    apply (packetStep.runFixed pub macros t mt safe).mono (by decide)
    rintro y rfl
    change P (i+1) (packetStep.fixedEval (readings pub) z)
    refine ⟨packetReady_keep hp.1 (by decide) _,?_,?_,?_⟩
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,idx,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,one]
    · simp (config := {decide := true}) [packetStep, RoutingISA.Code.block, RoutingISA.Code.fixedEval,
        RoutingISA.Code.evalNat,addressOp,b,d,s,v,idx,da]
      rw [mem]
      exact packetImage_succ ..
  let init := RoutingISA.Code.block [.constant 50 0,.constant 55 1]
  have ready : packetReady base dim src count width (.ofWords r m) := ⟨rb,rd,rs,rc,rwth⟩
  have run := (init.runFixed pub macros r m (by
    simp [init, RoutingISA.Code.block, RoutingISA.Code.fixedSafe, RoutingISA.Code.safeReadOnly,oneFit])).seq
    (b := .whileLt 50 48 packetStep) (t := (count-0)*(8+1)+1) (Q := P count)
    (fun t mt eq => run_counted_loop pub macros 50 48 packetStep count 8 P regs step 0 (by omega) t mt (by
      rw [eq]
      refine ⟨packetReady_keep ready (by decide) _,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [init,RoutingISA.Code.block,RoutingISA.Code.fixedEval,
          RoutingISA.Code.evalNat,image,old,NatState.ofWords]
      funext a
      simp [packetImage]))
  exact run.mono (by change 2+(count-0)*(8+1)+1 ≤ _; omega) fun _ hz => hz.2.2.2

end Cube.RowAccum

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals
section
/-! # Native construction of the cube declaration's column totals

The two counted loops sum the actual claimed row words and store one total
per coordinate. A column accumulator occupies one register; the claimed
row array is preserved. These totals subsequently undergo the least-minimum
check and are derived entirely from the decoded common declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Prefix of the `j`-th column in the row-major claimed table. -/
def sumAt (mem : ℕ → ℕ) (base dim j k : ℕ) : ℕ :=
  ∑ l ∈ range k, mem (base+l*dim+j)

/-- Shared memory after storing the first `columns` totals. -/
def image (mem : ℕ → ℕ) (base target dim rows columns : ℕ) (x : ℕ) :=
  if target ≤ x ∧ x < target+columns then sumAt mem base dim (x-target) rows else mem x

private theorem store_image (mem : ℕ → ℕ) (base target dim rows j : ℕ) :
    Function.update (image mem base target dim rows j) (target+j) (sumAt mem base dim j rows) =
      image mem base target dim rows (j+1) := by
  funext x
  by_cases he : x = target+j
  · subst x
    simp [image]
  · rw [Function.update_of_ne he]
    have same : (target ≤ x ∧ x < target+j) ↔ (target ≤ x ∧ x < target+(j+1)) := by omega
    simp only [image, same]

/-- Setup for scanning the dense table in column order. -/
def init : Code := .block [.constant 36 1, .constant 37 0]

/-- Reset the row cursor and the column accumulator. -/
def beginColumn : Code := .block [.constant 38 0, .constant 39 0]

/-- Read a single claimed row word and add it to the running column sum. -/
def entry : Code := .block [.binary .mul 40 38 32, .binary .add 40 30 40,
  .binary .add 40 40 37, .load 41 40, .binary .add 39 39 41, .binary .add 38 38 36]

/-- Write a completed column and advance the coordinate cursor. -/
def endColumn : Code := .block [.binary .add 40 31 37, .store 40 39, .binary .add 37 37 36]

/-- One column visits exactly the row count stored in register 33. -/
def column : Code := .seq beginColumn (.seq (.whileLt 38 33 entry) endColumn)

/-- Native table pass, given claimed and total bases in 30 and 31, dimension in
32, and row count in 33. -/
def program : Code := .seq init (.whileLt 37 32 column)

/-- The exact upper bound from the loop guards, arithmetic, probes, and stores. -/
def cost (dim rows : ℕ) : ℕ := 3+dim*(7*rows+7)

def ready (base target dim rows : ℕ) (z : NatState) :=
  z.reg 30 = base ∧ z.reg 31 = target ∧ z.reg 32 = dim ∧ z.reg 33 = rows ∧ z.reg 36 = 1

private theorem ready_keep {base target dim rows : ℕ} {z : NatState} {c : Code} (env : Arg → ℕ)
    (h : ready base target dim rows z) (pr : c.protects 37 = true) :
    ready base target dim rows (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected _ z pr 30 (by decide)).trans h.1,
    (c.fixedEval_protected _ z pr 31 (by decide)).trans h.2.1,
    (c.fixedEval_protected _ z pr 32 (by decide)).trans h.2.2.1,
    (c.fixedEval_protected _ z pr 33 (by decide)).trans h.2.2.2.1,
    (c.fixedEval_protected _ z pr 36 (by decide)).trans h.2.2.2.2⟩

/-- Execute the complete sparse public header pass. Every claimed word is
read exactly once and each returned total is the corresponding mathematical
column sum, including when the column or row count is zero. -/
theorem run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base target dim rows cap : ℕ)
    (rb : (r 30).val = base) (rt : (r 31).val = target) (rd : (r 32).val = dim)
    (rr : (r 33).val = rows) (one : 1 < 2^w)
    (srcRoom : base+rows*dim ≤ 2^w) (dstRoom : target+dim ≤ 2^w)
    (sep : base+rows*dim ≤ target ∨ target+dim ≤ base)
    (wordRoom : rows*cap < 2^w)
    (bounded : ∀ j < dim, ∀ k < rows, readings m (base+k*dim+j) ≤ cap) :
    BoundedRun pub mac program r m (cost dim rows) fun z =>
      z.mem = image (readings m) base target dim rows dim := by
  let sums := sumAt (readings m) base dim
  let img := image (readings m) base target dim rows
  let P j z := ready base target dim rows z ∧ z.reg 37 = j ∧ z.mem = img j
  have preg j z (h : P j z) : z.reg 37 = j ∧ z.reg 32 = dim := ⟨h.2.1,h.1.2.2.1⟩
  have pstep j (hj : j < dim) (u : Bank w) (mm : Memory w) (hz : P j (.ofWords u mm)) :
      BoundedRun pub mac column u mm (7*rows+6) (P (j+1)) := by
    let Q k z := P j z ∧ z.reg 38 = k ∧ z.reg 39 = sums j k
    have qreg k z (h : Q k z) : z.reg 38 = k ∧ z.reg 33 = rows := ⟨h.2.1,h.1.1.2.2.2.1⟩
    have qstep k (hk : k < rows) (v : Bank w) (mv : Memory w) (hq : Q k (.ofWords v mv)) :
        BoundedRun pub mac entry v mv 6 (Q (k+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,h38,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have stride : k*dim+j < rows*dim :=
        (Nat.add_lt_add_left hj _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right dim hk)
      have addr : base+k*dim+j < 2^w := by omega
      have keep : img j (base+k*dim+j) = readings m (base+k*dim+j) := by
        unfold img image
        rw [ite_eq_right (by omega)]
      have load : (NatState.ofWords v mv).mem (base+k*dim+j) = readings m (base+k*dim+j) := (congrFun hm _).trans keep
      have next : sums j (k+1) = sums j k + readings m (base+k*dim+j) := sum_range_succ ..
      have sumFit : sums j (k+1) < 2^w := by
        calc
          _ ≤ ∑ _ ∈ range (k+1), cap :=
            sum_le_sum fun l hl => bounded j hj l ((mem_range.mp hl).trans_le hk)
          _ = (k+1)*cap := by simp
          _ ≤ rows*cap := Nat.mul_le_mul_right cap hk
          _ < _ := wordRoom
      have safe : entry.fixedSafe w (readings pub) z := by
        have vfit : k+1 < 2^w := Nat.lt_of_le_of_lt hk (rr ▸ (r 33).isLt)
        simp (config := {decide := true}) [entry,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h30,h32,h36,h37,h38,h39,load]
        omega
      apply (entry.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),
        (entry.fixedEval_protected _ z (by decide : entry.protects 38 = true) 37 (by decide)).trans h37,hm⟩,?_,?_⟩ <;>
        simp (config := {decide := true}) [entry,Code.block,Code.fixedEval,Code.evalNat,addressOp,
          h30,h32,h36,h37,h38,h39,load,next]
    have start := beginColumn.runFixed pub mac u mm (by
      simp [beginColumn,Code.block,Code.fixedSafe,Code.safeReadOnly])
    have initQ (v : Bank w) (mv : Memory w) (h : NatState.ofWords v mv =
        beginColumn.fixedEval (readings pub) (.ofWords u mm)) : Q 0 (.ofWords v mv) := by
      rw [h]
      refine ⟨⟨ready_keep _ hz.1 (by decide),
        (beginColumn.fixedEval_protected _ _ (by decide : beginColumn.protects 38 = true) 37 (by decide)).trans hz.2.1,
        hz.2.2⟩,?_,?_⟩ <;> simp (config := {decide := true}) [beginColumn,Code.block,Code.fixedEval,Code.evalNat,sums,sumAt]
    have finish (v : Bank w) (mv : Memory w) (hq : Q rows (.ofWords v mv)) :
        BoundedRun pub mac endColumn v mv 3 (P (j+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,_,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have safe : endColumn.fixedSafe w (readings pub) z := by
        have inc : j+1 < 2^w := Nat.lt_of_le_of_lt hj (rd ▸ (r 32).isLt)
        simp (config := {decide := true}) [endColumn,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h31,h36,h37]
        omega
      apply (endColumn.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),?_,?_⟩
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h36,h37]
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h31,h37,h39,hm,
          img,sums,store_image]
    have stage := start.seq fun v mv hh => (run_counted_loop pub mac 38 33 entry rows 6 Q qreg qstep 0
      (Nat.zero_le _) v mv (initQ v mv hh)).seq finish
    exact stage.mono (by change 2+((rows-0)*(6+1)+1+3) ≤ _; omega) fun _ h => h
  have initial := init.runFixed pub mac r m (by
    change 1 < 2^w ∧ 0 < 2^w
    omega)
  have p0 (u : Bank w) (mm : Memory w) (he : NatState.ofWords u mm = init.fixedEval (readings pub) (.ofWords r m)) :
      P 0 (.ofWords u mm) := by
    rw [he]
    refine ⟨?_,?_,?_⟩
    · simp (config := {decide := true}) [ready,init,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,rb,rt,rd,rr]
    · simp (config := {decide := true}) [init,Code.block,Code.fixedEval,Code.evalNat]
    · funext x
      simp [init,Code.block,Code.fixedEval,Code.evalNat,img,image,NatState.ofWords]
  have stage := initial.seq fun u mm he => run_counted_loop pub mac 37 32 column dim (7*rows+6) P
    preg pstep 0 (Nat.zero_le _) u mm (p0 u mm he)
  exact stage.mono (by unfold cost; change 2+((dim-0)*(7*rows+6+1)+1) ≤ _; rw [Nat.sub_zero]; exact le_of_eq (by ring)) fun _ h => h.2.2

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedFilter
section
/-! # Native validity tests for packet and singleton row counters

The fixed dimension is unrolled in the instruction table. Packet trials check
that the two symbols in each remaining digit increase. Singleton trials first
compare the grouping symbols and then the remaining endpoint digits. Neither
scan allocates or touches shared memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Every pair digit in the remaining packet label has increasing symbols. -/
abbrev strictDigits (n d x : ℕ) : Prop :=
  ∀ j : Fin n, let v := x / (d*d)^j.val % (d*d)
               v / d < v % d

/-- The two remaining endpoint labels share a symbol. -/
abbrev commonDigits (n d x y : ℕ) : Prop :=
  ∃ j : Fin n, x / d^j.val % d = y / d^j.val % d

/-- The packet filter reads exactly the other-coordinate fields of the owned
mixed-radix counter. -/
theorem strictDigits_iff_trial {n d blocks : ℕ} (t : Fin (packetTrials n d blocks)) :
    strictDigits n d (t.val / blocks / 2) ↔ packetTrialValid t := by
  apply forall_congr' fun j => ?_
  change _ ↔ ((packetDigits n d blocks t).1.1 j).1.val < ((packetDigits n d blocks t).1.1 j).2.val
  rw [((packetDigits_values t).2.2 j).1, ((packetDigits_values t).2.2 j).2]

/-- The singleton test combines equality at the grouping coordinate with
agreement among the candidate's remaining source and destination digits. -/
theorem commonDigits_iff_trial {n d : ℕ} (i : Fin (n+1)) (a b : Fin d)
    (t : Fin (singlePairTrials n d)) :
    (a.val = b.val ∨ commonDigits n d (t.val / d^n) (t.val % d^n)) ↔
      singleTrialValid i a b t := by
  rw [singleTrialValid_iff, Fin.ext_iff]
  apply or_congr_right
  apply exists_congr fun j => ?_
  rw [Fin.ext_iff, (singleOtherLabels_values t j).1, (singleOtherLabels_values t j).2]

private theorem strict_succ (n d x : ℕ) :
    strictDigits (n+1) d x ↔ x % (d*d) / d < x % (d*d) % d ∧ strictDigits n d (x / (d*d)) := by
  unfold strictDigits
  rw [Fin.forall_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

private theorem common_succ (n d x y : ℕ) :
    commonDigits (n+1) d x y ↔ x%d = y%d ∨ commonDigits n d (x/d) (y/d) := by
  unfold commonDigits
  rw [Fin.exists_fin_succ]
  simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

def packetStep : Code := .block [
  .binary .mod 41 29 11, .binary .div 29 29 11, .binary .div 42 41 10, .binary .mod 43 41 10]

/-- Set register 40 to one iff every remaining packet symbol pair increases. -/
def packetFilter : ℕ → Code
  | 0 => .copy 40 1
  | n+1 => .seq packetStep (.ifLt 42 43 (packetFilter n) (.copy 40 0))

def singleStep : Code := .block [
  .binary .mod 41 29 10, .binary .mod 42 30 10, .binary .div 29 29 10, .binary .div 30 30 10]

def singleTail : ℕ → Code
  | 0 => .copy 40 0
  | n+1 => .seq singleStep (.ifEq 41 42 (.copy 40 1) (singleTail n))

/-- Set register 40 to one iff the endpoint labels share a coordinate. -/
def singleFilter (n : ℕ) : Code := .ifEq 14 15 (.copy 40 1) (singleTail n)

/-- The complete packet test has a linear opcode count. -/
theorem packetFilter_slots (n : ℕ) : (packetFilter n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + (packetFilter n).slots + 1) = _; omega

private theorem singleTail_slots (n : ℕ) : (singleTail n).slots = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => change 4 + (1 + 1 + (singleTail n).slots) = _; omega

/-- The complete singleton test has a linear opcode count. -/
theorem singleFilter_slots (n : ℕ) : (singleFilter n).slots = 6*n+3 := by
  change 1+1+(singleTail n).slots = _
  rw [singleTail_slots]
  omega

/-- The packet filter preserves all low registers, including the packet base,
orientation, and global index returned by address preparation. -/
theorem packetFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (packetFilter n).protects k = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.protects, *] <;> omega

private theorem singleTail_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleTail n).protects k = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.protects, *] <;> omega

/-- Both prepared endpoint addresses survive the singleton test. -/
theorem singleFilter_protects (n : ℕ) {k : ℕ} (hk : k ≤ 29) : (singleFilter n).protects k = true := by
  simp [singleFilter, Code.protects, singleTail_protects n hk]
  omega

/-- The packet test has one deterministic control path on each register bank. -/
theorem packetFilter_deterministic (n : ℕ) : (packetFilter n).deterministic = true := by
  induction n <;> simp [packetFilter, packetStep, Code.block, Code.deterministic, *]

private theorem singleTail_deterministic (n : ℕ) : (singleTail n).deterministic = true := by
  induction n <;> simp [singleTail, singleStep, Code.block, Code.deterministic, *]

/-- The singleton test has one deterministic control path on each register bank. -/
theorem singleFilter_deterministic (n : ℕ) : (singleFilter n).deterministic = true := by
  simp [singleFilter, Code.deterministic, singleTail_deterministic]

private theorem packet_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d) (h11 : z.reg 11 = d*d)
    (hx : z.reg 29 = x) (hd : 0 < d) :
    (packetFilter n).fixedSafe w env z ∧
      ((packetFilter n).fixedEval env z).reg 40 = (if strictDigits n d x then 1 else 0) ∧
      ((packetFilter n).fixedEval env z).mem = z.mem := by
  induction n generalizing x z with
  | zero => simp [packetFilter, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h1]
  | succ n ih =>
    let t := packetStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      packetStep.fixedEval_protected env z (by decide) j hj
    have safe : packetStep.fixedSafe w env z := by
      simp (config := {decide := true}) [packetStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10,h11, hd, Nat.mul_pos hd hd]
    have fields : t.reg 29 = x/(d*d) ∧ t.reg 42 = x%(d*d)/d ∧ t.reg 43 = x%(d*d)%d := by
      simp (config := {decide := true}) [t,packetStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,h10,h11]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) ((keep 11 (by decide)).trans h11) fields.1
    change (packetStep.fixedSafe w env z ∧
        (if t.reg 42 < t.reg 43 then (packetFilter n).fixedSafe w env t else True)) ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).reg 40 = _ ∧
      (if t.reg 42 < t.reg 43 then (packetFilter n).fixedEval env t else
        (Code.copy 40 0).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.1, fields.2.2]
    by_cases h : x%(d*d)/d < x%(d*d)%d
    · simpa only [strict_succ, h, ite_true, true_and] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))
    · simp only [strict_succ, h, ite_false, false_and, safe, and_true, Code.fixedEval,
        Code.evalNat, Function.update_self, (keep 0 (by decide)).trans h0, hm]

private theorem single_correct {w : ℕ} (env : Arg → ℕ) (n : ℕ) (z : NatState) {d x y : ℕ}
    (h0 : z.reg 0 = 0) (h1 : z.reg 1 = 1) (h10 : z.reg 10 = d)
    (hx : z.reg 29 = x) (hy : z.reg 30 = y) (hd : 0 < d) :
    (singleTail n).fixedSafe w env z ∧
      ((singleTail n).fixedEval env z).reg 40 = (if commonDigits n d x y then 1 else 0) ∧
      ((singleTail n).fixedEval env z).mem = z.mem := by
  induction n generalizing x y z with
  | zero => simp [singleTail, Code.fixedSafe, Code.safeReadOnly, Code.fixedEval, Code.evalNat, h0]
  | succ n ih =>
    let t := singleStep.fixedEval env z
    have keep (j : Reg) (hj : j.val < 29) : t.reg j = z.reg j :=
      singleStep.fixedEval_protected env z (by decide) j hj
    have safe : singleStep.fixedSafe w env z := by
      simp (config := {decide := true}) [singleStep, Code.block, Code.fixedSafe, Code.safeReadOnly,
        Code.fixedEval, Code.evalNat, addressOpFits, h10, hd]
    have fields : t.reg 29 = x/d ∧ t.reg 30 = y/d ∧ t.reg 41 = x%d ∧ t.reg 42 = y%d := by
      simp (config := {decide := true}) [t,singleStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,hx,hy,h10]
    have tail := ih t ((keep 0 (by decide)).trans h0) ((keep 1 (by decide)).trans h1)
      ((keep 10 (by decide)).trans h10) fields.1 fields.2.1
    change (singleStep.fixedSafe w env z ∧
        (if t.reg 41 = t.reg 42 then True else (singleTail n).fixedSafe w env t)) ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).reg 40 = _ ∧
      (if t.reg 41 = t.reg 42 then (Code.copy 40 1).fixedEval env t else
        (singleTail n).fixedEval env t).mem = _
    have hm : t.mem = z.mem := rfl
    rw [fields.2.2.1, fields.2.2.2]
    by_cases h : x%d = y%d
    · simp [h, safe, common_succ, Code.fixedEval, Code.evalNat, (keep 1 (by decide)).trans h1, hm]
    · simpa [h, common_succ, hm] using And.intro (And.intro safe tail.1)
        (And.intro tail.2.1 (tail.2.2.trans hm))

/-- Run the native packet filter at word width `w`. The divisor hypotheses
are the only arithmetic guards. All memory and all registers below 29 survive. -/
theorem packetFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d x : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r11 : readings s 11 = d*d) (r29 : readings s 29 = x) (hd : 0 < d) :
    BoundedRun pub macros (packetFilter n) s m (6*n+1) (fun z =>
      z.reg 40 = (if strictDigits n d x then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := packet_correct (w := w) (readings pub) n st r0 r1 r10 r11 r29 hd
  apply ((packetFilter n).runFixed pub macros s m hc.1).mono (packetFilter_slots n).le
  rintro z rfl
  exact ⟨hc.2.1, (packetFilter n).fixedEval_protected _ st (packetFilter_protects n le_rfl), hc.2.2⟩

/-- Run the native singleton filter on the fixed ordered row and the two
remaining labels. The full prepared endpoints and memory survive. -/
theorem singleFilter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (n : ℕ) {d a b x y : ℕ}
    (r0 : readings s 0 = 0) (r1 : readings s 1 = 1) (r10 : readings s 10 = d)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b)
    (r29 : readings s 29 = x) (r30 : readings s 30 = y) (hd : 0 < d) :
    BoundedRun pub macros (singleFilter n) s m (6*n+3) (fun z =>
      z.reg 40 = (if a = b ∨ commonDigits n d x y then 1 else 0) ∧
      (∀ j : Reg, j.val < 29 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hc := single_correct (w := w) (readings pub) n st r0 r1 r10 r29 r30 hd
  have rg14 : st.reg 14 = a := r14
  have rg15 : st.reg 15 = b := r15
  have safe : (singleFilter n).fixedSafe w (readings pub) st := by
    by_cases h : a = b <;> simp [singleFilter,Code.fixedSafe,Code.safeReadOnly,rg14,rg15,h,hc.1]
  apply ((singleFilter n).runFixed pub macros s m safe).mono (singleFilter_slots n).le
  rintro z rfl
  refine ⟨?_,(singleFilter n).fixedEval_protected _ st (singleFilter_protects n le_rfl),?_⟩
  · have rg1 : st.reg 1 = 1 := r1
    change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).reg 40 = _
    by_cases h : a = b <;> simp [rg14,rg15,h,hc.2.1, Code.fixedEval, Code.evalNat,rg1]
  · change (if st.reg 14 = st.reg 15 then (Code.copy 40 1).fixedEval _ st else
      (singleTail n).fixedEval _ st).mem = _
    rw [rg14,rg15]
    split
    · rfl
    · exact hc.2.2

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedAddress
section
/-! # Native address preparation on one local packet trial

The unmodified low registers carry the alphabet, grouping-coordinate power,
block count, two ordered symbols, bank stride, base, and local cursor. The
fragment returns the packet base in register 24, its orientation in 25,
its stable index in 26 and its other-coordinate digit string in 29.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Prepare the packet index and bank address from the current owned-row cursor. -/
def preparePacket : Code := .block [
  .binary .mod 28 18 13, .binary .div 29 18 13,
  .binary .mod 25 29 2, .binary .div 29 29 2,
  .binary .mul 30 14 10, .binary .add 30 30 15,
  .binary .mod 31 29 12, .binary .div 32 29 12,
  .binary .mul 32 11 32, .binary .add 32 30 32, .binary .mul 32 12 32,
  .binary .add 26 31 32, .binary .mul 26 26 2, .binary .add 26 26 25,
  .binary .mul 26 26 13, .binary .add 26 26 28, .binary .mul 24 26 16,
  .binary .add 24 17 24]

private theorem partsFit {w d place blocks lo hi t stride base : ℕ}
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi t * stride < 2^w) :
    let x := t / blocks / 2
    let v := lo*d+hi
    let y := d*d*(x/place)
    let z := place*(v+y)
    let a := x%place+z
    let o := a*2+t/blocks%2
    let k := o*blocks+t%blocks
    lo*d < 2^w ∧ v < 2^w ∧ y < 2^w ∧ v+y < 2^w ∧ z < 2^w ∧
      a < 2^w ∧ a*2 < 2^w ∧ o < 2^w ∧ o*blocks < 2^w ∧ k < 2^w ∧ k*stride < 2^w := by
  dsimp only
  unfold trialPacketIndex insertDigit at bound
  have left (x y : ℕ) (hy : 0 < y) : x ≤ x*y := Nat.le_mul_of_pos_right _ hy
  have right (x y : ℕ) (hy : 0 < y) : x ≤ y*x := Nat.le_mul_of_pos_left _ hy
  generalize hx : t / blocks / 2 = x at *
  generalize hq : d*d*(x/place) = y at *
  generalize ho : t/blocks%2 = o at *
  generalize hr : t%blocks = r at *
  have h₁ := left (((x%place+place*(lo*d+hi+y))*2+o)*blocks+r) stride hs
  have h₂ := left ((x%place+place*(lo*d+hi+y))*2+o) blocks hb
  have h₃ := right (lo*d+hi+y) place hp
  omega

/-- The eighteen native operations return the global packet address and retain
the registers below 24 and the entire memory. The single allocation bound covers
all products and sums in the calculation. -/
theorem preparePacket_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place blocks lo hi trial stride base : ℕ}
    (r2 : readings s 2 = 2) (r10 : readings s 10 = d) (r11 : readings s 11 = d*d)
    (r12 : readings s 12 = place) (r13 : readings s 13 = blocks)
    (r14 : readings s 14 = lo) (r15 : readings s 15 = hi)
    (r16 : readings s 16 = stride) (r17 : readings s 17 = base) (r18 : readings s 18 = trial)
    (hp : 0 < place) (hb : 0 < blocks) (hs : 0 < stride)
    (bound : base + trialPacketIndex d place blocks lo hi trial * stride < 2^w) :
    BoundedRun pub macros preparePacket s m 18 (fun z =>
      let k := trialPacketIndex d place blocks lo hi trial
      z.reg 24 = base+k*stride ∧ z.reg 25 = trial/blocks%2 ∧ z.reg 26 = k ∧
      z.reg 29 = trial/blocks/2 ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let st := NatState.ofWords s m
  have fit := partsFit hp hb hs bound
  dsimp only at fit
  have safe : preparePacket.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r2,r10,r11,r12,r13,r14,r15,r16,r17,r18, hp, hb]
    unfold trialPacketIndex insertDigit at bound
    tauto
  apply (preparePacket.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => preparePacket.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [preparePacket, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,
      trialPacketIndex, insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAOwnedEndpoints
section
/-! # Native endpoint addresses of a singleton trial

The ordered row symbols are inserted into the two tail addresses before the
singleton filter tests the pair. These are exactly the public base-`d` codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Both native endpoint addresses coincide with the full public product labels
of the trial, including labels on a diagonal row. -/
theorem singleEndpointCodes {n d : ℕ} (i : Fin (n+1)) (a b : Fin d) (t : Fin (singlePairTrials n d)) :
    let u := (singleOrderedPairs i a b t).val
    (finFunctionFinEquiv u.1).val = insertDigit d (d^i.val) a.val (t.val / d^n) ∧
      (finFunctionFinEquiv u.2).val = insertDigit d (d^i.val) b.val (t.val % d^n) := by
  change (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) a
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).1))).val = _ ∧
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin d) b
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm t).2))).val = _
  rw [rank_insertNth, rank_insertNth, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Cube.Physical.Owned

namespace RoutingISA.Owned

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Insert each fixed grouping symbol into the corresponding quotient or remainder
tail. Outputs 24 and 25 are the public labels, 29 and 30 their unmodified tails. -/
def prepareSingle : Code := .block [
  .binary .div 29 18 11, .binary .mod 30 18 11,
  .binary .mod 31 29 12, .binary .div 32 29 12, .binary .mul 32 10 32,
  .binary .add 32 14 32, .binary .mul 32 12 32, .binary .add 24 31 32,
  .binary .mod 31 30 12, .binary .div 32 30 12, .binary .mul 32 10 32,
  .binary .add 32 15 32, .binary .mul 32 12 32, .binary .add 25 31 32]

private theorem digitFits {d p a t limit : ℕ} (hp : 0 < p)
    (hf : insertDigit d p a t < limit) :
    d*(t/p) < limit ∧ a+d*(t/p) < limit ∧ p*(a+d*(t/p)) < limit := by
  have := Nat.le_mul_of_pos_left (a+d*(t/p)) hp
  unfold insertDigit at hf
  omega

/-- Exact fourteen-tick preparation. Only the actual endpoint codes have to
fit; all intermediate natural products and sums then fit as well. -/
theorem prepareSingle_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {d place tails a b trial : ℕ}
    (r10 : readings s 10 = d) (r11 : readings s 11 = tails) (r12 : readings s 12 = place)
    (r14 : readings s 14 = a) (r15 : readings s 15 = b) (r18 : readings s 18 = trial)
    (hp : 0 < place) (ht : 0 < tails)
    (srcFit : insertDigit d place a (trial/tails) < 2^w)
    (dstFit : insertDigit d place b (trial%tails) < 2^w) :
    BoundedRun pub macros prepareSingle s m 14 (fun z =>
      z.reg 24 = insertDigit d place a (trial/tails) ∧
      z.reg 25 = insertDigit d place b (trial%tails) ∧ z.reg 29 = trial/tails ∧
      z.reg 30 = trial%tails ∧ (∀ j : Reg, j.val < 24 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have hs := digitFits hp srcFit
  have hd := digitFits hp dstFit
  have safe : prepareSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOp, addressOpFits, st, NatState.ofWords,
      r10,r11,r12,r14,r15,r18,hp,ht]
    unfold insertDigit at srcFit dstFit
    tauto
  apply (prepareSingle.runFixed pub macros s m safe).mono (by decide)
  intro z hz
  subst z
  refine ⟨?_,?_,?_,?_,fun j hj => prepareSingle.fixedEval_protected _ st (by decide) j hj, rfl⟩ <;>
    simp (config := {decide := true}) [prepareSingle, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, r10,r11,r12,r14,r15,r18,insertDigit]

end RoutingISA.Owned

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamNativeMinimum
section
/-! # Native first-minimum scan of the team load array

Register 3 holds the number of teams and register 6 the base address of
their loads. The scan compares in increasing team order and changes its
incumbent exactly on a strict improvement. Registers below 9 and all
shared-memory words survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the incumbent at team zero. -/
def minimumStart : Code := .block [.copy 10 0, .load 11 6, .copy 9 1]

/-- Read one candidate, update the incumbent on a strict decrease and advance. -/
def minimumStep : Code := .block [
  .binary .add 12 6 9, .load 13 12,
  .ifLt 13 11 (.block [.copy 10 9, .copy 11 13]) .nop,
  .binary .add 9 9 1]

/-- Read the full team-load array, returning its first minimizer in 10
and the minimum itself in 11. -/
def teamMinimum : Code := minimumStart.seq (.whileLt 9 3 minimumStep)

private def PrefixBest {r : ℕ} (f : Fin (r+1) → ℕ) (i : ℕ) (b : Fin (r+1)) : Prop :=
  b.val < i ∧ ∀ j : Fin (r+1), j.val < i → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem prefix_step {r i : ℕ} (f : Fin (r+1) → ℕ) {b : Fin (r+1)}
    (hi : i < r+1) (h : PrefixBest f i b) :
    PrefixBest f (i+1) (if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b) := by
  by_cases hc : f ⟨i,hi⟩ < f b
  · rw [ite_eq_left hc]
    refine ⟨Nat.lt_succ_self _, fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hj' := (h.2 j (by omega)).1
      exact ⟨hc.le.trans hj',fun hz => False.elim (hc.not_ge (hj'.trans hz))⟩
  · rw [ite_eq_right hc]
    refine ⟨h.1.trans (Nat.lt_succ_self _), fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_of_not_gt hc, fun _ => h.1.le⟩
    · exact h.2 j (by omega)

/-- Exact native cost and output of the team minimum search. -/
theorem run_teamMinimum {w r : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base : ℕ) (f : Fin (r+1) → ℕ)
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (h3 : readings s 3 = r+1)
    (h6 : readings s 6 = base) (hm : ∀ j, readings m (base+j.val) = f j)
    (hb : ∀ j : Fin (r+1), base+j.val < 2^w) :
    BoundedRun pub macros teamMinimum s m (12*(r+1)) (fun z =>
      (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧ z.mem = readings m ∧
        z.reg 10 = (firstMinimum f).val ∧ z.reg 11 = f (firstMinimum f)) := by
  let P (i : ℕ) (z : NatState) := (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧
    z.mem = readings m ∧ z.reg 9 = i ∧ ∃ b : Fin (r+1),
      z.reg 10 = b.val ∧ z.reg 11 = f b ∧ PrefixBest f i b
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = r+1 :=
    ⟨h.2.2.1, (h.1 3 (by decide)).trans h3⟩
  have step (i : ℕ) (hi : i < r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros minimumStep u mu 9 (P (i+1)) := by
    let z := NatState.ofWords u mu
    obtain ⟨hs,hm',h9,b,h10,h11,hbest⟩ := h
    change z.reg 9 = i at h9
    change z.reg 10 = b.val at h10
    change z.reg 11 = f b at h11
    have h1' : z.reg 1 = 1 := (hs 1 (by decide)).trans h1
    have h6' : z.reg 6 = base := (hs 6 (by decide)).trans h6
    have hval : z.mem (base+i) = f ⟨i,hi⟩ := (congrFun hm' (base+i)).trans (hm ⟨i,hi⟩)
    have haddr : base+i < 2^w := hb ⟨i,hi⟩
    have hR : r+1 < 2^w := h3 ▸ (show readings s 3 < _ from (s 3).isLt)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi hR
    have hsaf : minimumStep.fixedSafe w (readings pub) z := by
      by_cases hc : f ⟨i,hi⟩ < f b <;>
        simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, h1', h6', h9,h11,
          haddr,hval,inc,hc]
    apply (minimumStep.runFixed pub macros u mu hsaf).mono (by decide)
    rintro y rfl
    refine ⟨fun j hj => (minimumStep.fixedEval_protected _ z (by decide) j hj).trans (hs j hj), ?_⟩
    refine ⟨?_,?_,(if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b), ?_, ?_, prefix_step f hi hbest⟩ <;>
      by_cases hc : f ⟨i,hi⟩ < f b <;>
      simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, ← show z = NatState.ofWords u mu from rfl, h9,h10,h11,h1',h6',hm ⟨i,hi⟩,hc,
        show z.mem = readings m from hm']
  have start := minimumStart.runFixed pub macros s m (by
    simp [minimumStart, Code.block, Code.fixedSafe, Code.safeReadOnly])
  have run := start.seq (b := .whileLt 9 3 minimumStep) (t := (r+1-1)*(9+1)+1)
    (Q := P (r+1)) (fun u mu hu => run_counted_loop pub macros 9 3 minimumStep (r+1) 9
      P regs step 1 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => minimumStart.fixedEval_protected _ _ (by decide) j hj, rfl, ?_, 0, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h1]
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h0]
        · simpa (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h6] using hm 0
        · refine ⟨by simp, fun j hj => ?_⟩
          obtain rfl : j = 0 := Fin.ext (by simpa using hj)
          exact ⟨le_rfl,fun _ => le_rfl⟩))
  apply run.mono (by change 3+(r+1-1)*(9+1)+1 ≤ 12*(r+1); omega)
  rintro z ⟨hs,hm',_,b,h10,h11,hb'⟩
  have he := (firstMinimum_eq_iff f b).2
    ⟨fun j => (hb'.2 j j.isLt).1, fun j => (hb'.2 j j.isLt).2⟩
  exact ⟨hs,hm',he.symm ▸ h10, he.symm ▸ h11⟩

end Cube.TeamNative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeLabelISANodes
section
/-! # The label chooser's sparse incident-cable lists

The first word of a node is a one-based link (zero terminates a list). Its remaining
three words store the orientation relative to this cell, the other cell and the width.
Both incident lists may refer to one cable, but each fixing step scans only its own list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Oriented incident cable, viewed from the cell being fixed. -/
structure Incident where
  /-- Zero for an outgoing cable, one for an incoming cable. -/
  dir : ℕ
  /-- Ordinal of the opposite cell. -/
  other : ℕ
  /-- Number of bit wires carried by this cable. -/
  width : ℕ
deriving DecidableEq

/-- Offset of the first word at a one-based node pointer. -/
def nodeAddr (base ptr : ℕ) := base + 4 * (ptr-1)

/-- The actual links and three payload words encode this list in memory. -/
inductive Chain (m : ℕ → ℕ) (base : ℕ) : ℕ → List Incident → Prop where
  | nil : Chain m base 0 []
  | cons {ptr : ℕ} {e : Incident} {es : List Incident}
      (live : 0 < ptr) (dir : m (nodeAddr base ptr+1) = e.dir)
      (other : m (nodeAddr base ptr+2) = e.other)
      (width : m (nodeAddr base ptr+3) = e.width)
      (tail : Chain m base (m (nodeAddr base ptr)) es) : Chain m base ptr (e :: es)

/-- Registers 24 and 25 are the linked-list cursor and address scratch. Each row
loads its successor before fetching its orientation, opposite endpoint and width. -/
def readNode : Code := .block [
  .binary .sub 25 24 20, .binary .mul 25 30 25, .binary .add 25 29 25,
  .load 24 25, .binary .add 25 25 20, .load 5 25,
  .binary .add 25 25 20, .load 6 25, .binary .add 25 25 20, .load 8 25,
  .binary .add 25 21 6, .load 7 25]

/-- Registers whose contents can be replaced in a row load. -/
def rowScratch (r : Reg) : Bool := [5,6,7,8,24,25].contains r

/-- Preservation for unsigned straight-line computations, including writes to memory. -/
theorem keeps_eval {r : Reg} (c : Code) (pub : Arg → ℕ) (z : NatState) (h : c.keeps r = true) :
    (c.fixedEval pub z).reg r = z.reg r := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ihb _ hb).trans (iha _ ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.fixedEval]
    split <;> first | exact iha _ ha | exact ihb _ hb
  | constant | copy | binary | publicWord | load =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- Reading one row returns its successor and all four cable inputs; the opposite
label is fetched at its public cell index. The row itself is read-only. -/
theorem readNode_eval (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) :
    let a := nodeAddr (z.reg 29) (z.reg 24)
    let out := readNode.fixedEval pub z
    out.reg 24 = z.mem a ∧ out.reg 5 = z.mem (a+1) ∧ out.reg 6 = z.mem (a+2) ∧
      out.reg 8 = z.mem (a+3) ∧ out.reg 7 = z.mem (z.reg 21 + z.mem (a+2)) ∧
      out.mem = z.mem ∧ ∀ r, rowScratch r = false → out.reg r = z.reg r := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,rfl,?_⟩
  case refine_6 =>
    intro r hr
    exact keeps_eval _ _ _ ((show ∀ i, rowScratch i = false → readNode.keeps i = true by decide) r hr)
  all_goals simp [readNode, Code.block, Code.fixedEval, Code.evalNat, addressOp, one, four,
    Function.update, nodeAddr, Nat.add_assoc]

/-- The link address, payload and label address suffice to prevent every overflow
and underflow in a physical row load. -/
theorem readNode_safe (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) (live : 0 < z.reg 24)
    (row : nodeAddr (z.reg 29) (z.reg 24) + 3 < 2^w)
    (label : z.reg 21 + z.mem (nodeAddr (z.reg 29) (z.reg 24) + 2) < 2^w) :
    readNode.fixedSafe w pub z := by
  simp [readNode, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
    Code.evalNat, addressOp, addressOpFits, one, four, Function.update, Nat.add_assoc]
  simp only [nodeAddr,Nat.add_assoc] at row label
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.B0239
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableBounds
section
/-! # Address and width bounds of the physical scheduling arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Row-major addresses below a pair of in-range team indices fit in the square table. -/
theorem pairKey_bound {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    u*l.teams+v < l.teams^2 := by
  calc
    u*l.teams+v < (u+1)*l.teams := by rw [Nat.add_mul]; omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ hu

/-- A row-major triple address lies below the cubic table length. -/
theorem tripleKey_bound {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    (u*l.teams+v)*l.teams+j < l.teams^3 := by
  calc
    _ < (u*l.teams+v+1)*l.teams := by rw [Nat.add_mul (u*l.teams+v) 1 l.teams, one_mul]; omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (pairKey_bound hu hv)

/-- Unordered pair addresses occupy the declared square table. -/
theorem TableLayout.pairKey_lt {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.pairKey u v < l.teams^2 := pairKey_bound ((min_le_left ..).trans_lt hu) (max_lt hu hv)

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

/-- The record count itself fits, since each actual record occupies seven words. -/
theorem TableLayout.Allocated.countFits (al : l.Allocated w) : l.count < 2^w := by
  have h : l.records+7*l.count ≤ 2^w := al.fits .records
  have : 0 < 2^w := by positivity
  omega

/-- The one-word squared loop bound covers the team count. -/
theorem TableLayout.Allocated.teamsFit (al : l.Allocated w) : l.teams < 2^w :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt al.square

/-- Every proper prefix of the oriented leg table is bounded by its terminal total. -/
theorem TableLayout.legPrefix_mono (l : TableLayout) (row : ℕ → TableRow) (u v : ℕ)
    {j k : ℕ} (h : j ≤ k) : l.legPrefix row u v j ≤ l.legPrefix row u v k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- Cumulative pair width is monotone as more transmission records are scanned. -/
theorem TableLayout.pairWidth_mono (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    {i j : ℕ} (h : i ≤ j) : l.pairWidth row i key ≤ l.pairWidth row j key :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- A nonlocal record's whole interval fits in the unordered-pair table entry
at the end of the scheduling pass. -/
theorem TableLayout.ordinal_add_width_le (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.ordinal row i + (row i).width ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hi
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

/-- Distinct nonlocal intervals on the same unordered pair occupy disjoint ordinal ranges. -/
theorem TableLayout.ordinal_order (l : TableLayout) (row : ℕ → TableRow) {i j : ℕ}
    (hij : i < j) (hi : (row i).first ≠ (row i).second) (hj : (row j).first ≠ (row j).second)
    (he : l.pairKey (row i).first (row i).second = l.pairKey (row j).first (row j).second) :
    l.ordinal row i + (row i).width ≤ l.ordinal row j := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hij
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hi, hj, ← he] using h

private theorem stride_le (period start width : ℕ) : Routing.strideCount period start width ≤ width := by
  unfold Routing.strideCount
  split
  · omega
  · have h := Nat.div_le_self (width-1-start) period
    omega

private theorem length_le (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) :
    l.partnerLength row u v j ≤ l.pairWidth row l.count (l.pairKey u j) := by
  unfold TableLayout.partnerLength
  split
  · rw [Routing.scheduledLength_formula]
    split
    · exact stride_le ..
    · omega
  · omega

private theorem key_injective {u : ℕ} (hu : u < l.teams) {j k : ℕ} (hj : j < l.teams)
    (hk : k < l.teams) (h : l.pairKey u j = l.pairKey u k) : j = k := by
  have hq := congrArg (· / l.teams) h
  have hr := congrArg (· % l.teams) h
  have pos : 0 < l.teams := by omega
  change (min u j*l.teams+max u j)/l.teams = (min u k*l.teams+max u k)/l.teams at hq
  change (min u j*l.teams+max u j)%l.teams = (min u k*l.teams+max u k)%l.teams at hr
  rw [Nat.mul_comm (min u j), Nat.mul_comm (min u k)] at hq
  simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt (max_lt hu hj),
    Nat.div_eq_of_lt (max_lt hu hk), Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (max_lt hu hj),
    Nat.mod_eq_of_lt (max_lt hu hk)] at hr
  omega

/-- An oriented leg never carries more bits than the sum of all transmission widths.
For a fixed endpoint, a record can contribute to at most one partner's length. -/
theorem TableLayout.legPrefix_le_sum (l : TableLayout) (row : ℕ → TableRow) {u : ℕ}
    (hu : u < l.teams) (v : ℕ) :
    l.legPrefix row u v l.teams ≤ ∑ j ∈ range l.count, (row j).width := by
  apply (Finset.sum_le_sum fun j (_ : j ∈ range l.teams) => length_le l row u v j).trans
  simp only [TableLayout.pairWidth]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : ∃ j ∈ range l.teams, (row i).first ≠ (row i).second ∧
      l.pairKey (row i).first (row i).second = l.pairKey u j
  · obtain ⟨j,hj,hq⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [hq]
    · intro k hk hkj
      split
      next h => exact (hkj (key_injective hu (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) (h.2.symm.trans hq.2))).elim
      next => rfl
  · have hz : ∀ j ∈ range l.teams, ¬ ((row i).first ≠ (row i).second ∧
        l.pairKey (row i).first (row i).second = l.pairKey u j) := fun j hj hcond => h ⟨j,hj,hcond⟩
    rw [Finset.sum_eq_zero fun j hj => ite_eq_right (hz j hj)]
    exact Nat.zero_le _

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableSetup
section
/-! # Loading and validating the fixed scheduling frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed-state evaluation of a public field read through scratch registers 62 and 63. -/
theorem readFrame_fixedEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- A public field read fits whenever its frame address fits. -/
theorem readFrame_fixedSafe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

set_option maxHeartbeats 1000000 in
/-- The setup fragment reads all configuration registers from the actual allocated frame,
rejecting small team counts. Under the layout assumptions it returns with memory intact. -/
theorem run_tableSetup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : TableLayout) (al : l.Allocated w) (hf : (pub 0).val = l.frame)
    (hmem : l.frameFields (readings m)) :
    BoundedRun pub macros tableSetup s m tableSetup.slots
      (fun z => l.ready z ∧ z.mem = readings m) := by
  obtain ⟨ht,hr,hc,hw,ho,hu,hd⟩ := hmem
  have hR := al.teamCount
  have hs : l.teams*l.teams < 2^w := by simpa only [pow_two] using al.square
  have ha : l.frame+21 ≤ 2^w := al.fits .frame
  have wn : w ≠ 0 := by rintro rfl; simp at ha
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 20) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed tableSetup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 12 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
          Code.fixedEval, Code.evalNat, addressOp, NatState.ofWords, hf', ht,hr,hc,hw,ho,hu,hd,
          hR, TableLayout.regValue]
    · simp (config := { decide := true }) [tableSetup, Code.block, readFrame_fixedEval, requireLt,
        Code.fixedEval, Code.evalNat, NatState.ofWords, hf', ht, hR]
  · simp (config := { decide := true }) [tableSetup, Code.block, requireLt, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, readFrame_fixedEval, NatState.ofWords,
      hf', ht,hR,hs, fs _ _ _ (by decide : (1 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 20), fs _ _ _ (by decide : (13 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (16 : Word 8).val ≤ 20), fs _ _ _ (by decide : (17 : Word 8).val ≤ 20),
      fs _ _ _ (by decide : (18 : Word 8).val ≤ 20), fs _ _ _ (by decide : (20 : Word 8).val ≤ 20)]
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableAddressImage
section
/-! # The scheduler's word image gives the abstract routing address tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The unordered pair-width array as the matrix required by the round-robin layout. -/
def TableLayout.widthMatrix (l : TableLayout) (row : ℕ → TableRow) (u v : Fin l.teams) : ℕ :=
  l.pairWidth row l.count (u.val*l.teams+v.val)

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- Every word of the cubic prefix array equals its corresponding abstract base offset. -/
theorem TableLayout.legPrefix_eq_baseOffset (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.legPrefix row u v j = Routing.baseOffset (l.widthMatrix row) u v j := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => l.partnerLength_eq row u v (Fin.castLE j.isLt.le i)

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

/-- The four constructed arrays and the complement of their allocated workspace. -/
structure TableLayout.Image (l : TableLayout) (row : ℕ → TableRow) (before after : ℕ → ℕ) : Prop where
  /-- The square width table includes the unused lower triangle. -/
  widths : ∀ k < l.teams^2, after (l.widths+k) = l.pairWidth row l.count k
  /-- Record ordinals agree with the prefix before that record. -/
  ordinals : ∀ i < l.count, after (l.ordinals+i) = l.ordinal row i
  /-- Every oriented partner prefix is present. -/
  offsets : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
    after (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All oriented totals are present. -/
  totals : ∀ u < l.teams, ∀ v < l.teams,
    after (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- No memory outside the four output arrays was written. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x →
    ¬ l.contains .offsets x → ¬ l.contains .used x → after x = before x

/-- The constructed physical arrays satisfy the frame-addressed `AddressTables`
predicate consumed by the endpoint and relay code. -/
theorem TableLayout.Image.addressTables {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before after : ℕ → ℕ} (image : l.Image row before after) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    AddressTables al.teamCount (l.widthMatrix row) pub after := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub after i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  obtain ⟨ht,_,_,_,ho,hu,_⟩ := loaded
  refine ⟨(frame 1 (by decide)).trans ht, fun u v j => ?_, fun u v => ?_⟩
  · rw [frame 17 (by decide), ho, image.offsets _ u.isLt _ v.isLt _ j.isLt]
    exact l.legPrefix_eq_baseOffset row u v j
  · rw [frame 18 (by decide), hu, image.totals _ u.isLt _ v.isLt]
    exact l.legPrefix_eq_legLoad row al.teamCount u v

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section
/-! # The accumulating unordered width and ordinal arrays

One store saves the old pair width at the record's ordinal slot. A nonlocal record
then updates its single pair-width entry. This recurrence proves the exact prefix
image and preserves all addresses outside the two writable arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory update for one complete interval in the record pass. -/
def TableLayout.storeRecord (l : TableLayout) (r : TableRow) (i : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k := l.widths+l.pairKey r.first r.second
  if r.first = r.second then Function.update mem (l.ordinals+i) 0
  else Function.update (Function.update mem (l.ordinals+i) (mem k)) k (mem k+r.width)

/-- The full width table, completed ordinal prefix, and preserved external contents
after processing exactly the first `i` descriptors. -/
structure TableLayout.IntervalImage (l : TableLayout) (row : ℕ → TableRow)
    (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The square table records every unordered pair's cumulative width. -/
  widths : ∀ k < l.teams^2, mem (l.widths+k) = l.pairWidth row i k
  /-- Every processed interval has the starting ordinal of that interval. -/
  ordinals : ∀ j < i, mem (l.ordinals+j) = l.ordinal row j
  /-- Other arrays and unallocated addresses retain their initial contents. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x → mem x = before x

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

/-- Neither of the two output stores can alter a source descriptor. -/
theorem TableLayout.IntervalImage.recordsMatch {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (initial : l.recordsMatch row before) : l.recordsMatch row mem := by
  intro j hj
  have hold (q : ℕ) (hq : q < 7) : mem (7*j+l.records+q) = before (7*j+l.records+q) :=
    h.outside _ (al.separate .records .widths _ (by decide) (l.contains_record hj hq))
      (al.separate .records .ordinals _ (by decide) (l.contains_record hj hq))
  have e := initial j hj
  dsimp only
  rw [← Nat.add_zero (7*j+l.records), hold 0 (by decide), Nat.add_zero, hold 1 (by decide),
    hold 2 (by decide), hold 3 (by decide)]
  exact e

/-- The prefix invariant is preserved by the exact ordinal and width stores. -/
theorem TableLayout.IntervalImage.store {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (fit : l.RowsFit w row) (hi : i < l.count) :
    l.IntervalImage row before (i+1) (l.storeRecord (row i) i mem) := by
  have hk : (l.pairKey (row i).first (row i).second) < l.teams^2 := l.pairKey_lt (fit.labels i hi).2.1 (fit.labels i hi).2.2
  have ha : l.contains .widths (l.widths+(l.pairKey (row i).first (row i).second)) := l.contains_offset (a := .widths) hk
  have ho : l.contains .ordinals (l.ordinals+i) := l.contains_offset (a := .ordinals) hi
  have disjoint (k j : ℕ) (kfit : k < l.teams^2) (jfit : j < l.count) : l.widths+k ≠ l.ordinals+j :=
    fun e => al.separate .widths .ordinals _ (by decide) (l.contains_offset (a := .widths) kfit)
      (e ▸ l.contains_offset (a := .ordinals) jfit)
  constructor
  · intro k kfit
    have hd := disjoint k i kfit hi
    rw [TableLayout.pairWidth, Finset.sum_range_succ]
    by_cases eq : (row i).first = (row i).second
    · simp only [TableLayout.storeRecord, eq, ite_true, Function.update_of_ne hd,
        ne_eq, not_true_eq_false, false_and, ite_false, Nat.add_zero]
      exact h.widths k kfit
    · by_cases he : (l.pairKey (row i).first (row i).second) = k
      · subst k
        simpa [TableLayout.storeRecord, eq, TableLayout.pairWidth] using congrArg (· + (row i).width) (h.widths (l.pairKey (row i).first (row i).second) hk)
      · have hn : l.widths+k ≠ l.widths+(l.pairKey (row i).first (row i).second) := by omega
        simp only [TableLayout.storeRecord, eq, ite_false, Function.update_of_ne hn, Function.update_of_ne hd,
          he, and_false, Nat.add_zero]
        exact h.widths k kfit
  · intro j hj
    have hji : j ≤ i := by omega
    have hd := (disjoint (l.pairKey (row i).first (row i).second) j hk (by omega)).symm
    by_cases e : j = i
    · subst j
      by_cases eq : (row i).first = (row i).second
      · simp only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_true, Function.update_self]
      · simpa only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_false, Function.update_of_ne hd,
          Function.update_self] using h.widths (l.pairKey (row i).first (row i).second) hk
    · have hn : l.ordinals+j ≠ l.ordinals+i := by omega
      by_cases eq : (row i).first = (row i).second <;>
        simpa [TableLayout.storeRecord, eq, Function.update_of_ne hd, Function.update_of_ne hn]
          using h.ordinals j (by omega)
  · intro x hn ho'
    have ha' : x ≠ l.widths+(l.pairKey (row i).first (row i).second) := fun e => hn (e ▸ ha)
    have ho'' : x ≠ l.ordinals+i := fun e => ho' (e ▸ ho)
    by_cases eq : (row i).first = (row i).second <;>
      simpa [TableLayout.storeRecord, eq, Function.update_of_ne ha', Function.update_of_ne ho'']
        using h.outside x hn ho'

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAOffsetMemory
section
/-! # Partial memory images for the nested offset-table scan

Two row-major cursors count the completed triple offsets and pair totals.
Stores never change addresses outside these two arrays. The width table is
therefore readable throughout the nested pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The computed triple and pair prefixes, together with frame preservation. -/
structure OffsetMemory (l : TableLayout) (row : ℕ → TableRow) (old mem : ℕ → ℕ)
    (off used : ℕ) : Prop where
  /-- All earlier partner offsets have been written. -/
  front : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams, (u*l.teams+v)*l.teams+j < off →
    mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All earlier oriented leg totals have been written. -/
  total : ∀ u < l.teams, ∀ v < l.teams, u*l.teams+v < used →
    mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- Every address outside the two output arrays retains its original word. -/
  other : ∀ i, ¬ l.contains .offsets i → ¬ l.contains .used i → mem i = old i

variable {l : TableLayout} {row : ℕ → TableRow} {old mem : ℕ → ℕ} {off used w : ℕ}

theorem OffsetMemory.empty : OffsetMemory l row old old 0 0 := by
  constructor <;> intros <;> omega

private theorem unpack {R u v i j : ℕ} (hv : v < R) (hj : j < R)
    (h : u*R+v=i*R+j) : u=i ∧ v=j := by
  have hR : 0 < R := by omega
  have hq := congrArg (· / R) h
  have hr := congrArg (· % R) h
  change (u*R+v)/R=(i*R+j)/R at hq
  change (u*R+v)%R=(i*R+j)%R at hr
  simp only [Nat.mul_comm u R, Nat.mul_comm i R, Nat.mul_add_div hR, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hj, Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hj] at hr
  exact ⟨hq,hr⟩

theorem offset_contains {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams) :
    l.contains .offsets (tripleIndex l.offsets l.teams u v j) := by
  simpa only [TableLayout.base, TableLayout.length, tripleIndex, Nat.add_comm l.offsets] using
    l.contains_offset (a := .offsets) (tripleKey_bound hu hv hj)

theorem used_contains {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams) :
    l.contains .used (pairIndex l.used l.teams u v) := by
  simpa only [TableLayout.base, TableLayout.length, pairIndex, Nat.add_comm l.used] using
    l.contains_offset (a := .used) (pairKey_bound hu hv)

/-- The width array is disjoint from both outputs throughout the pass. -/
theorem OffsetMemory.width {i : ℕ} (h : OffsetMemory l row old mem off used)
    (ha : l.Allocated w) (hi : i < l.teams^2) : mem (l.widths+i) = old (l.widths+i) := by
  have hmem : l.contains .widths (l.widths+i) := l.contains_offset hi
  exact h.other _ (ha.separate _ _ _ (by decide) hmem) (ha.separate _ _ _ (by decide) hmem)

/-- Storing the next partner prefix advances exactly the triple cursor. -/
theorem OffsetMemory.store_front {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (hj : j < l.teams) (ha : l.Allocated w)
    (h : OffsetMemory l row old mem ((u*l.teams+v)*l.teams+j) used) :
    OffsetMemory l row old
      (Function.update mem (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))
      ((u*l.teams+v)*l.teams+j+1) used := by
  have here := offset_contains hu hv hj
  constructor
  · intro a ha' b hb c hc hlt
    by_cases he : (a*l.teams+b)*l.teams+c = (u*l.teams+v)*l.teams+j
    · obtain ⟨hp,rfl⟩ := unpack hc hj he
      obtain ⟨rfl,rfl⟩ := unpack hb hv hp
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold tripleIndex; omega)]
      exact h.front a ha' b hb c hc (by omega)
  · intro a ha' b hb hp
    have hn := ha.separate _ _ _ (show TableArray.offsets ≠ .used by decide) here
    have hne : pairIndex l.used l.teams a b ≠ tripleIndex l.offsets l.teams u v j :=
      fun he => hn (he ▸ used_contains ha' hb)
    rw [Function.update_of_ne hne]
    exact h.total a ha' b hb hp
  · intro i h₁ h₂
    have hne : i ≠ tripleIndex l.offsets l.teams u v j := fun he => h₁ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

/-- Storing the terminal oriented leg total advances exactly the pair cursor. -/
theorem OffsetMemory.store_total {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (ha : l.Allocated w) (h : OffsetMemory l row old mem off (u*l.teams+v)) :
    OffsetMemory l row old
      (Function.update mem (pairIndex l.used l.teams u v) (l.legPrefix row u v l.teams))
      off (u*l.teams+v+1) := by
  have here := used_contains hu hv
  constructor
  · intro a ha' b hb c hc hp
    have hn := ha.separate _ _ _ (show TableArray.used ≠ .offsets by decide) here
    have hne : tripleIndex l.offsets l.teams a b c ≠ pairIndex l.used l.teams u v :=
      fun he => hn (he ▸ offset_contains ha' hb hc)
    rw [Function.update_of_ne hne]
    exact h.front a ha' b hb c hc hp
  · intro a ha' b hb hlt
    by_cases he : a*l.teams+b=u*l.teams+v
    · obtain ⟨rfl,rfl⟩ := unpack hb hv he
      exact Function.update_self ..
    · rw [Function.update_of_ne (by unfold pairIndex; omega)]
      exact h.total a ha' b hb (by omega)
  · intro i h₁ h₂
    have hne : i ≠ pairIndex l.used l.teams u v := fun he => h₂ (he.symm ▸ here)
    rw [Function.update_of_ne hne]
    exact h.other i h₁ h₂

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduledLength
section
/-! # Reading the scheduled partner length with unsigned word instructions

The two conditional decrements count the omitted endpoints below the relay.
The quotient counts the residue positions of that relay among the pair's
transmissions. The division branch runs only when its numerator is nonnegative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A syntactic check that a named register is not written by a read-only fragment. -/
def Code.leaves (j : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (j ≠ d)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.leaves j && b.leaves j
  | _ => true

/-- Natural evaluation preserves every syntactically untouched register. -/
theorem Code.evalNat_leaves (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (j : Reg) (h : c.leaves j = true) : c.evalNat pub mem s j = s j := by
  induction c generalizing s with
  | seq a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ih₂ _ hb).trans (ih₁ _ ha)
  | ifLt x y a b ih₁ ih₂ | ifEq x y a b ih₁ ih₂ =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.evalNat]
    split
    · exact ih₁ _ ha
    · exact ih₂ _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- The word-level rank obtained by the two conditional decrements. -/
private def rankWord (a b v : ℕ) : ℕ :=
  let z := if a < v then v-1 else v
  if b < v then z-1 else z

private theorem rankWord_eq {a b v : ℕ} (hab : a < b) :
    rankWord a b v = Routing.unskip a (Routing.unskip b v) := by
  simp only [rankWord, Routing.unskip]
  split_ifs <;> omega

private def quotientWord : Code := .block [
  .binary .sub 28 18 1, .binary .sub 28 28 29, .binary .div 28 28 5, .binary .add 28 28 1]

private def rankTail : Code := .block [
  .copy 29 22, .ifLt 26 22 (.binary .sub 29 29 1) .nop,
  .ifLt 27 22 (.binary .sub 29 29 1) .nop, .ifLt 29 18 quotientWord .nop]

private theorem rankTail_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a b v W period : ℕ) (hab : a < b) (hper : 0 < period) (hW : W < 2^w)
    (h1 : s 1 = 1) (h5 : s 5 = period) (h18 : s 18 = W) (h22 : s 22 = v)
    (h26 : s 26 = a) (h27 : s 27 = b) (h28 : s 28 = 0) :
    rankTail.safeReadOnly w pub mem s ∧
      rankTail.evalNat pub mem s 28 = Routing.strideCount period (rankWord a b v) W := by
  have bound (k : ℕ) (hk : k < W) : (W-1-k)/period+1 < 2^w := by
    have := Nat.div_le_self (W-1-k) period
    omega
  by_cases h₁ : a < v <;> by_cases h₂ : b < v <;> by_cases h₃ : rankWord a b v < W
  all_goals
    simp only [rankWord,h₁,h₂,↓reduceIte] at h₃
    simp (config := {decide := true}) [rankTail, quotientWord, Code.block, Code.evalNat,
      Code.safeReadOnly, addressOp, addressOpFits, Routing.strideCount, rankWord,
      h1,h5,h18,h22,h26,h27,h28,h₁,h₂,h₃,not_le_of_gt,hper, bound]
  all_goals omega

private def sortedLength : Code := .block [
  orderPair 21 23 26 27, pairAddress 19 26 27 3 8, .load 18 19, rankTail]

private theorem sorted_spec {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (R base u v j W : ℕ) (hR : 2 < R) (hu : u ≠ j)
    (haddr : min u j*R+max u j+base < 2^w) (hW : W < 2^w)
    (hread : mem (min u j*R+max u j+base) = W)
    (h1 : s 1 = 1) (h3 : s 3 = R) (h5 : s 5 = R-2) (h8 : s 8 = base)
    (h21 : s 21 = u) (h22 : s 22 = v) (h23 : s 23 = j) (h28 : s 28 = 0) :
    sortedLength.safeReadOnly w pub mem s ∧ sortedLength.evalNat pub mem s 28 =
      Routing.strideCount (R-2) (rankWord (min u j) (max u j) v) W := by
  let a := min u j
  let b := max u j
  let o := (orderPair 21 23 26 27).evalNat pub mem s
  let p := (pairAddress 19 26 27 3 8).evalNat pub mem o
  let t := Function.update p (18 : Reg) (mem (p 19))
  have ho : o = Function.update (Function.update s 26 a) 27 b := by
    rcases lt_or_gt_of_ne hu with hij | hji
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hij,
        min_eq_left hij.le,max_eq_right hij.le]
    · simp (config := {decide := true}) [o,a,b,orderPair,Code.evalNat,Code.block,h21,h23,hji.not_gt,
        min_eq_right hji.le,max_eq_left hji.le]
  have hp : p = Function.update o 19 (a*R+b+base) := by
    simp (config := {decide := true}) [p,pairAddress,Code.block,Code.evalNat,addressOp,ho,h3,h8]
  have ht : t = Function.update p 18 W := by
    simp [t,hp,a,b,hread]
  have hab : a < b := by dsimp [a,b]; omega
  have tail := rankTail_spec pub mem t a b v W (R-2) hab (by omega) hW
    (by simp (config := {decide := true}) [ht,hp,ho,h1])
    (by simp (config := {decide := true}) [ht,hp,ho,h5])
    (by simp [ht])
    (by simp (config := {decide := true}) [ht,hp,ho,h22])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho])
    (by simp (config := {decide := true}) [ht,hp,ho,h28])
  constructor
  · change (orderPair 21 23 26 27).safeReadOnly w pub mem s ∧
      (pairAddress 19 26 27 3 8).safeReadOnly w pub mem o ∧ True ∧ rankTail.safeReadOnly w pub mem t
    refine ⟨?_,?_, trivial,tail.1⟩
    · simp [orderPair,Code.block,Code.safeReadOnly]
    · simp (config := {decide := true}) [pairAddress, Code.block, Code.safeReadOnly, Code.evalNat,
        addressOpFits,addressOp,ho,h3,h8,a,b]
      omega
  · exact tail.2

/-- The scheduled length fragment is safe and reads exactly the partner's scheduled length. -/
theorem scheduledLengthWord_spec {w : ℕ} {l : TableLayout} (row : ℕ → TableRow)
    (pub : Arg → ℕ) (s : NatState) (al : l.Allocated w) (fit : l.RowsFit w row)
    (hr : l.ready s) {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : s.reg 21 = u) (h22 : s.reg 22 = v) (h23 : s.reg 23 = j)
    (hw : ∀ i < l.teams^2, s.mem (l.widths+i) = l.pairWidth row l.count i) :
    scheduledLengthWord.safeReadOnly w pub s.mem s.reg ∧
      scheduledLengthWord.evalNat pub s.mem s.reg 28 = l.partnerLength row u v j := by
  let t := Function.update s.reg (28 : Reg) (s.reg 0)
  have h0 : s.reg 0 = 0 := hr 0 (by decide)
  have regs (i : Reg) (hi : i ≠ 28) : t i = s.reg i := Function.update_of_ne hi ..
  have h21' := (regs 21 (by decide)).trans h21
  have h22' := (regs 22 (by decide)).trans h22
  have h23' := (regs 23 (by decide)).trans h23
  have h28' : t 28 = 0 := (Function.update_self ..).trans h0
  have he : l.partnerLength row u v j =
      if u ≠ j ∧ v ≠ u ∧ v ≠ j then
        Routing.strideCount (l.teams-2) (Routing.unskip (min u j) (Routing.unskip (max u j) v))
          (l.pairWidth row l.count (l.pairKey u j)) else 0 := by
    simp only [TableLayout.partnerLength, hu,hv,hj,true_and,↓reduceDIte,Routing.scheduledLength_formula,
      ne_eq, Fin.mk.injEq, Fin.val_min, Fin.val_max]
  let guard := Code.ifEq 21 22 .nop (.ifEq 21 23 .nop (.ifEq 22 23 .nop sortedLength))
  change (True ∧ guard.safeReadOnly w pub s.mem t) ∧ guard.evalNat pub s.mem t 28 = _
  rw [he]
  by_cases h₁ : u = v
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h₁,h28']
  by_cases h₂ : u = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h28']
  by_cases h₃ : v = j
  · simp [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₂,h₃,h28']
  have hread := hw _ (l.pairKey_lt hu hj)
  have Wfit := (l.pairWidth_le_sum row (i := l.count) le_rfl (l.pairKey u j)).trans_lt fit.widths
  have addr := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hu hj))
  have hs := sorted_spec pub s.mem t l.teams l.widths u v j _ al.teamCount h₂
    (by simpa [TableLayout.base,TableLayout.pairKey,Nat.add_comm l.widths] using addr) Wfit
    (by simpa [TableLayout.pairKey,Nat.add_comm l.widths] using hread)
    ((regs 1 (by decide)).trans (hr 1 (by decide))) ((regs 3 (by decide)).trans (hr 3 (by decide)))
    ((regs 5 (by decide)).trans (hr 5 (by decide))) ((regs 8 (by decide)).trans (hr 8 (by decide)))
    h21' h22' h23' h28'
  rw [ite_eq_left (show u ≠ j ∧ v ≠ u ∧ v ≠ j from ⟨h₂,Ne.symm h₁,h₃⟩)]
  simpa only [guard,Code.safeReadOnly,Code.evalNat,h21',h22',h23',h₁,h₂,h₃,↓reduceIte,
    true_and, rankWord_eq (show min u j < max u j by omega)] using hs

/-- Actual native scheduled-length execution, preserving the physical memory and every
register outside the instruction fragment's scratch destinations. -/
theorem scheduledLengthWord_run {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (al : l.Allocated w) (fit : l.RowsFit w row) (hr : l.ready (.ofWords s m))
    {u v j : ℕ} (hu : u < l.teams) (hv : v < l.teams) (hj : j < l.teams)
    (h21 : readings s 21 = u) (h22 : readings s 22 = v) (h23 : readings s 23 = j)
    (hw : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) :
    ∃ es t, Runs pub macros scheduledLengthWord s m es t m ∧ traceCost es ≤ scheduledLengthWord.slots ∧
      l.ready (.ofWords t m) ∧ readings t 28 = l.partnerLength row u v j ∧
      ∀ i : Reg, scheduledLengthWord.leaves i = true → readings t i = readings s i := by
  obtain ⟨safe, eval⟩ := scheduledLengthWord_spec row (readings pub) (.ofWords s m) al fit hr
    hu hv hj h21 h22 h23 hw
  obtain ⟨es,t,r,cost,he⟩ := scheduledLengthWord.runReadOnly (w := w) pub macros m s safe
  refine ⟨es,t,r,cost,?_,(congrFun he 28).trans eval,fun i hi => (congrFun he i).trans
    (scheduledLengthWord.evalNat_leaves _ _ _ i hi)⟩
  intro i hi
  exact (congrFun he i).trans ((scheduledLengthWord.evalNat_protected _ _ _
    (lo := 13) (by decide) i (by omega)).trans (hr i hi))

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PrivatePlacementPass
section
/-! # Native placement of private descriptions after supplied cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Geometry and public dimensions read at the start of the placement pass. -/
structure Layout where
  /-- Start of the public frame. -/
  frame : ℕ
  /-- The two-word placement table for original sites. -/
  raw : ℕ
  /-- Number of original sites. -/
  entries : ℕ
  /-- Padded description width. -/
  desc : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Number of physical cables. -/
  cables : ℕ
  /-- Base of the two incidence words per cable. -/
  incidence : ℕ
  /-- Reserved address capacity for the checked report tail following supplied words. -/
  gap : ℕ

/-- Supplied counts follow the two incidence entries of each physical cable. -/
def Layout.supplied (l : Layout) := l.incidence+2*l.cables

/-- Zero-initialized running counts immediately follow the supplied counts. -/
def Layout.scratch (l : Layout) := l.supplied+l.cells

/-- Original cell destination in the first word of a placement record. -/
def Layout.owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) := before (l.raw+2*i)

/-- Total private description width in earlier records assigned to cell `c`. -/
def prefixCounts (owner : ℕ → ℕ) (desc i c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if owner j = c then desc else 0

/-- Read public configuration, calculate the two count-array pointers, and clear the row index. -/
def setup : Code := .block [
  .constant 1 1, .constant 2 2, readFrame 3 62 63 64, readFrame 4 62 63 66,
  readFrame 5 62 63 69, readFrame 6 62 63 87, readFrame 7 62 63 11,
  readFrame 8 62 63 7, .binary .mul 8 2 8, .binary .add 6 6 8,
  .binary .add 7 6 7, readFrame 9 62 63 92, .constant 8 8, .binary .add 9 9 8,
  .load 9 9, .constant 10 0]

/-- Read the original cell, write its new private slot, and add one description
width to that cell's running count. -/
def step : Code := .block [
  .binary .mul 11 2 10, .binary .add 11 3 11, .load 12 11, .binary .add 11 11 1,
  .binary .add 13 6 12, .load 14 13, .binary .add 15 7 12, .load 16 15,
  .binary .add 17 14 9, .binary .add 17 17 16, .store 11 17, .binary .add 16 16 5, .store 15 16,
  .binary .add 10 10 1]

/-- The pass traverses the original sites exactly once. -/
def program : Code := .seq setup (.whileLt 10 4 step)

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACellBanks
section
/-! # Assigning physical receiving banks to the chosen cell owners

The label digit in the declared coordinate selects the greedy group owner.
The native loop writes both this team number and the address of the cell's
fixed-stride scratch bank to the two-word table in frame position 72.
Only the addresses of the banks are constructed. Unused space in the
reserved stride is never traversed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- Layout of cell labels, team assignments and destination bank directory. -/
structure Layout where
  /-- Primary scratch frame. -/
  frame : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Coordinate alphabet size. -/
  groups : ℕ
  /-- Base of the cell label codes. -/
  labels : ℕ
  /-- Base of the greedy owner word for each group. -/
  owners : ℕ
  /-- Output table of pairs of words. -/
  dest : ℕ
  /-- Base of the receiving bank arena. -/
  bankStart : ℕ
  /-- Fixed address stride between two consecutive cell banks. -/
  stride : ℕ
  /-- Base of the powers of the coordinate alphabet. -/
  powers : ℕ
  /-- Cube control block holding the chosen coordinate. -/
  header : ℕ
  /-- Shared address controls for the cell bank and task directories. -/
  controls : ℕ
  /-- Publicly declared coordinate index. -/
  axis : ℕ
  /-- The positional factor used to decode this coordinate. -/
  place : ℕ

/-- The actual values and pointers read from the previously constructed memory. -/
def Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+11)=l.cells ∧ mem (l.frame+74)=l.groups ∧ mem (l.frame+48)=l.labels ∧
  mem (l.frame+77)=l.owners ∧ mem (l.frame+72)=l.dest ∧ mem (l.frame+62)=l.powers ∧
  mem (l.frame+63)=l.header ∧ mem (l.frame+92)=l.controls ∧ mem (l.header+5)=l.axis ∧
  mem (l.powers+l.axis)=l.place ∧ mem (l.controls+9)=l.bankStart ∧ mem (l.controls+10)=l.stride

/-- Numeric bounds ensure every addressed word and every intermediate product fits. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Nonempty group alphabet. -/
  positive : 0 < l.groups
  /-- Nonzero place value. -/
  divisor : 0 < l.place
  /-- All fixed frame offsets and immediate constants fit. -/
  frameRoom : l.frame+93 < 2^w
  /-- The declared coordinate word is accessible. -/
  headerRoom : l.header+5 < 2^w
  /-- Its precomputed positional divisor is accessible. -/
  powerRoom : l.powers+l.axis < 2^w
  /-- Both bank controls are accessible. -/
  controlRoom : l.controls+10 < 2^w
  /-- All labels are accessible. -/
  labelRoom : l.labels+l.cells ≤ 2^w
  /-- All group owners are accessible. -/
  ownerRoom : l.owners+l.groups ≤ 2^w
  /-- The table has two words per cell and its end counter fits. -/
  tableRoom : l.dest+2*l.cells < 2^w
  /-- The entire physical cell-bank allocation fits. -/
  bankRoom : l.bankStart+l.cells*l.stride < 2^w
  /-- Writes cannot affect labels still to be processed. -/
  labelsOff : l.labels+l.cells ≤ l.dest ∨ l.dest+2*l.cells ≤ l.labels
  /-- Writes cannot affect the owner lookups. -/
  ownersOff : l.owners+l.groups ≤ l.dest ∨ l.dest+2*l.cells ≤ l.owners

/-- The group owning one cell, read as a base-alphabet digit of its actual label. -/
def Layout.group (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := (mem (l.labels+c)/l.place)%l.groups

/-- The owner's team word for one cell. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := mem (l.owners+l.group mem c)

/-- Address of this cell's first supplied input word. -/
def Layout.bank (l : Layout) (c : ℕ) : ℕ := l.bankStart+c*l.stride

/-- Load all static and dynamically produced words before any directory writes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 11,readFrame 4 62 63 74,readFrame 5 62 63 48,
  readFrame 6 62 63 77,readFrame 7 62 63 72,readFrame 17 62 63 92,
  .constant 18 9,.binary .add 17 17 18,.load 8 17,
  .binary .add 17 17 1,.load 9 17,
  readFrame 17 62 63 63,.constant 18 5,.binary .add 17 17 18,.load 18 17,
  readFrame 17 62 63 62,.binary .add 17 17 18,.load 10 17,
  requireLt 0 4,requireLt 0 10,.copy 11 0]

/-- Compute one group digit, fetch its true owner, and emit the two destination
words before advancing the cell cursor. -/
def step : Code := .block [
  .binary .add 13 5 11,.load 12 13,.binary .div 12 12 10,.binary .mod 12 12 4,
  .binary .add 13 6 12,.load 14 13,.binary .mul 15 11 2,.binary .add 15 7 15,
  .store 15 14,.binary .add 15 15 1,.binary .mul 16 11 9,.binary .add 16 8 16,
  .store 15 16,.binary .add 11 11 1]

/-- Complete native construction of the two-word cell receiving directory. -/
def install : Code := .seq setup (.whileLt 11 3 step)

/-- Exact output memory on the completed prefix, including all outside words. -/
def Layout.written (l : Layout) (orig : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => orig
  | i+1 => Function.update (Function.update (l.written orig i) (l.dest+2*i) (l.owner orig i))
      (l.dest+2*i+1) (l.bank i)

/-- Reads outside the output prefix still see the original word. -/
theorem Layout.written_outside (l : Layout) (orig : ℕ → ℕ) (i a : ℕ)
    (off : a < l.dest ∨ l.dest+2*i ≤ a) : l.written orig i a = orig a := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [written, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

/-- Both physical words of every processed cell have the prescribed values. -/
theorem Layout.written_at (l : Layout) (orig : ℕ → ℕ) {i c : ℕ} (h : c < i) :
    l.written orig i (l.dest+2*c) = l.owner orig c ∧
      l.written orig i (l.dest+2*c+1) = l.bank c := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : c=i
    · subst c
      simp only [written, Function.update_self, Function.update_of_ne (by omega : l.dest+2*i ≠ l.dest+2*i+1)]
      exact ⟨trivial,trivial⟩
    · have hi : c < i := by omega
      simpa only [written, Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i)] using ih hi

/-- Registers retained throughout the counted scan. -/
def Layout.Ready (l : Layout) (z : NatState) (i : ℕ) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=l.cells ∧ z.reg 4=l.groups ∧
  z.reg 5=l.labels ∧ z.reg 6=l.owners ∧ z.reg 7=l.dest ∧ z.reg 8=l.bankStart ∧
  z.reg 9=l.stride ∧ z.reg 10=l.place ∧ z.reg 11=i

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableClear
section
/-! # Clearing the upper and lower triangles of the pair-width table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Overwrite the first `n` words of the given interval with zero. -/
def zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a < base+n then 0 else mem a

/-- One native zero store extends the cleared prefix by precisely one word. -/
theorem extend_zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- The entire square pair-width array is zeroed by native word stores. Every
other shared-memory address, including all record and frame words, is preserved. -/
theorem run_clearPairWidths {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (al : l.Allocated w) (s : Bank w) (m : Memory w)
    (ready : l.ready (.ofWords s m)) :
    BoundedRun pub macros clearPairWidths s m (4*l.teams^2+2)
      (fun z => l.ready z ∧ z.mem = zeroPrefix l.widths (l.teams^2) (readings m)) := by
  let b := Code.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 4 = l.teams^2 :=
    ⟨h.2.1, (h.1 4 (by decide)).trans (pow_two _).symm⟩
  have step (i : ℕ) (hi : i < l.teams^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h8 : z.reg 8 = l.widths := h.1 8 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := al.address (l.contains_offset (a := .widths) hi)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.square
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h8,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨TableLayout.ready_fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h8,h13,h0]
      rw [show z.mem = _ from h.2.2, extend_zeroPrefix]
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 b) (t := (l.teams^2-0)*(3+1)+1) (Q := P (l.teams^2))
    (fun u mu hu => run_counted_loop pub macros 13 4 b (l.teams^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.teams^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAConstants
section
/-! # Installing a fixed finite table through ordinary word instructions

Fixed gadget tables may be larger than the instruction set's immediate
literals. Each entry is constructed one binary digit at a time and stored
at its consecutive allocated address. The code depends only on the fixed
finite table. Its instruction count is independent of the processor input,
team count and runtime word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

open VPVNP VPVNP.BurstRAM

/-- Digits for a natural number, using its own minimal binary width. -/
def digits (x : ℕ) : List Bool := BurstRAM.wordBits (⟨x,Nat.lt_size_self x⟩ : Word x.size)

/-- Build one fixed value in register 58; register 57 holds one. -/
def literal : List Bool → Code
  | [] => .constant 58 0
  | b::bs => .seq (literal bs) (.seq (.binary .add 58 58 58)
      (if b then .binary .add 58 58 57 else .nop))

/-- Emit the indicated word, then advance the memory cursor. -/
def emitWord (x : ℕ) : Code :=
  .seq (literal (digits x)) (.seq (.store 56 58) (.binary .add 56 56 57))

/-- Statically linked word construction and consecutive stores. -/
def emitWords : List ℕ → Code
  | [] => .nop
  | x::xs => .seq (emitWord x) (emitWords xs)

/-- Set the output cursor from the real frame and install the table. -/
def atField (field : Word 8) (xs : List ℕ) : Code :=
  .block [readFrame 56 62 63 field,.constant 57 1,emitWords xs]

/-- The digits used to synthesize an entry decode to the prescribed natural. -/
theorem digits_value (x : ℕ) : TapeWord.value (digits x) = x := TapeWord.value_wordBits _

private theorem literal_eval (bits : List Bool) (pub : Arg → ℕ) (z : NatState) (one : z.reg 57 = 1) :
    (literal bits).fixedEval pub z =
      ⟨Function.update z.reg 58 (TapeWord.value bits),z.mem⟩ := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp (config := {decide:=true}) [literal, Code.fixedEval, Code.evalNat,
      ih, addressOp, TapeWord.value, one, Nat.two_mul, Nat.add_comm]

private theorem literal_safe (bits : List Bool) (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57=1) (room : TapeWord.value bits < 2^w) :
    (literal bits).fixedSafe w pub z := by
  induction bits with
  | nil => exact Nat.two_pow_pos w
  | cons b bs ih =>
    have tail : TapeWord.value bs < 2^w := by cases b <;> simp [TapeWord.value] at room <;> omega
    have head := ih tail
    cases b <;> simp (config := {decide:=true}) [literal,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOpFits,addressOp,literal_eval bs pub z one,one,head] <;>
      simp [TapeWord.value] at room <;> omega

/-- Synthesizing a representable natural with register 57 set to one safely writes
that natural to register 58 and preserves the rest of the state. -/
theorem literal_word_effect (x w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57 = 1) (room : x < 2^w) :
    (literal (digits x)).fixedSafe w pub z ∧
      (literal (digits x)).fixedEval pub z = ⟨Function.update z.reg 58 x, z.mem⟩ := by
  rw [← digits_value x] at room
  refine ⟨literal_safe _ w pub z one room, ?_⟩
  simpa only [digits_value] using literal_eval (digits x) pub z one

/-- The full resulting memory after storing all the prescribed values. -/
def image : ℕ → List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | _, [], m => m
  | p, a::as, m => image (p+1) as (Function.update m p a)

/-- The installed natural at every index is the prescribed finite-table word. -/
theorem image_at (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (i : Fin xs.length) :
    image p xs m (p+i.val) = xs[i.val] := by
  have off (ys : List ℕ) (q a : ℕ) (h : a < q) (m' : ℕ → ℕ) : image q ys m' a = m' a := by
    induction ys generalizing q m' with
    | nil => rfl
    | cons y ys ih => rw [image,ih _ (by omega) _,Function.update_of_ne (by omega)]
  induction xs generalizing p m with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [image,off as (p+1) p (by omega)]
    · simpa [image,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (p+1) (Function.update m p a) j

/-- Outside the actual table, installing it preserves the old word. -/
theorem image_outside (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (a : ℕ)
    (h : a < p ∨ p+xs.length ≤ a) : image p xs m a = m a := by
  induction xs generalizing p m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [image, ih _ _ (by omega), Function.update_of_ne (by omega)]

private theorem emitWords_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (xs : List ℕ) (p : ℕ) (s : Bank w) (m : Memory w)
    (cursor : readings s 56 = p) (one : readings s 57 = 1)
    (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (emitWords xs) s m (emitWords xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  induction xs generalizing p s m with
  | nil => exact ⟨_,s,m,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | cons x xs ih =>
    have vx := values x (by simp)
    have succ : p+1 < 2^w := by simp at room; omega
    let z := NatState.ofWords s m
    have r56 : z.reg 56 = p := cursor
    have r57 : z.reg 57 = 1 := one
    have orig : z.mem = readings m := rfl
    have lit := literal_safe (digits x) w (readings pub) z one (by rwa [digits_value])
    have val := literal_eval (digits x) (readings pub) z one
    have safe : (emitWord x).fixedSafe w (readings pub) z := by
      simp (config := {decide:=true}) [emitWord,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        addressOpFits,lit,val,r57,r56,succ]
    apply ((emitWord x).runFixed pub mac s m safe).seq
    intro t mt h
    change NatState.ofWords t mt = (emitWord x).fixedEval (readings pub) z at h
    have result : readings t 56 = p+1 ∧ readings t 57 = 1 ∧ readings mt = Function.update (readings m) p x := by
      change (NatState.ofWords t mt).reg 56 = _ ∧ (NatState.ofWords t mt).reg 57 = _ ∧
        (NatState.ofWords t mt).mem = _
      rw [h]
      simp (config := {decide:=true}) [emitWord, Code.fixedEval, Code.evalNat,val,r56,r57,orig,addressOp,digits_value]
    obtain ⟨next,kept,updated⟩ := result
    have tail := ih (p+1) t mt next kept (by simp at room; omega) (fun y hy ↦ values y (by simp [hy]))
    exact tail.mono le_rfl (fun st hs ↦ by simpa only [image,←updated] using hs)

/-- On a real addressed destination and representable table entries, the
emitted finite program constructs the exact table within its fixed slot count. -/
theorem atField_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (field : Word 8) (xs : List ℕ) (p : ℕ)
    (hf : readings pub 0+field.val < 2^w) (hp : readings m (readings pub 0+field.val) = p)
    (hw : 1 < 2^w) (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (atField field xs) s m (atField field xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  apply ((readFrame 56 62 63 field).runFixed pub mac s m (readFrame_fixedSafe _ _ _ _ _ hf)).seq
  intro t mt h
  have cur : readings t 56=p ∧ readings mt = readings m := by
    change (NatState.ofWords t mt).reg 56=p ∧ (NatState.ofWords t mt).mem=_
    rw [h,readFrame_fixedEval]
    simp [NatState.ofWords,hp]
  let u := Function.update t 57 (Fin.ofNat (2^w) 1)
  have init : Runs pub mac (.constant 57 1) t mt [tick w] u mt := Runs.localStep mt rfl rfl
  have one : readings u 57=1 := by simp [readings,u,Nat.mod_eq_of_lt hw]
  have start : readings u 56=p := by simpa (config := {decide:=true}) [readings,u] using cur.1
  obtain ⟨fs,v,mv,tail,cost,out⟩ := emitWords_run pub mac xs p u mt start one room values
  refine ⟨_,v,mv,init.seq tail,?_,by simpa only [cur.2] using out⟩
  change 1 + traceCost fs ≤ 1 + (emitWords xs).slots
  omega

end RoutingISA.Constants

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubePowers
section
/-! # Installing the positional divisors for cube labels

For an alphabet of size d and a coordinates the fixed loop writes d^j in
position j of the table named by frame 62. The last multiplication also
fits because the full label count is d^a.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubePowers

open VPVNP.BurstRAM

/-- Read the public dimension, alphabet and destination; start at the zeroth power. -/
def setup : Code := .block [readFrame 30 62 63 59,readFrame 31 62 63 60,readFrame 32 62 63 62,
  .constant 33 0,.constant 34 1,.constant 35 1]

/-- Write one power and advance both the number and its position. -/
def step : Code := .block [.binary .add 36 32 33,.store 36 34,
  .binary .mul 34 34 30,.binary .add 33 33 35]

/-- Initialize every divisor used for decoding label coordinates. -/
def install : Code := .seq setup (.whileLt 33 31 step)

/-- The exact table after the first k consecutive powers have been stored. -/
def image (d base k : ℕ) (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a-base < k then d^(a-base) else m a

private theorem image_succ (d base i : ℕ) (m : ℕ → ℕ) :
    Function.update (image d base i m) (base+i) (d^i) = image d base (i+1) m := by
  funext a
  by_cases e : a=base+i
  · subst a; simp [image]
  · rw [Function.update_of_ne e]
    unfold image
    split_ifs <;> first | rfl | omega

/-- On a real fitted primary frame the fixed program writes the entire base-d
power table, retains the outside words, and uses at most 16+5a ticks. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d a base : ℕ)
    (hd : readings m (readings pub 0+59)=d) (ha : readings m (readings pub 0+60)=a)
    (hb : readings m (readings pub 0+62)=base) (dpos : 1 ≤ d)
    (fr : readings pub 0+62 < 2^w) (room : base+a < 2^w) (count : d^a < 2^w) :
    BoundedRun pub mac install s m (16+5*a) (fun z ↦ z.mem=image d base a (readings m)) := by
  let I (i : ℕ) (z : NatState) :=
    z.reg 30=d ∧ z.reg 31=a ∧ z.reg 32=base ∧ z.reg 33=i ∧ z.reg 34=d^i ∧ z.reg 35=1 ∧
      z.mem=image d base i (readings m)
  have hw : 1 < 2^w := by omega
  have fs (k : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 62) :
      (readFrame k 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by omega)
  have start : BoundedRun pub mac setup s m setup.slots (I 0) := by
    apply (setup.runFixed pub mac s m ?_).mono le_rfl
    · rintro z rfl
      simp (config := {decide:=true}) [I,setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
        NatState.ofWords,hd,ha,hb]
      funext addr; simp [image]
    · simp (disch := decide) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,fs,hw]
  have body (i : ℕ) (hi : i<a) (t : Bank w) (mt : Memory w) (inv : I i (.ofWords t mt)) :
      BoundedRun pub mac step t mt step.slots (I (i+1)) := by
    let z := NatState.ofWords t mt
    change I i z at inv
    obtain ⟨r30,r31,r32,r33,r34,r35,mem⟩ := inv
    have powFit : d^i*d < 2^w := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ dpos hi).trans_lt count
    apply (step.runFixed pub mac t mt ?_).mono le_rfl
    · rintro z' rfl
      change I (i+1) (step.fixedEval _ z)
      simp (config := {decide:=true}) [I,step,Code.block,Code.fixedEval,Code.evalNat,addressOp,r30,
        r31,r32,r33,r34,r35,mem,pow_succ,image_succ]
    · change step.fixedSafe w _ z
      simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,r30,r32,r33,r34,r35,powFit]
      omega
  have run := start.seq (fun t mt init ↦ run_counted_loop pub mac 33 31 step a step.slots I
    (fun _ _ hz ↦ ⟨hz.2.2.2.1,hz.2.1⟩) body 0 (Nat.zero_le _) t mt init)
  exact run.mono (by change 15+((a-0)*5+1) ≤ _; omega) fun _ h ↦ h.2.2.2.2.2.2

end RoutingISA.CubePowers

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallModel
section
/-! # Static header for the dense cube declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

/-- The scalar values supplied by the primary routing frame. -/
structure Inputs where
  /-- Address of the first secondary word. -/
  header : ℕ
  /-- Alphabet size. -/
  d : ℕ
  /-- Number of directions. -/
  a : ℕ
  /-- Number of packet blocks. -/
  blocks : ℕ
  /-- Length of the geometry profile preceding the declaration. -/
  profile : ℕ
  /-- Largest legal declaration. -/
  cap : ℕ

/-- Primary-frame words read before any secondary store. -/
structure Inputs.Loaded (l : Inputs) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Secondary header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Alphabet size. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  a : frameField pub mem 60 = l.a
  /-- Packet block count. -/
  blocks : frameField pub mem 109 = l.blocks
  /-- Geometry profile length. -/
  profile : frameField pub mem 110 = l.profile
  /-- Declaration cap. -/
  cap : frameField pub mem 111 = l.cap

/-- Number of words in one dense array, including the zero lower triangle. -/
def Inputs.entries (l : Inputs) : ℕ := l.d*l.d*l.a

/-- First packet-bank address after both dense arrays and the directional totals. -/
def Inputs.packetBase (l : Inputs) : ℕ := l.header+13+2*l.entries+l.a

/-- Number of selector bits per complete packet row. -/
def Inputs.volume (l : Inputs) (n bits : ℕ) : ℕ := 2*l.blocks*(l.d.choose 2)^n*bits

/-- Static contents of the secondary header. Field five is the initial coordinate. -/
def Inputs.value (l : Inputs) (n bits : ℕ) : ℕ → ℕ
  | 0 => l.header+13
  | 1 => l.header+13+l.entries
  | 2 => l.entries
  | 3 => l.header+13+2*l.entries
  | 4 => l.a
  | 5 => 0
  | 6 => l.volume n bits
  | 7 => l.blocks
  | 8 => l.packetBase
  | 9 => l.profile
  | 10 => Nat.clog 2 l.a
  | 11 => Nat.clog 2 (l.cap+1)
  | 12 => l.cap
  | _ => 0

/-- Static installation replaces exactly the thirteen secondary words. -/
def Inputs.image (l : Inputs) (n bits : ℕ) (old : ℕ → ℕ) (addr : ℕ) : ℕ :=
  if l.header ≤ addr ∧ addr < l.header+13 then l.value n bits (addr-l.header) else old addr

/-- Word bounds for the concrete installation instructions, including intermediate products. -/
structure Inputs.Fits (l : Inputs) (w n bits frame : ℕ) : Prop where
  /-- Last primary-frame read. -/
  primary : frame+111 < 2^w
  /-- First packet-bank address, stored as a word. -/
  bank : l.packetBase < 2^w
  /-- Symbol-pair square used to compute the unordered-pair count. -/
  square : l.d*l.d < 2^w
  /-- All partial oriented packet counts fit, including the zero-digit prefix. -/
  packets : 2*l.blocks*max 1 ((l.d.choose 2)^n) < 2^w
  /-- Complete row length in selector bits. -/
  volume : l.volume n bits < 2^w
  /-- Exclusive bound for the row decoder. -/
  cap : l.cap+1 < 2^w

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallSetup
section
/-! # Loading frame scalars and calculating the dense cube bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM

/-- Load every primary input before modifying shared memory. Registers 21–33 hold the
thirteen output fields, in address order. The widths and volume are filled later. -/
def setup : Code := .block [readFrame 20 62 63 63, readFrame 34 62 63 59,
  readFrame 25 62 63 60, readFrame 28 62 63 109, readFrame 30 62 63 110,
  readFrame 33 62 63 111, .constant 1 1, .constant 26 0, .constant 37 2,
  .binary .mul 35 34 34, .binary .mul 23 35 25, .constant 21 13,
  .binary .add 21 20 21, .binary .add 22 21 23, .binary .add 24 22 23,
  .binary .add 29 24 25, .binary .sub 36 35 34, .binary .div 36 36 37,
  .binary .mul 40 37 28, .constant 27 0, .copy 45 25]

/-- Register contents for the entries which survive both size computations. -/
structure Static (l : Inputs) (r : Reg → ℕ) : Prop where
  /-- Cursor increment. -/
  one : r 1 = 1
  /-- Initial output cursor. -/
  header : r 20 = l.header
  /-- Computed rows. -/
  actual : r 21 = l.header+13
  /-- Declared rows. -/
  claimed : r 22 = l.header+13+l.entries
  /-- Length of each row array. -/
  entries : r 23 = l.entries
  /-- Start of the directional totals. -/
  totals : r 24 = l.header+13+2*l.entries
  /-- Direction count. -/
  a : r 25 = l.a
  /-- Initial coordinate value. -/
  chosen : r 26 = 0
  /-- Number of blocks. -/
  blocks : r 28 = l.blocks
  /-- Packet-bank base. -/
  bank : r 29 = l.packetBase
  /-- Geometry prefix. -/
  profile : r 30 = l.profile
  /-- Declaration cap. -/
  cap : r 33 = l.cap

/-- Scratch registers are outside the static output fields. -/
theorem Static.congr {l : Inputs} {r s : Reg → ℕ} (hs : Static l r)
    (keep : ∀ j : Reg, j.val ≤ 33 → j ≠ 27 → j ≠ 31 → j ≠ 32 → s j = r j) : Static l s := by
  rcases hs with ⟨h1,h20,h21,h22,h23,h24,h25,h26,h28,h29,h30,h33⟩
  constructor <;> first | exact (keep _ (by decide) (by decide) (by decide) (by decide)).trans (by assumption)

set_option maxHeartbeats 1800000 in
/-- The physical reads return the bank layout and initialize both accumulators. -/
theorem setup_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac setup s m setup.slots (fun z => Static l z.reg ∧ z.reg 40 = 2*l.blocks ∧
      z.reg 36 = l.d.choose 2 ∧ z.reg 27 = 0 ∧ z.reg 45 = l.a ∧ z.mem = readings m) := by
  rcases loaded with ⟨hh,hd,ha,hb,hp,hc⟩
  simp only [frameField] at hh hd ha hb hp hc
  have sz : l.d ≤ l.d*l.d := Nat.le_mul_self l.d
  have sub : l.d*l.d-l.d = l.d*(l.d-1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have pair : 2*l.blocks < 2^w := (show 2*l.blocks ≤ 2*l.blocks*max 1 ((l.d.choose 2)^n) by
    exact Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 1) (le_max_left ..))).trans_lt fit.packets
  have hbank := fit.bank
  simp only [Inputs.packetBase,Inputs.entries] at hbank
  have ff (dst : Reg) (f : Word 8) (st : NatState) (bound : f.val ≤ 111) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st :=
    readFrame_fixedSafe _ _ _ _ _ (lt_of_le_of_lt (Nat.add_le_add_left bound _) fit.primary)
  have square := fit.square
  apply (Code.runFixed setup pub mac s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · constructor <;> simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,
        Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,
        Inputs.entries,Inputs.packetBase,two_mul,Nat.add_assoc]
    all_goals simp (config := {decide := true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hh,hd,ha,hb,hp,hc,sub,Nat.choose_two_right]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,hh,hd,ha,hb,hp,hc,
      ff _ _ _ (by decide : (63 : Word 8).val ≤ 111),ff _ _ _ (by decide : (59 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (60 : Word 8).val ≤ 111),ff _ _ _ (by decide : (109 : Word 8).val ≤ 111),
      ff _ _ _ (by decide : (110 : Word 8).val ≤ 111),ff _ _ _ (by decide : (111 : Word 8).val ≤ 111),
      square,sz,pair]
    have hw : w ≠ 0 := by rintro rfl; simp at hbank
    omega

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISAHeaderInstallVolume
section
/-! # Computing the oriented selector volume with fixed native arithmetic -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed number of accumulator instructions. The second source is unchanged. -/
def repeatOp (op : BinaryOp) (x y : Reg) : ℕ → Code
  | 0 => .nop
  | k+1 => .seq (repeatOp op x y k) (.binary op x x y)

/-- Each repeated arithmetic instruction is deterministic. -/
theorem repeatOp_deterministic (op : BinaryOp) (x y : Reg) (k : ℕ) :
    (repeatOp op x y k).deterministic = true := by
  induction k <;> simp [repeatOp,Code.deterministic, *]

private theorem repeat_effect (w : ℕ) (pub : Arg → ℕ) (z : NatState) (op : BinaryOp) (x y : Reg)
    (sep : y ≠ x) (f : ℕ → ℕ) (start : f 0 = z.reg x) (step : ∀ i, f (i+1) = addressOp op (f i) (z.reg y))
    (k : ℕ) (fits : ∀ i < k, addressOpFits w op (f i) (z.reg y)) :
    (repeatOp op x y k).fixedSafe w pub z ∧
    (repeatOp op x y k).fixedEval pub z = ⟨Function.update z.reg x (f k), z.mem⟩ := by
  induction k with
  | zero => simp [repeatOp,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,Code.evalNat,start]
  | succ k ih =>
    obtain ⟨safe,out⟩ := ih (fun i hi => fits i (by omega))
    simp only [repeatOp,Code.fixedSafe,Code.fixedEval,out,safe,true_and,Code.safeReadOnly,
      Code.evalNat,Function.update_self,Function.update_of_ne sep,Function.update_idem,← step]
    exact ⟨fits k (by omega),trivial⟩

/-- The fixed unrolling realizes the accumulator recurrence with exactly its final
natural value, preserving every other register and all of memory. -/
theorem repeatOp_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (op : BinaryOp) (x y : Reg) (sep : y ≠ x) (k : ℕ)
    (f : ℕ → ℕ) (start : f 0 = readings s x)
    (step : ∀ i, f (i+1) = addressOp op (f i) (readings s y))
    (fits : ∀ i < k, addressOpFits w op (f i) (readings s y)) :
    BoundedRun pub mac (repeatOp op x y k) s m (k+1) (fun z =>
      z.reg = Function.update (readings s) x (f k) ∧ z.mem = readings m) := by
  obtain ⟨safe,out⟩ := repeat_effect w (readings pub) (.ofWords s m) op x y sep f start step k fits
  have slots (i : ℕ) : (repeatOp op x y i).slots = i+1 := by
    induction i with
    | zero => rfl
    | succ j ih => simp [repeatOp,Code.slots,ih]
  apply (Code.runFixed _ pub mac s m safe).mono (slots k).le
  rintro _ rfl
  rw [out]
  exact ⟨rfl,rfl⟩

/-- Power by the alphabet-pair radix followed by fixed selector-width scaling. -/
def volumeCode (n bits : ℕ) : Code := .seq (repeatOp .mul 40 36 n) (repeatOp .add 27 40 bits)

private theorem pow_le_max {i n : ℕ} (x : ℕ) (hi : i ≤ n) : x^i ≤ max 1 (x^n) := by
  by_cases hx : 0 < x
  · exact (pow_le_pow_right' hx hi).trans (le_max_right ..)
  · obtain rfl : x = 0 := by omega
    cases i <;> simp

/-- The fixed program returns the selector volume without a large immediate operand. -/
theorem volumeCode_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (fit : l.Fits w n bits (readings pub 0))
    (p40 : readings s 40 = 2*l.blocks) (p36 : readings s 36 = l.d.choose 2) (p27 : readings s 27 = 0) :
    BoundedRun pub mac (volumeCode n bits) s m ((n+1)+(bits+1)) (fun z =>
      z.reg 27 = l.volume n bits ∧ (∀ j : Reg, j ≠ 27 → j ≠ 40 → z.reg j = readings s j) ∧
      z.mem = readings m) := by
  let f (k : ℕ) := 2*l.blocks*(l.d.choose 2)^k
  have recur (i : ℕ) : f (i+1) = addressOp .mul (f i) (readings s 36) := by
    simp [f,p36,addressOp,pow_succ,Nat.mul_assoc]
  have prefixFit (i : ℕ) (hi : i < n) : addressOpFits w .mul (f i) (readings s 36) := by
    change addressOp .mul (f i) (readings s 36) < _
    rw [← recur]
    exact (Nat.mul_le_mul_left _ (pow_le_max _ hi)).trans_lt fit.packets
  have first := repeatOp_run pub mac s m .mul 40 36 (by decide) n f (by simp [f,p40]) recur prefixFit
  apply first.seq
  rintro t mt ⟨regs,mem⟩
  have t40 : readings t 40 = f n := by rw [show readings t = _ from regs,Function.update_self]
  have t27 : readings t 27 = 0 := by rw [show readings t = _ from regs,Function.update_of_ne (by decide : (27:Reg) ≠ 40),p27]
  let g (k : ℕ) := f n * k
  have recg (i : ℕ) : g (i+1) = addressOp .add (g i) (readings t 40) := by
    simp [g,t40,addressOp,Nat.mul_succ]
  have bound (i : ℕ) (hi : i < bits) : addressOpFits w .add (g i) (readings t 40) := by
    change addressOp .add (g i) (readings t 40) < _
    rw [← recg]
    exact (Nat.mul_le_mul_left _ hi).trans_lt fit.volume
  apply (repeatOp_run pub mac t mt .add 27 40 (by decide) bits g (by simp [g,t27]) recg bound).mono le_rfl
  rintro z ⟨rz,mz⟩
  refine ⟨by rw [rz,Function.update_self]; rfl,?_,mz.trans mem⟩
  intro j j27 j40
  rw [rz,Function.update_of_ne j27,show readings t = _ from regs,Function.update_of_ne j40]

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv
section
/-! # The physical ordinal table partitions each unordered demand list

Every bit of every nonlocal descriptor has exactly one position in its pair. Conversely,
every position below the stored pair width comes from one descriptor and one local bit.
Empty and co-located intervals contribute no positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A bit of a nonlocal descriptor for the specified unordered team pair. -/
abbrev TableLayout.RecordBit (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :=
  {x : Fin l.count × ℕ // (row x.1).first ≠ (row x.1).second ∧
    l.pairKey (row x.1).first (row x.1).second = key ∧ x.2 < (row x.1).width}

private theorem covers_prefix (l : TableLayout) (row : ℕ → TableRow) (key n q : ℕ)
    (hq : q < l.pairWidth row n key) :
    ∃ i < n, (row i).first ≠ (row i).second ∧ l.pairKey (row i).first (row i).second = key ∧
      l.ordinal row i ≤ q ∧ q < l.ordinal row i+(row i).width := by
  induction n with
  | zero => simp [TableLayout.pairWidth] at hq
  | succ n ih =>
    by_cases hprev : q < l.pairWidth row n key
    · obtain ⟨i,hi,hr⟩ := ih hprev
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hr⟩
    · have he : l.pairWidth row (n+1) key = l.pairWidth row n key +
          if (row n).first ≠ (row n).second ∧ l.pairKey (row n).first (row n).second = key then (row n).width else 0 :=
        Finset.sum_range_succ ..
      rw [he] at hq
      split at hq
      next h =>
        have ho : l.ordinal row n = l.pairWidth row n key := by simp [TableLayout.ordinal, h.1, h.2]
        exact ⟨n,Nat.lt_succ_self n,h.1,h.2,ho ▸ Nat.le_of_not_gt hprev,ho ▸ hq⟩
      next => omega

/-- Add the prefix before a descriptor to its local bit number. -/
def TableLayout.recordBitOrdinal (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    (b : l.RecordBit row key) : Fin (l.pairWidth row l.count key) :=
  ⟨l.ordinal row b.val.1+b.val.2, (Nat.add_lt_add_left b.property.2.2 _).trans_le
    ((l.ordinal_add_width_le row b.val.1.isLt b.property.1).trans_eq
      (congrArg (l.pairWidth row l.count) b.property.2.1))⟩

/-- The half-open intervals from distinct records of the same unordered pair are disjoint. -/
theorem TableLayout.recordBitOrdinal_injective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Injective (l.recordBitOrdinal row key) := by
  rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩ eq
  have val := congrArg Fin.val eq
  change l.ordinal row i+a = l.ordinal row j+b at val
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hsep := l.ordinal_order row h hi.1 hj.1 (hi.2.1.trans hj.2.1.symm)
      have ha : a < (row i).width := hi.2.2
      omega
    · exact h
    · have hsep := l.ordinal_order row h hj.1 hi.1 (hj.2.1.trans hi.2.1.symm)
      have hb : b < (row j).width := hj.2.2
      omega
  subst j
  exact Subtype.ext (Prod.ext rfl (Nat.add_left_cancel val))

/-- Every bit of a physically transmitted demand list belongs to an actual descriptor. -/
theorem TableLayout.recordBitOrdinal_surjective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Surjective (l.recordBitOrdinal row key) := by
  intro q
  obtain ⟨i,hi,hne,hk,hle,hlt⟩ := covers_prefix l row key l.count q.val q.isLt
  refine ⟨⟨(⟨i,hi⟩,q.val-l.ordinal row i),hne,hk,by change q.val-l.ordinal row i < (row i).width; omega⟩,
    Fin.ext ?_⟩
  change l.ordinal row i + (q.val-l.ordinal row i) = q.val
  omega

/-- The exact bijection from nonlocal interval bits to the finite ordinal used for
round-robin relay assignment. Its forward map is the native prefix-plus-local-bit address. -/
noncomputable def TableLayout.recordBitsEquiv (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    l.RecordBit row key ≃ Fin (l.pairWidth row l.count key) :=
  Equiv.ofBijective (l.recordBitOrdinal row key) ⟨l.recordBitOrdinal_injective row key, l.recordBitOrdinal_surjective row key⟩

/-- In the final native table, reading a record's starting ordinal and adding its bit
offset gives the forward value of the descriptor bijection. -/
theorem TableLayout.Image.ordinal_read {l : TableLayout} {row : ℕ → TableRow} {before after : ℕ → ℕ}
    (image : l.Image row before after) (key : ℕ) (b : l.RecordBit row key) :
    after (l.ordinals+b.val.1)+b.val.2 = (l.recordBitsEquiv row key b).val :=
  congrArg (· + b.val.2) (image.ordinals _ b.val.1.isLt)

end RoutingISA

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISATableIntervalKernel
section
/-! # The seven-word transmission scan on the physical instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem width_increment_fits {w i : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    (fit : l.RowsFit w row) (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.pairWidth row i (l.pairKey (row i).first (row i).second) + (row i).width < 2^w := by
  have h := (l.pairWidth_le_sum row (i := i+1) hi (l.pairKey (row i).first (row i).second)).trans_lt fit.widths
  simpa [TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

set_option maxHeartbeats 2000000 in
/-- The actual record kernel saves the previous pair width in the ordinal array and
increments the indicated pair. All arithmetic is certified from the allocated intervals
and the global width bound, including the carry check on a nonlocal interval. -/
theorem run_tabulateInterval {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before) (i : ℕ) (hi : i < l.count)
    (s : Bank w) (m : Memory w) (hreg : l.ready (.ofWords s m)) (h13 : (s 13).val = i)
    (image : l.IntervalImage row before i (readings m)) :
    BoundedRun pub macros tabulateInterval s m tabulateInterval.slots (fun z =>
      l.ready z ∧ z.reg 13 = i+1 ∧ z.mem = l.storeRecord (row i) i (readings m)) := by
  let z := NatState.ofWords s m
  have h0 : z.reg 0 = 0 := hreg 0 (by decide)
  have h1 : z.reg 1 = 1 := hreg 1 (by decide)
  have h2 : z.reg 2 = 2 := hreg 2 (by decide)
  have h3 : z.reg 3 = l.teams := hreg 3 (by decide)
  have h6 : z.reg 6 = l.records := hreg 6 (by decide)
  have h8 : z.reg 8 = l.widths := hreg 8 (by decide)
  have h11 : z.reg 11 = l.ordinals := hreg 11 (by decide)
  have h12 : z.reg 12 = 7 := hreg 12 (by decide)
  have h13' : z.reg 13 = i := h13
  have hm := image.recordsMatch al initial i hi
  dsimp only at hm
  obtain ⟨hk,hx,hy,hw⟩ := hm
  change z.mem (7*i+l.records) = (row i).kind at hk
  change z.mem (7*i+l.records+1) = (row i).first at hx
  change z.mem (7*i+l.records+2) = (row i).second at hy
  change z.mem (7*i+l.records+3) = (row i).width at hw
  have hmul : i*7 = 7*i := Nat.mul_comm _ _
  have hr2 : 7*i+l.records+1+1 = 7*i+l.records+2 := by omega
  have hr3 : 7*i+l.records+2+1 = 7*i+l.records+3 := by omega
  obtain ⟨hkind,hfirst,hsecond⟩ := fit.labels i hi
  have headroom := al.address (l.contains_record (q := 3) hi (by decide))
  have ordinalroom := al.address (l.contains_offset (a := .ordinals) hi)
  change l.ordinals+i < 2^w at ordinalroom
  have incroom : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.countFits
  have pairroom := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hfirst hsecond))
  let key := l.pairKey (row i).first (row i).second
  have widthroom (hn : (row i).first ≠ (row i).second) : z.mem (l.widths+key)+(row i).width < 2^w := by
    rw [show z.mem (l.widths+key) = _ from image.widths key (l.pairKey_lt hfirst hsecond)]
    exact width_increment_fits fit hi hn
  have calcIndex : (min (row i).first (row i).second)*l.teams+max (row i).first (row i).second+l.widths =
      l.widths+key := Nat.add_comm _ _
  have safe : tabulateInterval.fixedSafe w (readings pub) z := by
    by_cases eq : (row i).first = (row i).second
    · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedSafe,
        Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
        h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,eq]
      omega
    · have hwfit := widthroom eq
      by_cases ord : (row i).first < (row i).second
      · have hidx := calcIndex
        simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
      · have hidx := calcIndex
        simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
  apply (tabulateInterval.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨TableLayout.ready_fixed hreg (c := tabulateInterval) (by decide) _, ?_⟩
  change (tabulateInterval.fixedEval (readings pub) z).reg 13 = i+1 ∧
    (tabulateInterval.fixedEval (readings pub) z).mem = l.storeRecord (row i) i z.mem
  by_cases eq : (row i).first = (row i).second
  · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedEval,
      Code.evalNat, addressOp, h0,h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,
      eq, TableLayout.storeRecord]
  · by_cases ord : (row i).first < (row i).second
    · have hidx := calcIndex
      simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]
    · have hidx := calcIndex
      simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]

end RoutingISA

end BorderVNP
end Computability
end OAI
end
end
