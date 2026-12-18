module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G047
public import OAI.Fused.B0342x0
public import OAI.Grouped.G023
public import OAI.Grouped.G039
public import OAI.Grouped.G044
public import OAI.Grouped.G048
public import OAI.Grouped.G050
public import OAI.Compact.P103
public import OAI.Grouped.G036
public import OAI.Grouped.G051
public import OAI.Grouped.G040
public import OAI.Grouped.G043
public import OAI.Compact.P051
public import OAI.Grouped.G032
public import OAI.Fused.B0357
public import OAI.Grouped.G031
public import OAI.Fused.W0032
public import OAI.Grouped.G046
public import OAI.Grouped.G035
public import OAI.Grouped.G021
public import OAI.Grouped.G041
public import OAI.Grouped.G027
public import OAI.Fused.B0325
public import OAI.Fused.W0019

@[expose] public section

-- CLEAN MODULE OAI.Compact.P117
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedRoutedBirthCompilerRows
section


/-! # Compiler row bounds for the routed fine verifier at birth

Both original Boolean vertices and equality relays obey the same trivalence
bound. Staging and padding then give the initial row bounds for the concrete
box whose rules read the wired witness and its designated report positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse GridBoxes Inherited Shortening
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val) (copies capFine capReport : ℕ)
variable {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- Trivalence supplies the full initial invariant of the actual stored site.
Its range includes the padding, staged unary checks and report sources. -/
theorem born_compilerRows (tri : N.Trivalent) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
      v rules copies capFine capReport).CompilerRows e := by
  obtain ⟨hs,hr⟩ := born_schema_rowBound N cell position pack width owner lane aligned
    siteID edgeID portID channelID groupID v rules copies capFine capReport
  apply Site.CompilerRows.of_initial e hs hr
  exact born_tableBound N cell position pack width owner lane aligned siteID edgeID portID channelID groupID
    v rules copies capFine capReport (fun u => (N.lane_count_le tri.1 u).trans (tri.2 u))

end Packing.BottomGridBank

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction Shortening
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Equality of deck positions used by the wired verifier's path subdivision. -/
noncomputable local instance routedCompilerDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The input to the concrete bottom box remains trivalent at every site
after subdivision along the paths of the chosen verifier witness. -/
theorem routedFine_trivalent : (W.routedFine position).Trivalent :=
  (wiredFine G d D W.trees).trivalent_subdivide
    (BooleanLayout.trivalent (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))
    (wireRoutes position W.route)

variable {C Q A : Type} [Fintype C] [Fintype Q] [Fintype A] {H : ℕ} {src dst : Q → C}
variable (N : Network D (Fin r × Fin (publicWidth G)) (fun _ => 1))
    (atSite : N.Site → C) (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (pack : (N.cellNetwork atSite pos).ChannelPacking src dst H)
    (width : A → ℕ) (owner : A → C) (lane : (Fin r × Fin (publicWidth G)) ↪ (a : A) × Fin (width a))
    (aligned : ∀ p, owner (lane p).1 = atSite (N.attach p))
    {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa)
    (v : C) (rules : ∀ u : {u : N.Site // atSite u = v}, Rule N u.val)
    {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)

/-- A bottom bank on the true routed verifier obeys the fixed compiler bounds
for every chosen cell, rule list, and multiplicity. The network parameter lets
callers use the definitionally identical network in their physical layout. -/
theorem seedBorn_compilerRows (hN : N = W.routedFine position) (copies capFine capReport : ℕ) :
    (BottomGridBank.born N atSite pos pack width owner lane aligned siteID edgeID portID
      channelID groupID v rules copies capFine capReport).CompilerRows e :=
  BottomGridBank.born_compilerRows N atSite pos pack width owner lane aligned siteID edgeID portID
    channelID groupID v rules copies capFine capReport e (hN.symm ▸ W.routedFine_trivalent position)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellObservationTail
section


/-! # The original signed observation list is independent of the guessed report tail -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open CellSparse CellAddresses Crossing
open scoped Classical


variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (state : N.Site → Site)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (sizes N state)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

theorem site_checked (merged : List (List Factor)) (base : N.Site → ℕ)
    (v : {v : N.Site // cell v=c}) (bank : ℕ → Bool) :
    (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory).guardedObservations bank =
      if ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged bank then
        (state v.val).placedObserve merged (off N cell c siteID state v) (base v.val) bank else none := by
  rw [Directory.guardedObservations,rows_observations]
  unfold Site.placedObserve
  simp only [siteRows,List.forall_mem_append,Site.placedDirectory]
  split_ifs <;> simp_all
  symm
  apply ite_eq_right
  intro hg
  exfalso
  have hn : ¬ ∀ r ∈ (state v.val).placedRows (off N cell c siteID state v) (base v.val), r.Valid merged bank := by
    push Not
    assumption
  exact hn hg

/-- The original ordered signed/gadget observations and all site checks
persist across *any* trailing binary reports, even malformed ones. -/
theorem checked_site_tail (merged : List (List Factor)) (base : N.Site → ℕ)
    (hs : ∀ v, (state v).incoming=incoming N v) (v : {v : N.Site // cell v=c})
    (locality : (state v.val).Local) (fit : ∀ r ∈ (state v.val).rows, r.BoxRefFits (state v.val).boxes.length)
    (span : base v.val+(state v.val).boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).boxes.length, merged.getD (base v.val+j) [] = (state v.val).boxes.getD j [])
    (relative : (state v.val).RelativeBoxes) (tail : List Bool) :
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID state base v,[]⟩ : Directory)
    let pre := OAI.Computability.BorderVNP.Packing.Inherited.Placement.region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let pre := OAI.Computability.BorderVNP.Packing.Inherited.Placement.region N cell c state g a x
  let shift := off N cell c siteID state v
  have ht : (∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup (pre++tail))) ↔
      ∀ r ∈ ties N cell c siteID edgeID portID state v, r.Valid merged (lookup pre) := by
    simp only [ties,List.forall_mem_map]
    exact forall_congr' fun r => imp_congr_right fun _ =>
      tie_read N cell c siteID edgeID portID state hs g a x v r merged tail
  rw [site_checked,site_checked]
  apply if_congr ht _ rfl
  rw [(state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift),
      (state v.val).placed_observe merged shift (base v.val) fit span get (relative.reachable shift)]
  apply locality
  intro j hj
  exact read_prefix N cell c state g a x tail _ ((Nat.add_lt_add_left hj shift).trans_le (off_fits N cell c siteID state v))

end Packing.Inherited.Placement

namespace Packing.Inherited.FinalCell

open CellSparse CellAddresses Crossing BankBoxOrdinal
open scoped Classical




variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (c : ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site)

omit [Fintype P] in
theorem firstBox_span {v : N.Site} (hv : v ∈ sites siteID owner c) :
    firstBox siteID owner state v + (state v).boxes.length ≤
      ((sites siteID owner c).flatMap fun u => (state u).boxes).length := by
  let bs := slots siteID fun u => (state u).boxes
  rw [← sorted_fragments siteID owner (fun u => (state u).boxes) c,← site_owner siteID owner hv]
  change _ ≤ (table owner bs (owner (siteID v))).length
  rw [split_table,List.length_append,List.length_append,before_length]
  have live : bs (siteID v) = (state v).boxes := slot_live siteID _ v
  rw [live]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

/-- All passing site wiring and actual gadget row identities are fixed before
the all-team report guesses. The proof uses the selected stable box ordinals
and the true finite OAI.Computability.BorderVNP.Packing.Inherited.Placement.region occupied by every retained site and endpoint. -/
theorem guarded_tail (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v)=cell v)
    (hin : ∀ v, (state v).incoming=incoming N v) (schema : ∀ v, (state v).Schema)
    (locality : ∀ v, (state v).Local) (relative : ∀ v, (state v).RelativeBoxes)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) (tail : List Bool) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let pre := OAI.Computability.BorderVNP.Packing.Inherited.Placement.region N cell c state g a x
    dir.guardedObservations (lookup (pre++tail)) = dir.guardedObservations (lookup pre) := by
  dsimp only
  let live := sites siteID owner c
  let merged := live.flatMap fun v => (state v).boxes
  let base := firstBox siteID owner state
  let rs := fun v => (state v).placedRows (off N cell siteID state v) (base v) ++ binding N cell siteID edgeID portID state v
  apply Directory.flatMap_guarded_congr live merged rs
  intro v hv
  have eq := (ho v).symm.trans (site_owner siteID owner hv)
  let vv : {v : N.Site // cell v=c} := ⟨v,eq⟩
  have h := Placement.checked_site_tail N cell c siteID edgeID portID state g a x merged base hin vv
    (locality v) (fun r hr => (schema v r hr).1) (firstBox_span N c siteID owner state hv)
    (fun _ hi => box_get siteID owner state hv _ hi) (relative v) tail
  subst c
  exact h

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0073
section


-- SOURCE OAI.Computability.BorderVNP.PackedSubdivisionCompilerRows
section
/-! # Compiler row bounds after physical cable subdivision

Retaining an old site adds only equality rows. Each newly born interior site
has one equality row and empty box storage. Hence subdividing the actual cables
preserves the two fixed template bounds independently of the hop count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing CellSparse Shortening
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide routes).Edge ↪ Fin n)
    (portID : P ↪ Fin np) {K : Type*} [Field K] {k : ℕ} (e : PaidIdentity K D k)

/-- The original program keeps its one-copy tables and gains only bounded
equality rows when its physical incidence words move to the selected hops. -/
theorem originalProgram_compilerRows (v : N.Site) (s : Site) (h : s.CompilerRows e) :
    (originalProgram N routes v oldID newID portID s).CompilerRows e :=
  ⟨s.schema_retain h.1 _ _,s.rowBound_retain h.2.1 (by omega) _ _,h.2.2.retain _ _⟩

/-- A newly inserted relay has exactly one equality row, including on a
zero-width cable, and its one-copy table list is empty. -/
theorem relaySite_compilerRows (j : (a : N.Edge) × Fin (routes.interior a)) :
    (relaySite N routes newID portID j).CompilerRows e := by
  apply Site.CompilerRows.of_initial
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨trivial,trivial⟩
  · intro r hr
    change r ∈ [relayRecord N routes newID portID j] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact Nat.le_refl 9
  · intro fs hs
    exact False.elim (List.not_mem_nil hs)

/-- The actual subdivided program at every physical site satisfies the same
invariant as the program on the original cable network. -/
theorem subdividePrivatePrograms_compilerRows (prior : Site.Programs N)
    (h : ∀ v, (prior v).program.CompilerRows e) (z : (N.subdivide routes).Site) :
    (subdividePrivatePrograms N routes oldID newID portID prior z).program.CompilerRows e := by
  cases z with
  | inl v => exact originalProgram_compilerRows N routes oldID newID portID e v _ (h v)
  | inr j => exact relaySite_compilerRows N routes newID portID e j

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedBornCompilerFields
section
/-! # Compiler fields of the physical prewired batch at the initial history

Every emitted seed uses its selected Boolean verifier, actual Cayley cables
and grouped external lanes. The published one-copy box capacity bounds every
relative field independently of the number of copies or the global ID range.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedFieldsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

set_option maxHeartbeats 2000000 in
/-- The genuine initial program satisfies the complete compiler invariant at any
relative scale containing its eight-row Boolean tables and public one-copy
capacity. Its private input includes the actual report suffix and every zero row. -/
theorem seedBorn_compilerFields (copies V U : ℕ) (h8 : 8 ≤ V) (room : K₀ ≤ V) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e V U := by
  have tri := W.routedFine_trivalent position
  have extent := W.seedBorn_room position c
  have relative : 3*S₀ + incoming (W.seedGrouped position) c + S₀ ≤ V :=
    ((Nat.le_add_left _ _).trans extent).trans room
  refine ⟨born_compilerRows (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ e tri,?_⟩
  exact born_splitFields (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀ V U
    (fun v => ((W.routedFine position).lane_count_le tri.1 v).trans (tri.2 v)) h8
    (W.seed_stride_le position c) (W.seed_sites_le position c) relative

/-- The published seed capacity, enlarged only to accommodate an eight-entry
gate, gives the invariant without a field-size assumption on the caller. -/
theorem seedBorn_compilerFields_canonical (copies U : ℕ) :
    (W.seedBorn position code siteID edgeID portID channelID groupID c copies).CompilerFields e (max 8 K₀) U :=
  W.seedBorn_compilerFields position code siteID edgeID portID channelID groupID c e copies (max 8 K₀) U
    (le_max_left ..) (le_max_right ..)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSignedSeedGuards
section
/-! # Guard conditions at the actual original signed verifier banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))
    {K : Type*} [Field K] {b : ℕ} (e : PaidIdentity K D b)

/-- Equality of the finite deck positions used in the prewired batch's physical bank. -/
noncomputable local instance seedGuardDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "V₀" => GridHosts.tileCount q depth
local notation3 "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation3 "S₀" => seedSiteCapacity n r q depth
local notation3 "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))
local notation3 "rules₀" => fun v => W.routedRules position (sidecarReport code) (Subtype.val v)

/-- The actual sparse original-site program is local and has only relative
box operands; the finite addresses in the cell can therefore be relocated. -/
theorem seedBorn_guard (copies : ℕ) :
    let a := W.seedBorn position code siteID edgeID portID channelID groupID c copies
    a.Local ∧ a.RelativeBoxes := by
  intro a
  constructor
  · exact born_local (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ (3*S₀) S₀ copies
      (W.seed_stride_le position c) (W.seedSlab position code siteID edgeID portID c).reportFits
  · exact born_relative (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
      (W.seedLane_aligned position) siteID edgeID portID channelID groupID c rules₀ copies (3*S₀) S₀

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepFragments
section
/-! # Reader operands through the emitted fragments and stable cell buckets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Both the live-fragment writer and the stable cell bucketer retain every physical word below their output arrays. -/
theorem afterFragments_word {w : ℕ} {before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (floor x : ℕ) (low : x<floor)
    (reserved : floor ≤ l.control ∧ floor ≤ l.quads ∧ floor ≤ b.pairs ∧ floor ≤ b.triples ∧ floor ≤ b.cursors) :
    after x=before x := by
  apply Fin.ext
  change readings after x=readings before x
  have across : readings after x=readings middle x := second.other x (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
  rw [across,first,FragmentRows.Layout.image,Function.update_of_ne (by omega : x≠l.control+29),
    Packing.BottomReports.Writer.write_outside _ _ _ _ (.inl (by omega))]

/-- The real fragment emitter updates only quadruples and control-directory slot 29.
The following stable bucketer writes only its three reserved arrays. -/
theorem afterFragments {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem before middle after : Memory w}
    (l : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {p : Fin b.rows → Fin 3 → ℕ} {s t : Bank w}
    (first : readings middle=l.image (readings before))
    (second : FragmentBucket.Result b tag p (.ofWords s middle) (.ofWords t after))
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ l.control ∧ A.next ≤ l.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors) :
    ReaderKept A entries pins boot pinMem after := by
  apply old.advance
  intro x hx
  exact afterFragments_word l b first second A.next x (hx.below packet index) reserved

end RoutingISA.ReaderKept

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots DiagonalTallyAllocation

/-- Scalar lower bounds of all later actual write regions, derived from the
single geometry placement above the physical pin arrays. The indirect geometry
controls and the sorted descriptor table have their own addressed placements. -/
theorem Layout.reader_bounds (a : Layout) (A : StartupArena) (team frame offsets control : ℕ)
    (placement : A.next ≤ a.cube.header.header) :
    let t := a.tasks team frame offsets control
    A.next ≤ a.cube.cellBank ∧ A.next ≤ a.cube.stop ∧ A.next ≤ a.fragments.quads ∧
    A.next ≤ a.fragments.pairs ∧ A.next ≤ a.fragments.triples ∧ A.next ≤ a.fragments.cursors ∧
    A.next ≤ a.fragments.external ∧ A.next ≤ a.fragments.counts ∧ A.next ≤ a.before.start ∧
    A.next ≤ a.before.merged ∧ A.next ≤ t.calls ∧ A.next ≤ t.tasks ∧ A.next ≤ a.after.start := by
  intro t
  have upper := a.cube.group_order
  have bounds := a.cube.writer_order
  have pc : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
  have cc : a.cube.cellBank ≤ a.cube.stop := Nat.le_add_right ..
  have fg : a.cube.stop ≤ a.fragments.start := by
    change a.cube.stop ≤ CubeConstants.arenaEnd a.cube.stop a.id
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have orderF : a.fragments.start ≤ a.fragments.quads ∧ a.fragments.quads ≤ a.fragments.pairs ∧
      a.fragments.pairs ≤ a.fragments.triples ∧ a.fragments.triples ≤ a.fragments.cursors ∧
      a.fragments.cursors ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.counts :=
    ⟨le_rfl,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..⟩
  have countEnd : a.fragments.counts ≤ a.before.start := by
    change a.fragments.counts ≤ a.fragments.counts+a.fragments.cells+1; omega
  have mb : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  obtain ⟨calls,tasks,endAt,_⟩ := a.task_bounds team frame offsets control
  change a.before.merged ≤ t.calls at calls
  change a.before.merged ≤ t.tasks at tasks
  have ac : t.calls ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepArguments
section
/-! # Every true argument-building stage of the signed machine preserves the residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyCellReports
open CellPacket.Supplement.Batch

/-- From the report return to the end of all private calls. The intermediate
states are the native fragment and bucket output, compact task publication,
supplemental patch, sparse exterior encoding and typed serialization. -/
theorem afterArguments {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {boot pinMem before emitted bucketed tasksAt encoded : Memory w}
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (placedFragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧
      A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (p : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fit : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((p c).parts.length+3))
    (frame : rows.frame=A.frame)
    (placedTasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (placedExterior : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    (typed : ℕ → TypedBatch.Task) (arena : rows.toLayout.Arenas (readings bucketed) w typed)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) p geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written l owned (readings patched) l.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        ReaderKept A entries pins boot pinMem final := by
  intro expanded count patched sparse s es t final calls
  have bucketKeep := afterFragments frags b emit bucket old packet index placedFragments
  have supKeep := afterSupplement rows bucketed tasksAt p geom extra fit taskImage span bucketKeep frame packet index placedTasks
  have exteriorKeep := afterSparse l owned sparse supKeep packet index placedExterior
  exact afterTypedCalls rows.toLayout (readings bucketed) arena calls exteriorKeep packet index placedTasks.1

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoom
section
/-! # Addresses of all original signed header reads in the physical startup arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open DiagonalTallyRAM DiagonalTallyAllocation DiagonalResidueRAM

variable {reserve axes groups cap width w : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)

/-- The subtotal array begins after the positive bit, padded profile and the
actual upper-triangle spelling of the declaration. -/
def rawAddress (A : StartupArena) (reserve axes groups cap : ℕ) : ℕ :=
  A.broadcastBase+1+reserve+Cube.DeclarationBits.length axes groups cap

local notation "raw" => rawAddress A reserve axes groups cap

/-- The last subtotal bit is strictly before the first private pin position.
The sparse signed program may therefore replay the same bits through every
choice of pins and every later cell preparation. -/
theorem rawAddress_room (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    A.frame+112 ≤ raw ∧ raw+l.cube.teams*l.dim*width=A.ibase ∧ A.ibase ≤ A.next := by
  refine ⟨?_,?_,?_⟩
  · unfold rawAddress StartupArena.broadcastBase StartupArena.dense; omega
  · rw [StartupArena.ibase,exactWidth]
    unfold rawAddress PositiveFields.width; omega
  · unfold StartupArena.next StartupArena.hbase; omega

/-- The chosen fixed address and physical word ceiling suffice for every numerical
room condition of the genuine parsed-claim suffix, for all legal operand counts. -/
theorem finishSeedRoom {u v k : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placement : A.next ≤ l.cube.header.header) (endFit : l.endAddress w u v k<2^w) :
    A.frame+101<l.after.start ∧ A.frame+45 ≤ raw ∧ raw+l.cube.teams*l.dim*width ≤ l.after.start ∧
    l.after.localBase+l.dim+l.cube.teams*l.dim+l.dim+l.dim+1+l.dim*w<2^w ∧
    l.dim<2^w ∧ l.after.localBase<2^w ∧ raw<2^w := by
  obtain ⟨low,last,pins⟩ := rawAddress_room l A exactWidth
  have high := (l.reader_bounds A 0 A.frame 0 0 placement).2.2.2.2.2.2.2.2.2.2.2.2
  have lower : l.after.start ≤ l.after.localBase := by
    have fresh : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact fresh.trans (Nat.le_add_right ..)
  unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits at endFit
  omega

/-- All header-seed reads are on the low side of every later public workspace. -/
theorem seedRead_before_pins {x : ℕ}
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (read : headerSeedRead A.frame raw (l.cube.teams*l.dim*width) x) : x<A.ibase := by
  obtain ⟨low,last,_⟩ := rawAddress_room l A exactWidth
  exact headerSeedRead_below read (by omega) last.le

/-- The private pin choice affects only the row and column banks after the
subtotal bit interval, including the saved pin position for every physical lane. -/
theorem HeaderSeed.afterPins {pub : Arg → Word w} {team : ℕ} {m : Memory w} {pins : Pins.Layout}
    (chosen : ℕ → Bool) (seed : HeaderSeed l p pub raw team m)
    (frame : (pub 0).val=A.frame) (ibase : pins.ibase=A.ibase) (hbase : pins.hbase=A.hbase)
    (exactWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width) :
    HeaderSeed l p pub raw team (Pins.preparedMemory pins chosen m pins.count) := by
  apply seed.transfer
  intro x read
  have before := seedRead_before_pins l A exactWidth (frame ▸ read)
  apply Pins.preparedMemory_other
  · intro i _; rw [ibase]; omega
  · intro i _ _; rw [hbase]; unfold StartupArena.hbase; omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderReplay
section
/-! # Retaining the parsed subtotal array through real cell argument preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator CellPacket.Supplement.Batch

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable (pub : Arg → Word w) (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size

/-- The four physical open stages retain the parsed tally from the output of the
owned vertex scan. Their only earlier write is the count of the compact cell list. -/
theorem HeaderSeed.afterControls (H : OpenSuffix.Inputs) {mac : TeamOpcode.Macros w 8} {r m es t mt}
    (old : seed m) (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt)
    (host : let h := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < h.count,∀ side,h.Owned (readings m) i side → A.next ≤ h.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterControls_word H ready run A.next x ((seedRead_before_pins l A size hx).trans_le next)
    (frame ▸ headerSeedRead_other hx lower (j:=90) (by decide) (by decide)) host tables

/-- Realized dynamic cell reports retain the common subtotal words and boot
addresses while they publish the new sparse descriptor count. -/
theorem HeaderSeed.afterReports {banks : CellBanks.Layout} {layout : ReportLayout} {cs : List (ReportCell layout)}
    {q : ReportCursor} {m mt : Memory w} (old : seed m) (alloc : ReportAllocation l.before l.after banks layout cs q)
    (image : readings mt=applyWrites (readings m) (prepareWrites cs q)) (head : layout.frame=A.frame)
    (placed : A.next ≤ banks.bankStart) : seed mt := by
  apply old.transfer
  intro x hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  rw [frame] at hx
  exact ReaderKept.afterReports_word alloc image x ((seedRead_before_pins l A size hx).trans_le (next.trans placed))
    (head ▸ headerSeedRead_other hx lower (j:=35) (by decide) (by decide))

/-- The complete executed argument preparation and private calls retain the
signed boot words and the originally transmitted claim. No report address is
inferred from the sparse exterior subsequently passed to the private cell. -/
theorem HeaderSeed.afterArguments {before emitted bucketed tasksAt encoded : Memory w} (old : seed before)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (fragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧ A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (packet : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((packet c).parts.length+3))
    (head : rows.frame=A.frame)
    (tasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (ext : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (exterior : A.next ≤ ext.compact ∧ A.next ≤ ext.tasks ∧ A.next ≤ ext.counts)
    (typed : ℕ → TypedBatch.Task) (ar : rows.toLayout.Arenas (readings bucketed) w typed)
    {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) packet geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written ext owned (readings patched) ext.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        seed final := by
  intro expanded count patched compact s es t final calls
  apply old.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have low := (seedRead_before_pins l A size hx).trans_le next
  have apart := headerSeedRead_other hx lower (j:=90) (by decide) (by decide)
  exact (ReaderKept.afterTypedCalls_word rows.toLayout (readings bucketed) ar calls x (low.trans_le tasks.1)).trans
    ((ReaderKept.afterSparse_word ext owned compact A.next x low exterior).trans
      ((ReaderKept.afterSupplement_word rows bucketed tasksAt packet geom extra room taskImage span A.next x low
        (head ▸ apart) tasks).trans (ReaderKept.afterFragments_word frags b emit bucket A.next x low fragments)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoute
section
/-! # The parsed signed claim at the genuine route and owned traversal return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots JointHeader SignedTaskArena


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxRecDepth 9000 in
/-- The original parsed header lies below all packet banks. Every genuine route,
fixed table installation and owned traversal preserves each of its physical words
except the two published frame counts. -/
theorem SharedWriters.returned_header_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (lo : x<sa.cube.header.header)
    (shared : x≠(F.pub u 0).val+13) (owned : x≠(F.pub u 0).val+46) :
    readings (F.output u) x=src u x := by
  have setup := writer.owned_setup symbols handoff receipt u
  let frame := CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  let base := CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  obtain ⟨_,installed⟩ := handoff.install u
  have install := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
    frame base sa.id (handoff.fits u) (handoff.fields u)
  have image := ((install.asTest (OAI.Computability.BorderVNP.RoutingISA.LocalRow.detOfUnsigned _ (CubeConstants.install_unsigned sa.id).1)).sound installed).2
  have below : x<sa.cube.stop := by
    obtain ⟨_,_,_,publicBase,pair,cell⟩ := sa.cube.separated
    have primary := sa.cube.group_order.1
    omega
  have kept := ReaderKept.afterOwned_word sa.cube template sa.id image setup (F.path u) x ⟨by omega,below⟩ owned
  have old := writer.returned_static sa.cube (readings (H u).pub 0) count (handoff.table u) u x
    (lo.trans_le (Evaluator.secondary_le_records sa.cube)) (by rw [handoff.frame]; simpa only [handoff.pub,readings] using shared)
  exact (congrArg Fin.val kept).trans old

/-- On the positive branch the original arbitrary parsed claim, the descriptor
pointer and machine width all survive into the recovered owned return. -/
theorem SharedWriters.returned_header_seed {reserve axes groups cap width : ℕ}
    (A : StartupArena) (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (prior : Memory w) (frame : (F.pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim width)
    (position : A.next ≤ sa.cube.header.header) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed sa p (F.pub u) raw u.val prior →
    (∀ x,headerSeedRead A.frame raw (sa.cube.teams*sa.dim*width) x → src u x=readings prior x) →
    HeaderSeed sa p (F.pub u) raw u.val (F.output u) := by
  intro raw seed before
  apply seed.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,endPins⟩ := rawAddress_room sa A size
  have under := (seedRead_before_pins sa A size hx).trans_le (endPins.trans position)
  exact Fin.ext ((writer.returned_header_word sa symbols handoff receipt u x under
    (frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide))
    (frame ▸ headerSeedRead_other hx lower (j:=46) (by decide) (by decide))).trans (before x hx))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepActual
section
/-! # Recovering reader words from actual returns and length-only allocation bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyRAM

/-- Any real pin return initiates the four-region preservation theorem, including
when the team has no guesses. The guess is recovered from the physical run. -/
theorem of_pin_return {w : ℕ} (A : StartupArena) (l : Pins.Layout) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (boot : Memory w) (bank : Bank w) (p : Pins.Return pub mac bank boot)
    (frame : Pins.Frame l (readings pub) (readings boot)) (frameFit : readings pub 0+24 < 2^w)
    (teams : 0 < l.teams) (stride : l.stride < 2^w) (count : l.count < 2^w)
    (width : l.width ≤ l.count) (fit : Pins.LoopFits w l)
    (entries pins : ℕ) (packet : entries*w ≤ A.copied) (row : l.ibase=A.ibase) (col : l.hbase=A.hbase) :
    ReaderKept A entries pins boot p.val.2.2 p.val.2.2 := by
  obtain ⟨E,eff⟩ := Pins.preparePins_exact l pub mac boot bank frame frameFit teams stride count width fit
  obtain ⟨bits,rfl⟩ := E.surjective p
  rw [(eff bits).2.2.2.2]
  exact of_prepared A l (Pins.extendGuess bits) boot entries pins packet row col

/-- The actual length-only fragment arena is placed above the reader's full pin
arrays, and the only low indirect store uses the geometric controls. Thus every
return of the linked row emitter and stable bucketer retains the reader image. -/
theorem after_fragment_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (l : SignedTaskArena.Layout) (ctl u v k : ℕ) :
    let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
    f.Fits w (readings m) → readings m (readings pub 0+92)=ctl →
    (∀ i : Fin 37, readings m (ctl+i.val)=l.controls i.val) → readings pub 0+112 ≤ ctl →
    ctl+37 ≤ l.fragments.quads → f.host.count=l.cube.cables →
    readings m (readings pub 0+9) ≤ l.cube.maxRows → readings m (readings pub 0+11)=l.cube.cells →
    l.endAddress w u v k < 2^w → A.next ≤ l.cube.header.header → A.next ≤ ctl →
    entries*w ≤ A.copied → pins ≤ A.count →
    ∀ {boot pinMem es t mt}, ReaderKept A entries pins boot pinMem m →
      Runs pub mac FragmentRows.emitBucket r m es t mt → ReaderKept A entries pins boot pinMem mt := by
  intro f fit ptr words low below cables raw cells hi placed ctrl packet index boot pinMem es t mt kept run
  obtain ⟨_,_,_,rr,_,_,s,middle,_,first,_,result⟩ := FragmentRows.emitBucket_run pub mac r m l ctl u v k fit ptr words
    low below cables raw cells hi
  obtain ⟨_,rfl,rfl⟩ := run.unique_of_deterministic (by decide) rr
  have all := l.reader_bounds A 0 (pub 0).val 0 ctl placed
  have control : f.control=ctl := ptr
  have quads : f.quads=l.fragments.quads := by
    change readings m (readings m (readings pub 0+92)+28)=l.fragments.quads
    rw [ptr]
    exact words ⟨28,by decide⟩
  apply afterFragments f _ first result kept packet index
  exact ⟨control ▸ ctrl,quads ▸ all.2.2.1,all.2.2.2.1,all.2.2.2.2.1,all.2.2.2.2.2.1⟩

/-- All returns of the complete sparse external compression code preserve the
original reader words, with no condition on their values. -/
theorem after_sparse_return {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {boot pinMem : Memory w} (r : Bank w) (m : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (frame : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frameFit : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    {es t mt} (path : Runs pub mac SparseExterior.prepare r m es t mt) :
    ReaderKept A entries pins boot pinMem mt := by
  obtain ⟨_,_,_,canonical,_,image,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) r m l owned frame loaded
    frameFit header initial safe
  obtain ⟨_,_,rfl⟩ := path.unique_of_deterministic (by decide) canonical
  exact afterSparse l owned image old packet index room

/-- The genuine signed subtotal suffix uses a reached, count-dependent record
interval, while the reader's original fields lie below the entire reservation
for all legal counts. This uses only the public geometry floor and the occupied
count bound to discharge the two lower-address requirements. -/
theorem after_finish {w : ℕ} (A : StartupArena) (entries pins : ℕ) (l : SignedTaskArena.Layout)
    (raw dim teams team width : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s u : Bank w) (boot pinMem m mu : Memory w) (earlier : List (TeamRAM.Event w))
    (os : List DiagonalTallyMaterialize.Operand) (xs : List (List Bool))
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      s m earlier u mu) (selected : ∀ x < l.after.start, x ≠ (pub 0).val+35 → mu x=m x)
    (input : AlignedAllocationInput (l.after.arenaFor os.length raw dim teams team width) pub mu os xs l.after.descriptors)
    {es t mt} (run : Runs pub mac (Evaluator.finishExpansion Evaluator.signedOccurrences) s m es t mt)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (placement : A.next ≤ l.cube.header.header) (capacity : os.length ≤ l.after.bound.operands)
    (before : ReaderKept A entries pins boot pinMem m) : ReaderKept A entries pins boot pinMem mt := by
  have bounds := l.reader_bounds A team (pub 0).val 0 0 placement
  have reserve : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
  have fit := l.after.arena_lower capacity raw dim teams team width
  exact signedFinish_readerKept A entries pins pub mac _ s u boot pinMem m mu earlier os xs _ l.after.start
    prepared selected input run frame packet index ⟨by omega,by omega⟩ before

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalTallySignedHeaderWriters
section
/-! # The original signed header on the shared writer’s physical input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA.Evaluator RoutingISA.Transmission

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size in
/-- Reconstruction, private slot placement, and the actual demand-directory
publication preserve the previously copied claim in the post-pin image. -/
theorem HeaderSeed.afterEpochs {o : ℕ} {s t : Bank w} {pinMem : Memory w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (input : seed pinMem)
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s pinMem fresh dest clock out es t geom)
    (placement : PrivatePlacement.Layout) (image : placement.Image (readings geom) placement.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row)
    (low : A.next ≤ fresh ∧ A.next ≤ placement.raw ∧ A.next ≤ placement.scratch ∧ A.next ≤ base) :
    seed (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  exact ReaderKept.afterEpochs_word geometry placement image base rows A.next x low
    ((seedRead_before_pins l A size hx).trans_le next) (frame ▸ headerSeedRead_other hx lower (j:=9) (by decide) (by decide))

include frame size in
/-- From the actual public schedule return, the genuine shared-row writer’s input
contains the same parsed fields and reference operands as the original geometry. -/
theorem HeaderSeed.sharedInput {R : ℕ} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration l.cube.n l.cube.header.d} {group : Fin l.cube.header.d → Fin (R+1)} {pins : Pins.Layout}
    {s t : Bank w} {mem mt : Memory w} {es}
    (H : WriterHistory l.cube.n (Tally.selectorWidth l.cube.n l.cube.K l.cube.h) pub mac s mem es t mt)
    (cert : ReturnedWriters l.cube D pp lp owner decl group pins H) (input : seed mem)
    (placed : A.next ≤ l.cube.header.header) : seed H.sharedInput := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have primary := (seedRead_before_pins l A size hx).trans_le (next.trans placed)
  have ne : x≠(pub 0).val+13 := frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide)
  have data : x<(DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    cert.emission.demand.records ▸ primary.trans_le (secondary_le_records l.cube)
  rw [H.dataImage cert.emission.demand.ready,DataWriter.publish,Function.update_of_ne ne,
    Directory.ISA.putWords_outside _ _ _ _ (.inl data)]
  exact cert.low x primary

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderFinish
section
/-! # Addressed reader sources on the chosen positive team's native finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction.ProcessorSlots DiagonalTallyRAM DiagonalTallyMaterialize DiagonalResidueRAM
open scoped BigOperators

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- From the supplied records and their local subtotal, the actual positive
team's chosen returning bank keeps the original reader operands and contains
the global sums of the same physical rows. The suffix has no guess tape. -/
theorem reader_finish (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (entryCount pins raw d teams team width : ℕ)
    (os : List Operand) (rows : Fin teams → Fin d → ℕ)
    (bank : Bank w) (selected : Memory w) (events : List (TeamRAM.Event w))
    (pd : l.dim=d) (pt : l.cube.teams=teams) :
    let mac := install gen n S.routines
    let r := cellBank S.pub mac p.2.val.2.1 p.2.val.2.2
    let ar := l.after.arenaFor os.length raw d teams team width
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      r p.2.val.2.2 events bank selected →
    (∀ k < l.after.start, k ≠ (S.pub 0).val+35 → selected k=p.2.val.2.2 k) →
    ∀ input : AlignedAllocationInput ar S.pub selected os (broadcast width rows) l.after.descriptors,
    (∀ c : Fin d, ar.localRow os c.val=rows ⟨team,input.fit.team⟩ c) →
    (∀ i c, rows i c<2^width) → (∀ c, ∑ i,rows i c<2^w) →
    (S.pub 0).val=A.frame → entryCount*w ≤ A.copied → pins ≤ A.count →
    A.next ≤ l.cube.header.header → os.length ≤ l.after.bound.operands →
    ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
      ReaderKept A entryCount pins S.memory (S.pins p.1).val.2.2 (S.finish p ok).val.2.2 ∧
      ∀ c : Fin d,∀ j<w, (S.finish p ok).val.2.2 (l.tallyBits+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  intro mac r ar prep keep input localCounts rowFit sumFit frame packet ix geom cap before
  obtain ⟨es,t,mt,run,_,_,sum⟩ := signedFinish_runs ar S.pub mac r bank p.2.val.2.2 selected events
    os l.after.descriptors (traceCost events) rows prep le_rfl input localCounts rowFit sumFit
  have saved := ReaderKept.after_finish A entryCount pins l raw d teams team width S.pub mac
    r bank S.memory (S.pins p.1).val.2.2 p.2.val.2.2 selected events os (broadcast width rows)
    prep keep input run frame packet ix geom cap before
  rw [(S.finish_matches p ok run).2.2]
  refine ⟨saved,?_⟩
  have dst : (ar.bitFrame w).dst=l.tallyBits := by
    simpa only [pd,pt] using l.tallyBits_actual cap raw team width w
  intro c j hj
  rw [←dst]
  exact sum c j hj

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P127
section


-- ORIGINAL MODULE OAI.Fused.W0081
section


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterPreparedColumns
section
/-! # Recovering the host's source columns from the native interval and pair-directory images -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow VPVNP.BurstRAM Physical Physical.Owned Tally


variable {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {w frame controls R broadcast : ℕ}
variable {axis : Fin (ar.n+1)} {before dir orig after mem : ℕ → ℕ}

/-- Geometry of the genuine processed cable and chooser arrays. Every cable row is
stored below the secondary header, and its labels and ordinal belong to the public arena. -/
structure CableColumns (ar : CubeArena.Layout) (frame : ℕ) (il : NativeIntervals.Layout) (before : ℕ → ℕ) : Prop where
  labels : il.labels = ar.publicBase
  ordinals : il.ordinals = ar.ordinalBase
  cables : frame+112 ≤ il.cables ∧ il.cables+3*il.count ≤ ar.header.header
  count : il.count ≤ ar.cables
  endpoints : ∀ i < il.count, il.src before i < ar.cells ∧ il.dst before i < ar.cells

/-- Actual pre-transmission directory construction and the returned interval image
supply all host columns, including unused rows and diagonal or antipodal label pairs.
Only memory words outside the evaluator's mutating arrays are transported. -/
theorem residentRows_of_columns (l : Layout) (space : CableColumns ar frame il before)
    (fit : NativeIntervals.Layout.Fits il w before) (interval : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x = orig x)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) orig after)
    (primary : frame+112 ≤ ar.header.header)
    (transfer : ∀ x, x < ar.records → (x < ar.header.header+13 ∨ ar.publicBase ≤ x) →
      x ≠ frame+13 → x ≠ frame+46 → mem x = after x)
    (shape : l.count = il.count ∧ l.alphabet = il.alphabet ∧ l.cables = il.cables ∧ l.labels = il.labels ∧
      l.ordinals = il.ordinals ∧ l.pairs = ar.pairDirectory)
    (banks : l.blocks = ar.header.blocks ∧ l.bc = ar.h*ar.b ∧ l.bankWidth = bankWidth ar.n ar.b ar.h ar.K ar.s ∧
      l.selectorWidth = selectorWidth ar.n ar.K ar.h) :
    ResidentRows l il before dir mem ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  obtain ⟨num,alpha,cables,labels,ordinals,pairs⟩ := shape
  obtain ⟨scheduled,result,written⟩ := entry.image
  obtain ⟨hdr,labHi,group,owners,pairEnd,hostEnd,_,_⟩ := ar.writer_order
  have groupLow : ar.publicBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans labHi
  have power : ar.powerBase ≤ ar.groupWeights := (Nat.le_add_right ..).trans ar.group_order.2.2.2.2.2.2.2.1
  have above (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = after x :=
    transfer x hi (.inr lo) (by omega) (by omega)
  have selected (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.powerBase) : mem x = dir x :=
    (above x lo (by omega)).trans ((scheduled_before ar result written.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans
      (array_word ar dir broadcast lo hi))
  have cable (r : Fin il.count) (off : ℕ) (lim : off < 3)
      (word : il.cables+3*r.val+off ∈ [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,
        il.labels+il.src before r.val,il.labels+il.dst before r.val]) :
      mem (il.cables+3*r.val+off) = before (il.cables+3*r.val+off) := by
    have bounds := space.cables
    have valid := r.isLt
    have preserve := fit.input r.val valid _ word
    exact (transfer _ (by omega) (.inl (by omega)) (by omega) (by omega)).trans
      ((entry.low _ (by omega)).trans ((low _ (by omega)).symm.trans (interval.outside _ preserve.1 preserve.2)))
  have endpoints (r : Fin il.count) : l.cell mem r.val false = il.src before r.val ∧
      l.cell mem r.val true = il.dst before r.val ∧ l.width mem r.val = il.width before r.val := by
    simp only [Layout.cell,Layout.width,NativeIntervals.Layout.src,NativeIntervals.Layout.dst,NativeIntervals.Layout.width,
      cables,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
    exact ⟨cable r 0 (by decide) (by simp),cable r 1 (by decide) (by simp),cable r 2 (by decide) (by simp)⟩
  have labelHi := (arena_label_arrays ar).2.1
  have ordinalLo := ar.group_order.2.2.2.2.2.1
  have ordinalEnd : ar.ordinalBase+ar.cables = ar.powerBase := rfl
  refine ⟨num,alpha,endpoints,?_,?_,?_,banks⟩
  · intro r side
    rw [labels]
    have valid := space.endpoints r.val r.isLt
    have cell : l.cell mem r.val side < ar.cells := by cases side <;> first
      | exact (endpoints r).1 ▸ valid.1
      | exact (endpoints r).2.1 ▸ valid.2
    have atLabel : il.labels+l.cell mem r.val side ∈
        [il.cables+3*r.val,il.cables+3*r.val+1,il.cables+3*r.val+2,il.labels+il.src before r.val,il.labels+il.dst before r.val] := by
      cases side
      · simp [(endpoints r).1]
      · simp [(endpoints r).2.1]
    have preserve := fit.input r.val r.isLt _ atLabel
    exact (selected _ (space.labels ▸ Nat.le_add_right ..) (by rw [space.labels]; omega)).trans (interval.outside _ preserve.1 preserve.2)
  · intro r
    rw [ordinals]
    have bound := r.isLt.trans_le space.count
    exact selected _ (space.ordinals ▸ ordinalLo.trans (Nat.le_add_right ..)) (by rw [space.ordinals]; omega)
  · have result := Padding.tripleWords_of_image (n := ar.n) written.pairRows rfl
    intro u v
    let x := ar.pairDirectory+3*(HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v)
    have pos : ar.publicBase ≤ x := by dsimp only [x]; omega
    have upper : x+2 < ar.records := by
      have key := (finProdFinEquiv (finFunctionFinEquiv u,finFunctionFinEquiv v)).isLt
      change HostAddress.code v+ar.header.d^(ar.n+1)*HostAddress.code u < ar.header.d^(ar.n+1)*ar.header.d^(ar.n+1) at key
      have small : HostAddress.code u*ar.header.d^(ar.n+1)+HostAddress.code v < ar.alphabet^2 := by
        simpa only [CubeArena.Layout.alphabet,pow_two,Nat.add_comm,Nat.mul_comm] using key
      dsimp only [x]; omega
    rw [pairs]
    exact ⟨(above x pos (by omega)).trans (result u v).1,(above _ (by omega) (by omega)).trans (result u v).2.1,
      (above _ (by omega) upper).trans (result u v).2.2⟩

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeHostScatterChooserReceipt
section
/-! # The real physical cable numbering at a returning label and interval computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Crossing Physical MeanChoice RoutingISA LocalRow NativeIntervals VPVNP.BurstRAM

variable {D w : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A] {ar : CubeArena.Layout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {m dir : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual label and interval return supplies the intermediate RAM, interval
image, native cable endpoint bounds and physical edge order needed by the host. -/
theorem chooser_columns (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m events z dir) :
    let orig := readings m
    let frame := (pub 0).val
    let t := LabelIndex.layout frame orig
    let il := chooserLayout t frame (orig (frame+48)) (orig (frame+57)) (orig (frame+58))
    ∀ (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (positive : 0 < ar.header.d) (alphabet : ar.header.d^(ar.n+1) = t.labels),
      MeanChoice.RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t orig fit.endpoints)
        cells (edges.sumMap data) →
      t.deliveries+t.deliveryCount*7 ≤ il.labels → frame+112 ≤ t.cables →
      t.cables+3*t.cableCount ≤ ar.header.header → t.cells=ar.cells → t.cableCount ≤ ar.cables →
      il.labels=ar.publicBase → il.ordinals=ar.ordinalBase →
      ∃ before : Memory w, il.Image (readings before) il.count (readings dir) ∧ il.Fits w (readings before) ∧
        il.Fields (readings before) ∧ CableColumns ar frame il (readings before) ∧
        (∀ x < ar.publicBase, readings dir x = orig x) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell))) (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count),
          (∀ e, row (ord e) = edges e) ∧ NativeIntervals.PhysicalRows N cell il (readings before) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) ar.n ar.header.d positive)
            (productCode ar.n ar.header.d il.alphabet alphabet) := by
  intro orig frame t il cells edges data positive alphabet placed dataEnd above below nCells cableBound lab ordinal
  obtain ⟨_,mid,before,_,_,chooser,interval⟩ := CellDispatch.seq_split run
  have chooserTrace := native_chooser_rows N cell recv dataWidth pub mac ar.n ar.header.d positive r m fit.endpoints cells
    edges data alphabet placed fit.allocated fit.cables dataEnd fit.heads (by have lo := fit.frame; have hi := fit.heads; omega) fit.means fit.envelope
  obtain ⟨_,u,m',canon,_,off,codes,ord,row,aligned,physical⟩ := chooserTrace
  obtain ⟨_,rfl,rfl⟩ := chooser.unique_of_deterministic (by decide) canon
  have keep (a : ℕ) (ha : a < il.labels) : readings before a = orig a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings before (il.labels+i.val) < t.labels := by
    have pos := pow_pos positive (ar.n+1)
    have shape : ar.header.d^(ar.n+1)-1+1 = t.labels := by omega
    exact (codes i).trans_lt ((Physical.tableCodes t orig fit.endpoints (ar.header.d^(ar.n+1)-1) i).isLt.trans_le shape.le)
  have room := chooser_interval_fits t orig (readings before) frame il.labels il.widths il.ordinals w
    fit.endpoints keep bound fit.positive fit.cables fit.frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (frame+j) (by have lo := fit.frame; change frame+58 < il.labels at lo; omega)
  have fields : il.Fields (readings before) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
    field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨_,_,_,actual,_,_,img⟩ := run_prepare pub mac il mid before room rfl fields
  obtain ⟨_,_,rfl⟩ := interval.unique_of_deterministic (by decide) actual
  refine ⟨before,img,room,fields,⟨lab,ordinal,⟨above,below⟩,cableBound,?_⟩,?_,ord,row,aligned,physical⟩
  · intro i hi
    have old := fit.endpoints.cables i hi
    have cab := fit.cables
    change t.cables+t.cableCount*3 ≤ il.labels at cab
    have hs : il.src (readings before) i = (LabelIndex.cableAt t orig i).src := by
      change readings before (t.cables+3*i) = orig (t.cables+i*3)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    have hd : il.dst (readings before) i = (LabelIndex.cableAt t orig i).dst := by
      change readings before (t.cables+3*i+1) = orig (t.cables+i*3+1)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    exact ⟨hs ▸ nCells ▸ old.1,hd ▸ nCells ▸ old.2⟩
  · intro x hx
    have wi : il.labels+t.cells ≤ il.widths := fit.widths
    have oi : il.widths+t.labels^2 ≤ il.ordinals := fit.ordinals
    have lo : x < il.labels := lab ▸ hx
    exact (img.outside x (by omega) (by omega)).trans (keep x lo)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedHostColumns
section
/-! # Source rows at the physical host program after a genuine distributed return -/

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

/-- The complete returned team image retains the input of the actual data descriptor
compiler at every immutable low geometry or public table word below the records. -/
theorem SharedWriters.owned_data_input_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ readings (H u).pub 0+13) (directory : x ≠ readings (H u).pub 0+46) :
    readings (F.output u) x = readings W.dataInput x := by
  have no13 : x ≠ g.frame+13 := (handoff.frame u) ▸ emitter
  have no46 : x ≠ readings (F.pub u) 0+46 := (handoff.pub u) ▸ directory
  have returned := writer.owned_output_static symbols handoff receipt u x before extent no13 no46
  have same : W.sharedInput x = W.dataInput x := by
    rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (show x ≠ ((H u).pub 0).val+13 from emitter),
      Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]
  exact returned.trans ((congrFun source x).trans (congrArg Fin.val same))

/-- At an actual owned return, the host reads exactly the true cells, widths, chosen
product labels, within-bin ordinal and packet triples from the physical geometry.
The table indices and all five dynamic host sizes refer to that team's returned RAM. -/
theorem SharedWriters.owned_host_columns (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (il : NativeIntervals.Layout) (before dir : ℕ → ℕ)
    (interval : il.Image before il.count dir) (fit : il.Fits w before)
    (fields : il.Fields before) (atFrame : il.frame = readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il before) (widths : il.widths = ar.widthBase)
    (low : ∀ x < ar.publicBase, dir x = readings initial x)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91) = ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selWidth : readings initial (il.frame+94) = Tally.selectorWidth ar.n ar.K ar.h) :
    HostScatter.ResidentRows (HostScatter.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u)))
      il before dir (readings (F.output u)) ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  let out := readings (F.output u)
  let host := HostScatter.Layout.fromFrame il.frame out
  have base : readings (F.pub u) 0 = il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have gFrame : g.frame = il.frame := (handoff.frame u).trans atFrame.symm
  have primary : il.frame+112 ≤ ar.header.header := atFrame ▸ (handoff.room u).primary
  have same (x : ℕ) (hx : x < ar.records) (extents : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
      (emitter : x ≠ il.frame+13) (directory : x ≠ il.frame+46) : out x = readings W.dataInput x := by
    exact writer.owned_data_input_static symbols handoff receipt u W ready records source x hx extents
      (atFrame ▸ emitter) (atFrame ▸ directory)
  have htop := ar.writer_order.1
  have original (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = readings initial (il.frame+j) := by
    have lo := (Nat.add_lt_add_left hj _).trans_le primary
    exact (same _ (lo.trans_le (secondary_le_records ar)) (.inl (by omega)) (Nat.add_left_cancel.mt h13)
      (Nat.add_left_cancel.mt h46)).trans (entry.low _ lo)
  have beforeFrame (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : out (il.frame+j) = before (il.frame+j) := by
    have lo : il.frame+j < ar.publicBase := by omega
    have wi := ar.group_order.2.2.2.2.1
    have oi := ar.group_order.2.2.2.2.2.1
    have unchanged := interval.outside (il.frame+j) (by rw [widths]; omega) (by rw [space.ordinals]; omega)
    exact (original j hj h13 h46).trans ((low _ lo).symm.trans unchanged)
  have ptrs := handoff.source u
  have keep (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = src u (il.frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ ((Nat.add_lt_add_left hj _).trans_le
      (primary.trans (secondary_le_records ar))) (.inl (by omega)) (gFrame ▸ Nat.add_left_cancel.mt h13)
      (base ▸ Nat.add_left_cancel.mt h46)
  have hd : out (il.frame+63) = ar.header.header := (keep 63 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.header)
  have payload : out (il.frame+61) = ar.h*ar.b := (keep 61 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.bc)
  have hostHeader : out (ar.header.header+7) = ar.header.blocks := by
    obtain ⟨_,_,_,_,pairEnd,hostEnd,_,_⟩ := ar.writer_order
    have group := ar.group_order
    apply (writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [gFrame]; omega) (by rw [base]; omega)).trans
    exact ptrs.setup.blocks
  rw [base]
  apply HostScatter.residentRows_of_columns host space fit interval low entry primary same
  · obtain ⟨c,num,lab,alpha,_,ordinal⟩ := fields
    exact ⟨(beforeFrame 7 (by decide) (by decide) (by decide)).trans num,
      (beforeFrame 56 (by decide) (by decide) (by decide)).trans alpha,
      (beforeFrame 6 (by decide) (by decide) (by decide)).trans c,
      (beforeFrame 48 (by decide) (by decide) (by decide)).trans lab,
      (beforeFrame 58 (by decide) (by decide) (by decide)).trans ordinal,
      (original 91 (by decide) (by decide) (by decide)).trans pair⟩
  · exact ⟨by change out (out (il.frame+63)+7) = _; rw [hd,hostHeader],payload,
      (original 93 (by decide) (by decide) (by decide)).trans packetWidth,
      (original 94 (by decide) (by decide) (by decide)).trans selWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostRetention
section
/-! # Original geometry and true cell banks at the returned host memory

The data writer appends its real records and publishes their count. The
shared routing, deck installation and arbitrary owned-group return preserve
the earlier geometry and the true directory columns. This transports whole
profile bank regions as well as each scalar word that the host scatter needs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- Returned physical words on the two public regions of the host pass. -/
structure HostRetention (a : CubeArena.Layout) (frame : ℕ) (initial written returned : ℕ → ℕ) : Prop where
  primary : frame+112 ≤ a.header.header
  lower : ∀ x < a.header.header, x≠frame+13 → x≠frame+46 → returned x=initial x
  tables : ∀ x, a.publicBase ≤ x → x<a.records → returned x=written x

variable {a : CubeArena.Layout} {frame : ℕ} {initial written returned : ℕ → ℕ}
variable (h : HostRetention a frame initial written returned)
include h

/-- The same retention starts at the genuine native directory output when
the immutable lower region is read there. Thus the bundle headers may use
the actual receiving bank written by the directory program. -/
theorem HostRetention.from_written (low : ∀ x<a.header.header, written x=initial x) :
    HostRetention a frame written written returned :=
  ⟨h.primary,fun x hx ne13 ne46 => (h.lower x hx ne13 ne46).trans (low x hx).symm,h.tables⟩

/-- The ten public frame fields of the signed post-ownership suffix. -/
theorem HostRetention.open_frame : ∀ j ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ),
    returned (frame+j)=initial (frame+j) := by
  intro j hj
  have base := h.primary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  apply h.lower <;> omega

/-- Every profile or packed cable word above the complete boot frame and below
the secondary header survives all the native programs. -/
theorem HostRetention.geometry {start : ℕ} (low : frame+112 ≤ start) : ∀ x, start ≤ x → x<a.header.header → returned x=initial x :=
  fun x hx high => h.lower x high (by omega) (by omega)

/-- Every routing-header pointer used at the host pass is still the real geometry pointer. -/
theorem HostRetention.header {origin J : ℕ} (hdr : RoutingOutputs.Header frame origin a.cables a.cells J initial) :
    RoutingOutputs.Header frame origin a.cables a.cells J returned := by
  have keep (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : returned (frame+j)=initial (frame+j) :=
    h.lower _ ((Nat.add_lt_add_left hj frame).trans_le h.primary) (by omega) (by omega)
  exact ⟨(keep 6 (by decide) (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide) (by decide)).trans hdr.ends⟩

/-- All second words of the native two-word cell directory are still available. -/
theorem HostRetention.banks : ∀ c<a.cells, returned (a.hostDirectory+c*2+1)=written (a.hostDirectory+c*2+1) := by
  intro c hc
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.writer_order
  apply h.tables <;> omega

end FiniteEvaluator.CubeAllocation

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

/-- Read the earlier geometry and actual native directory image through the
observed transmission and arbitrary return of the owned program. -/
theorem SharedWriters.owned_host_retention (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ)
    (entry : NativeEntry ar (readings (H u).pub 0) controls decl.1 R profile (readings initial) (readings W.dataInput)) :
    CubeAllocation.HostRetention ar (readings (F.pub u) 0) (readings initial) (readings W.dataInput) (readings (F.output u)) := by
  let frame := readings (H u).pub 0
  have base : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have primary := (handoff.room u).primary
  change frame+112 ≤ ar.header.header at primary
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  rw [base]
  obtain ⟨header,labels,weights,owners,pair,host,_,_⟩ := ar.writer_order
  refine ⟨primary,fun x lo ne13 ne46 => (keep x (by omega) (.inl (by omega)) ne13 ne46).trans (entry.low x lo),?_⟩
  intro x low high
  exact keep x high (.inr low) (by omega) (by omega)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedPaddingWidths
section
/-! # Actual occupied-width pointer and full square array after the owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.Evaluator RoutingISA.CubeArena RoutingISA.LocalRow


/-- The original interval directory supplies both the width-array pointer and
all its occupied bin widths in the later returned host memory. -/
theorem owned_widths {ar : CubeArena.Layout} {il : NativeIntervals.Layout} {frame controls R broadcast : ℕ}
    {axis : Fin (ar.n+1)} {before dir initial written mem : ℕ → ℕ}
    (keep : FiniteEvaluator.CubeAllocation.HostRetention ar frame initial written mem)
    (entry : NativeEntry ar frame controls axis R (powerHeaderImage ar broadcast dir) initial written)
    (atFrame : il.frame=frame) (fields : il.Fields before) (image : il.Image before il.count dir)
    (low : ∀ x < ar.publicBase, dir x=initial x) (width : il.widths=ar.widthBase) (ord : il.ordinals=ar.ordinalBase) :
    mem (frame+57)=ar.widthBase ∧ ∀ k < ar.alphabet^2, mem (ar.widthBase+k)=dir (il.widths+k) := by
  have primary := keep.primary
  have header := ar.writer_order.1
  obtain ⟨_,_,_,_,widthLo,ordinalLo,_,powHi,groupHi,teamHi,pairHi,hostHi,recordHi⟩ := ar.group_order
  have widthEnd : ar.widthBase+ar.alphabet^2=ar.ordinalBase := rfl
  have ordEnd : ar.ordinalBase+ar.cables=ar.powerBase := rfl
  obtain ⟨scheduled,res,im⟩ := entry.image
  constructor
  · have ptr := fields.2.2.2.2.1
    rw [atFrame,width] at ptr
    have preserved := image.outside (frame+57) (by rw [width]; omega) (by rw [ord]; omega)
    exact (keep.lower _ (by omega) (by omega) (by omega)).trans ((low _ (by omega)).symm.trans (preserved.trans ptr))
  · intro k hk
    have lo : ar.publicBase ≤ ar.widthBase+k := by omega
    have hi : ar.widthBase+k < ar.powerBase := by omega
    rw [width]
    exact (keep.tables _ lo (by omega)).trans ((scheduled_before ar res im.pairRows
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (by omega)).trans (array_word ar dir broadcast lo hi))

end Cube.Padding

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorCubeOwnedOpen
section
/-! # Opening inputs on a genuine returned host memory

The host reads the initial geometry and the two physical directory columns
through the observed native history. These true words and the actual padded
source embedding suffice for the fixed host program and its concrete output
intervals. Together with the earlier geometry's marked bundle certificate
and signed controls this gives the full four-stage opening precondition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA RoutingISA.Evaluator Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) (w : ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Verified numerical state of the host program and the genuine receiving-cell bounds. -/
structure HostReady : Prop where
  fits : (H).Fits w mem
  pointer : mem (frame+72)=a.hostDirectory
  banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
    (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride

variable {D v n d k geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows interval cap in
/-- On the genuine distributed return, the geometry certificate is used at the
preceding profile's memory. The host-bank words are obtained from the observed
cell writer, and the real routing table's source and ordinal bounds come from
the packed slot embedding of the original crossing edge. -/
theorem host_ready_of_retention {initial written : ℕ → ℕ} (keep : HostRetention a frame initial written mem)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J initial) (image : Image F old ports x origin geometry)
    (previousGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → initial z=geometry z)
    (start : frame+112 ≤ origin) (before : origin+5*a.cables ≤ a.header.header)
    (words : HostWords a frame mem) (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {profile : ℕ → ℕ}
    (entry : NativeEntry a frame controls axis teams profile initial written) : HostReady a frame mem w := by
  obtain ⟨scheduled,_,directory⟩ := entry.image
  have readGeo (z : ℕ) (lo : origin ≤ z) (hi : z < origin+5*a.cables) : mem z=geometry z :=
    (keep.geometry start z lo (hi.trans_le before)).trans (previousGeo z lo hi)
  have hdr := keep.header header
  have ends := host_ends_geometry a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom hdr image readGeo
  have fit := host_fits_of_publication a frame mem N cell aux siteID edgeID portID F data rows interval cap rep codes
    fieldRoom supplyRoom hdr image readGeo before words packet single radix width room axis directory keep.banks
  exact ⟨fit,words.cells,fun c hc => by rw [Nat.mul_comm 2 c,keep.banks c hc]; exact (directory.hostRows c hc).2,ends⟩

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The host's actual readback and the signed profile's input fields yield the
two complete preconditions for both directions of the physical opening suffix. -/
theorem Layout.owned_open_ready {initial written mem : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention t.cube frame initial written mem)
    (host : CubeAllocation.HostReady t.cube frame mem w)
    (fields : t.OpenFields team frame offsets control live ports bundles initial)
    (controls : ∀ i : Fin 37, initial (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header initial t.p.bundlePayload)
    (first : frame+112 ≤ control) (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame mem) (padFit : (Padding.Layout.fromFrame frame mem).Fits w mem) :
    OpenSuffix.Ready (H) frame mem w ∧ OpenSuffix.Placement (H) t.cube t.before frame mem := by
  have dest := CubeAllocation.host_dest t.cube frame mem host.pointer host.banks host.ends
  exact ⟨t.ready_of_resident owner header fields controls room bank sort keep.open_frame (keep.geometry first)
    payload padding padFit host.fits (fun i hi side own => (dest i hi side own).1),
    host.pointer,host.banks,host.ends,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedHostCables
section
/-! # The host's cable rows after the actual placement, publication, and owned pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM Crossing

variable {dir : Directory.Layout} {frame origin cables cells base gap w : ℕ}
    {profile placed : Memory w} (pp lp : ℕ → ℕ × ℕ)

local notation3 (prettyPrint := false) "pr" => privateLayout frame origin cables cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "pubMem" => readings (Directory.ISA.publish placed frame base (dir.directory pp lp))

/-- The cable triples and endpoint pointers precede every private-placement write,
and follow the actual sparse demand directory. -/
theorem published_cable_words (place : (pr).Image (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    ∀ a, origin ≤ a → a < origin+5*cables → pubMem a=readings profile a := by
  intro a lo hi
  have plen := Nat.mul_le_mul_left 7 (dir.directory_length_le pp lp)
  have p := place.outside a (fun j hj => by dsimp only [privateLayout,bases]; omega)
    (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
  exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) a
    (by omega) (.inr (by omega)))).trans p

/-- Publication rewrites one header entry. All six routing header fields of the
actual emitted geometry survive both private placement and directory publication. -/
theorem published_routing_header (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin cables cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin) :
    Header frame origin cables cells dir.entries pubMem := by
  have keep (i : ℕ) (lt : i<112) (ne : i≠9) : pubMem (frame+i)=readings profile (frame+i) := by
    have p := place.outside (frame+i) (fun j hj => by dsimp only [privateLayout,bases]; omega)
      (.inl (by dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    exact (congrArg Fin.val (CableTriples.published_outside placed frame base (dir.directory pp lp) (frame+i)
      (by omega) (.inl (by omega)))).trans p
  exact ⟨(keep 6 (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide)).trans hdr.ends⟩

end Packing.RoutingOutputs

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube RoutingISA ParseBatchSort VPVNP.BurstRAM FiniteEvaluator
open scoped Classical

variable {D sz n d k b w frame origin base gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {bits : P → ℕ} {ar : CubeArena.Layout} {dir : Directory.Layout}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin n)
    (F : Fields sz ar.cables n ar.cells d k b σ) {x : σ → Bool} {A : ℕ}
    {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    {profile placed : Memory w} {written out : ℕ → ℕ}
local notation3 (prettyPrint := false) "pr" => privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap

/-- The two cable passes at the owned return see the true cable and endpoint addresses
from the emitted geometry, including vacant ordinals and zero-width edges. -/
theorem CableRows.ofPublished (rep : Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : Image F old ports x origin (readings profile))
    (pp lp : ℕ → ℕ × ℕ)
    (place : (pr).Image (readings profile) dir.entries (readings placed))
    (hdr : Header frame origin ar.cables ar.cells dir.entries (readings profile))
    (first : frame+112 ≤ base) (reserve : base+7*dir.candidates ≤ origin)
    (endGeo : origin+5*ar.cables ≤ ar.header.header)
    (retention : CubeAllocation.HostRetention ar frame
      (readings (Directory.ISA.publish placed frame base (dir.directory pp lp))) written out) :
    CableRows N cell edgeID portID (HostScatter.Layout.fromFrame frame out) out := by
  have pointers := retention.header (published_routing_header pp lp place hdr first reserve)
  apply CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fieldRoom img
    pointers.cables pointers.ends pointers.edges
  intro a lo hi
  exact (retention.geometry (by omega) a lo (hi.trans_le endGeo)).trans
    (published_cable_words pp lp place first reserve a lo hi)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportSeed
section
/-! # The finite report seed on the actual opening image

The host writes inside the receiving-cell banks. The bundle writer and the
cell-control writer place their tables above the banks, and the latter stores
the owned count in frame word 90. This identifies the report setup words,
the receiving-team and bank columns, and the earlier canonical input widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing FiniteEvaluator BorderVNP.Cube VPVNP.BurstRAM

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Physical layout of the finite report preparation on the signed arena. -/
noncomputable def Layout.allocatedReports (frame control : ℕ) : Reports.Layout :=
  Reports.allocatedLayout t.before frame control t.p.report.gadgets t.p.report.countWidth

variable {m : ℕ → ℕ}
variable (place : OpenSuffix.Placement (t.openInputs team frame offsets control live ports bundles b owner header)
  t.cube t.before frame m)
include place

/-- The host's true destinations and both compact bundle tables leave every
word below the cell banks intact at the input of the control writer. -/
theorem Layout.open_bundle_low (a : ℕ) (low : a<t.cube.cellBank) :
    (H).bundleImage frame m a=m a := by
  have dest := CubeAllocation.host_dest t.cube frame m place.pointer place.bank place.ends
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  apply ((H).bundles.image_outside _ _ _ _ (.inl (low.trans_le clear.ranges))
    (.inl (low.trans_le clear.bundles))).trans
  exact HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (low.trans_le (dest i hi side own).1))

/-- The complete opening additionally writes the populated count in frame word
90. Every other address below the cell banks still has its original word. -/
theorem Layout.open_image_low (a : ℕ) (low : a<t.cube.cellBank) (count : a≠frame+90) :
    (H).image frame m a=m a := by
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before t.open_table_order.2.2
    place.ranges place.bundles place.four place.six
  have four := low.trans_le clear.four
  have six := low.trans_le clear.six
  have ne : a≠(H).control.frame+90 := count
  have outside : ¬(H).control.outputs a :=
    fun h => h.elim (fun v => four.not_ge v.1) (fun v => v.elim (fun z => six.not_ge z.1) ne)
  rw [OpenSuffix.Inputs.image,CellControlRows.Layout.published,Function.update_of_ne ne,
    CellControlRows.image_outside _ _ le_rfl outside]
  exact t.open_bundle_low owner header place a low

variable (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
include room

/-- All seven setup words for the finite preparer come from the actual control
vector and the freshly published count of the preceding owned-cell scan. -/
theorem Layout.allocatedReport_seed (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      ((H).image frame m) := by
  have hctl := room.controlEnd.trans t.open_table_order.1
  have atControl (i : Fin 37) : (H).image frame m (control+i.val)=t.controls i.val :=
    (t.open_image_low owner header place _ (by have := i.isLt; omega) (by omega)).trans (controls i)
  have kept (a : ℕ) (low : a<t.cube.cellBank) (ne : a≠frame+90) :
      (H).image frame m a=(H).bundleImage frame m a :=
    (t.open_image_low owner header place a low ne).trans (t.open_bundle_low owner header place a low).symm
  have fw : (H).bundleImage frame m (frame+92)=control := ready.fields.frame.2.2.2.2.2.2.2
  refine ⟨(kept (frame+92) (by omega) (by omega)).trans fw,?_,atControl 17,atControl 27,atControl 22,atControl 14,atControl 7⟩
  exact Function.update_self _ _ _

/-- The signed arena's finite seed at the exact output of any native execution
of all four opening stages. -/
theorem Layout.report_seed_after_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s z : Bank w} {input output : Memory w} {events : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame) (initial : readings input=m)
    (ready : OpenSuffix.Ready (H) frame m w)
    (controls : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) (first : frame+112 ≤ control)
    (run : Runs pub mac OpenSuffix.code s input events z output) :
    (t.allocatedReports frame control).Seed ((H).control.before ((H).bundleImage frame m) (H).control.cells)
      (readings output) := by
  have native : OpenSuffix.Ready (H) (pub 0).val (readings input) w := by rwa [base,initial]
  have image : readings output=(H).image (pub 0).val (readings input) := ((OpenSuffix.run (H) native).sound run).2
  rw [image,base,initial]
  exact t.allocatedReport_seed owner header place room ready controls first

/-- A genuine native directory entry supplies the owner and bank address of each
physical cell. The canonical width comes from the earlier routing geometry,
preserved through both native writers and the first three opening stages. -/
theorem Layout.open_report_sources {input original written : ℕ → ℕ} {R : ℕ}
    (axis : Fin (t.cube.n+1))
    (entry : Evaluator.NativeEntry t.cube frame control axis R input original written)
    (keep : CubeAllocation.HostRetention t.cube frame original written m)
    (widthEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.header.header)
    (c : ℕ) (hc : c<t.cube.cells) :
    (H).bundleImage frame m (t.cube.hostDirectory+2*c)=(t.cube.receivingOwner frame axis R input c).val ∧
    (H).bundleImage frame m (t.cube.hostDirectory+2*c+1)=t.cube.cellBank+c*t.cube.cellStride ∧
    (H).bundleImage frame m (offsets+2*t.cube.cables+c)=original (offsets+2*t.cube.cables+c) := by
  have high := t.open_table_order.2.1
  have lower := room.offsetsLow
  have upper := room.offsetsEnd
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  obtain ⟨_,_,dir⟩ := entry.image
  have own := (dir.hostRows c hc).1
  rw [Nat.mul_comm c 2] at own
  refine ⟨(t.open_bundle_low owner header place _ (by omega)).trans ((keep.tables _ (by omega) (by omega)).trans own),
    (t.open_bundle_low owner header place _ (by omega)).trans (place.bank c hc),?_⟩
  exact (t.open_bundle_low owner header place _ (by omega)).trans (keep.geometry lower _ (by omega) (by omega))

omit place room

/-- The physical routing allocator places the whole canonical-width column
before the signed control vector. This supplies the header bound for every
owned cell's canonical-width readback. -/
theorem Layout.OpenRoom.routing_width_end {t : Layout} {frame origin control live ports bundles width w : ℕ}
    (room : t.OpenRoom frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      live ports bundles width w)
    (address : control=RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells bundles ports) :
    (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends+2*t.cube.cables+t.cube.cells ≤
      t.cube.header.header := by
  have hi := room.controlEnd
  rw [address] at hi
  dsimp only [RoutingOutputs.bases,RoutingOutputs.controlsBase] at hi ⊢
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorRetainedClockGeometry
section
/-! # The public geometry counts used by the finite post-routing clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ScheduleClock


variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- The published label chooser and later host scan use precisely the same
cable count. The three remaining opening-loop lengths fit in the physical
word array of the retained emitter, including its private controls and tail. -/
theorem Layout.retained_open_counts {initial written ready : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written ready)
    (liveCount controls packetWords : ℕ) :
    let out := a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells bundles liveCount+
      ((a.cube.cells+(bundles+a.cube.cells))+(controls+packetWords)))
    (HostScatter.Layout.fromFrame frame ready).count=(LabelIndex.layout frame initial).cableCount ∧
      (H).bundles.cells ≤ out ∧ (H).bundles.bundles ≤ out ∧ (H).control.cells ≤ out ∧ packetWords ≤ out := by
  intro out
  have base := keep.primary
  refine ⟨keep.lower (frame+7) (by omega) (by omega) (by omega),?_⟩
  change a.cube.cells ≤ out ∧ bundles ≤ out ∧ a.cube.cells ≤ out ∧ packetWords ≤ out
  dsimp only [out]
  omega

/-- The physical task columns lie in the same public power-of-two buffer as
the actual packet geometry template, including the degenerate empty grid. -/
theorem Layout.retained_cell_fit {E I Orig : Type} {s : ℕ}
    (T : CellPacketGeometry.LiveWords.Template E I Orig s a.cube.cells) (team frame offsets control : ℕ) :
    (a.tasks team frame offsets control).cells ≤ 2^T.publicDepth := by
  change a.cube.cells ≤ 2^T.publicDepth
  exact (Nat.le_add_right a.cube.cells T.atoms.length).trans ((Nat.le_add_right _ _).trans T.sort_rooms.1)

variable {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {entry : Memory w}
    {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (a.openInputs team frame offsets control live ports bundles b owner hdr) frame (readings entry) w)
    (place : OpenSuffix.Placement (a.openInputs team frame offsets control live ports bundles b owner hdr)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry)
    {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (directory : Reports.Directory pub opened.val.2.2 a.before banks
      (a.controlRows team frame offsets control live ports) source scalars digits)
    (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2)
    (fr : FragmentDirectoryInput pub reported.val.2.2)

include base keep valid place directory bankAt in
/-- On every actual open and scalar-report return, the three sparse input scans
use exactly the earlier charged public chooser counts, including holes in the
cable table and only populated delivery rows. The report matrix can be arbitrary. -/
theorem Layout.retained_fragment_counts :
    fr.layout.host.count=(LabelIndex.layout frame initial).cableCount ∧
      fr.layout.count=(LabelIndex.layout frame initial).deliveryCount ∧
      fr.layout.cells=(LabelIndex.layout frame initial).cells := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by
    simpa only [base] using valid
  have read : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atFrame).sound opened.property).2
  have image : readings opened.val.2.2=(H).image frame (readings entry) :=
    read.trans (congrArg (fun z => (H).image z (readings entry)) base)
  have preserves (j : ℕ) (old : j<112) (h13 : j ≠ 13) (h46 : j ≠ 46) (h90 : j ≠ 90) :
      readings reported.val.2.2 (frame+j)=initial (frame+j) := by
    have rb := keep.primary
    have low : frame+j<a.cube.cellBank := (show frame+j < a.cube.header.header by omega).trans_le (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order a.cube).1
    exact (directory.low reported _ (bankAt.symm ▸ low)).trans ((congrFun image _).trans
      ((a.open_image_low owner hdr place _ low (by omega)).trans (keep.lower _ (by omega) (by omega) (by omega))))
  rw [fr.loaded]
  change readings reported.val.2.2 ((pub 0).val+7)=initial (frame+7) ∧
    readings reported.val.2.2 ((pub 0).val+9)=initial (frame+9) ∧
    readings reported.val.2.2 ((pub 0).val+11)=initial (frame+11)
  rw [base]
  exact ⟨preserves 7 (by decide) (by decide) (by decide) (by decide),
    preserves 9 (by decide) (by decide) (by decide) (by decide),
    preserves 11 (by decide) (by decide) (by decide) (by decide)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOpenBoxDelivery
section
/-! # Retained opaque finite boxes across all four genuine opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- An opaque word above its cell's supplied prefix is outside the true host
scatter destination on either endpoint and on every other cell. Empty cable
rows require no address assumption. -/
theorem host_avoids_private (supply : Fin a.cells → ℕ) (room : ∀ c, supply c≤a.cellStride)
    (pointer : mem (frame+72)=a.hostDirectory)
    (banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (ends : ∀ i<(H).count, ∀ side, (H).width mem i ≠ 0 → ∃ c : Fin a.cells,
      (H).cell mem i side=c.val ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ supply c)
    (c : Fin a.cells) (k : ℕ) (after : supply c ≤ k) (inside : k < a.cellStride) :
    ∀ i<(H).count, ∀ side, (H).Owned mem i side →
      a.cellBank+c.val*a.cellStride+k < (H).dest mem i side ∨
        (H).dest mem i side+(H).width mem i ≤ a.cellBank+c.val*a.cellStride+k := by
  intro i hi side _
  by_cases zero : (H).width mem i=0
  · rw [zero,Nat.add_zero]
    omega
  obtain ⟨other,codes,bound⟩ := ends i hi side zero
  have dest : (H).dest mem i side = a.cellBank+other.val*a.cellStride+mem ((H).relative+2*i+side.toNat) := by
    change mem (mem (frame+72)+2*(H).cell mem i side+1)+_ = _
    rw [pointer,codes,banks _ other.isLt]
  rw [dest]
  rcases lt_trichotomy other.val c.val with before|same|later
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt before))
    rw [Nat.succ_mul] at edge
    have fits := bound.trans (room other)
    omega
  · obtain rfl := Fin.ext same
    omega
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt later))
    rw [Nat.succ_mul] at edge
    omega

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)


variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

include rep codes fit space old image retained atFrame first ready placed in
/-- Every meaningful bit of an actually delivered opaque original remains at
its emitted absolute address on the successful open return, even within a bank
whose other slots receive both endpoints of nonempty crossing cables. -/
theorem Layout.opened_delivered {description : ℕ} (c : Fin a.cube.cells) (start length : ℕ)
    (fs : List CellSparse.Factor) (beyond : suppliedSize N cell c ≤ start)
    (small : start+description ≤ a.cube.cellStride)
    (received : Delivered (description:=description) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs) :
    Delivered (description:=description) (readings opened.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs := by
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation (H) a.before past
    placed.ranges placed.bundles placed.four placed.six
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have output : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atBase).sound opened.property).2
  rw [atFrame] at output
  have ends := CubeAllocation.host_ends_supplied a.cube frame (readings entry) N cell aux siteID edgeID portID F
    rep codes fit old image retained
  intro j used
  let addr := a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)
  have smaller : start+j.val<a.cube.cellStride := by have := j.isLt; omega
  have below : addr<a.cube.stop := by
    have bound := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at bound
    change a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have bankLow : frame+112 ≤ a.cube.cellBank := first.trans (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order a.cube).1
  have clear := OpenSuffix.image_outside (H) frame (readings entry) addr
    (CubeAllocation.host_avoids_private a.cube frame (readings entry) (fun c => suppliedSize N cell c) space
      placed.pointer placed.bank ends c (start+j.val) (beyond.trans (Nat.le_add_right ..)) smaller)
    (.inl (below.trans_le deck.ranges)) (.inl (below.trans_le deck.bundles)) (by
      have four := deck.four
      have six := deck.six
      have base : (H).control.frame=frame := rfl
      simp only [CellControlRows.Layout.outputs,base]
      dsimp only [addr] at *
      omega)
  have preserved := (congrFun output addr).trans clear
  change readings opened.val.2.2 (a.cube.cellBank+c.val*a.cube.cellStride+start+j.val)=_
  rw [Nat.add_assoc _ start j.val]
  exact preserved.trans (by simpa only [addr,Nat.add_assoc] using received j used)


include atFrame ready placed in
/-- All unchanged public packet words between the primary frame and the cube
header survive the owned traversal and all four opening passes. This single
range includes public box descriptors, serialized records and the original
pointer directory wherever their native output extent lies in it. -/
theorem Layout.opened_public_word {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (addr : ℕ) (lo : frame+112 ≤ addr) (hi : addr<a.cube.header.header) :
    readings opened.val.2.2 addr = initial addr := by
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have got := congrFun ((OpenSuffix.run (H) atBase).sound opened.property).2 addr
  change readings opened.val.2.2 addr=(H).image (pub 0).val (readings entry) addr at got
  rw [atFrame] at got
  exact got.trans ((a.open_image_low owner header placed addr (hi.trans_le (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order a.cube).1) (by omega)).trans
    (keep.lower addr hi (by omega) (by omega)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedWriterCellWord
section
/-! # The descriptor writer and the later owned interpreter read the same host cell word -/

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

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Every bank owner read while emitting the seven-word directory is the corresponding
number at the later owned return. The sender and receiver use their actual frame
arguments, including the physical pointer in word 72. -/
theorem SharedWriters.data_owner_after_owned (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {r s : Bank w} {m last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros r m es s last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (pointer : (hostLayout F.pub F.output u).cells=ar.hostDirectory) (c : Fin ar.cells) :
    readings W.dataInput ((DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners+2*c.val)=
      readings (F.output u) ((hostLayout F.pub F.output u).cells+2*c.val) := by
  let frame := readings (H u).pub 0
  have hframe : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have low := (handoff.room u).primary
  change frame+112≤ar.header.header at low
  obtain ⟨hw,labels,weights,ownersBefore,pairs,banks,_,_⟩ := ar.writer_order
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  have at72 := keep (frame+72) (by omega) (.inl (by omega)) (by change frame+72≠frame+13; omega)
    (by change frame+72≠frame+46; omega)
  have host : readings (F.output u) (frame+72)=ar.hostDirectory := by
    rw [← hframe]; exact pointer
  have origin : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).owners=ar.hostDirectory :=
    at72.symm.trans host
  rw [origin,pointer]
  have bound := c.isLt
  exact (keep _ (by omega) (.inr (by omega)) (by change _≠frame+13; omega)
    (by change _≠frame+46; omega)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0068
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeArgumentRoster
section
/-! # Dispatch owner readback on the complete native signed argument stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- All genuine returns from the three argument writers have the published packed
pointers and words at the exact memory produced by their consecutive execution. -/
theorem SparseCallInput.return_memory (src : SparseCallInput pub m)
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    r.val.2.2=TypedBatch.written src.compressed src.tasks src.count := by
  obtain ⟨es,t,first,_,_,_⟩ := entry_run (pub:=pub) (mac:=mac) s m src.merge src.frame src.pointer src.length src.base
    src.indirect src.taskRoom src.controlRoom src.source src.apart
  let patched := written m src.merge src.count
  obtain ⟨bs,u,mu,second,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) t patched src.layout src.owned
    src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have same : mu=src.compressed := funext fun a => Fin.ext (congrFun (effect.trans src.image.symm) a)
  subst mu
  obtain ⟨xs,v,last,_,_⟩ := TypedBatch.entry_run pub mac u src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact (r.property.unique_of_deterministic (by decide) (first.seq (second.seq last))).2.2

/-- From the true sparse source and its actual encoded writes, the final native
typed return reads the same complete roster as the preceding patched memory. -/
theorem SparseCallInput.return_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j))
    (r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  let patched := written m src.merge src.count
  have keep (a : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i a) :
      src.compressed a=patched a := by
    apply Fin.ext
    change readings src.compressed a = readings patched a
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) a
      fun i _ hi => clear i hi
  have compact : OwnerTable pub src.compressed f owner := old.kept
    (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)
  rw [src.return_memory r]
  obtain ⟨frame,column⟩ := src.typed.control.survives
  rw [compact.frame] at column
  refine ⟨frame.trans compact.frame,fun i hi => ?_⟩
  change (TypedBatch.written src.compressed src.tasks src.count (f.address i)).val=_
  rw [column i hi]; exact compact.atRow i hi

/-- On an actual return of the six signed argument stages, the full native row
count, order and ownership are precisely the ones read by the real typed-task
builder. The allocator's three disjoint windows prove preservation of both the
owner and frame columns through the subsequent sparse writes. -/
theorem ownerTable_on_arguments {Site : Type} (r : Returns SignedPrep.arguments pub mac s m)
    (rows : CellControlRows.Layout) (arena : SignedTaskArena.Layout) (ctl : ℕ)
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm r
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2,
    (pub 0).val=rows.frame → rows.toLayout.Fields old → rows.toLayout.Room old w →
    (∀ c < rows.cells, old (rows.sorted+rows.padded+(rows.stops+c))-old (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) →
    rows.frame+16 ≤ rows.sorted → rows.frame+16 ≤ rows.merged →
    rows.sorted+rows.padded ≤ rows.calls → rows.merged+rows.cells ≤ rows.calls →
    src.merge=(fun i => (produced rows old p geom extra i).cell) → src.count=rows.before old rows.cells →
    src.layout=SparseExterior.batchLayout arena rows.frame ctl src.count →
    (∀ i < src.count, (src.owned i).global < arena.fragments.cells) →
    (∀ i < src.count, (src.owned i).field.bytes.length ≤ arena.fragments.stride) →
    rows.frame+112 ≤ arena.fragments.external → rows.calls=arena.before.limit → rows.cells ≤ arena.cube.cells →
    OwnerTable pub r.val.2.2 ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner old) := by
  intro parts old src fp fields room span low low' high high' merge count layout global width early calls cells
  obtain ⟨es,t,mt,builder,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2 rows.toLayout
    fp fields room
  have actual : readings parts.2.1.val.2.2=rows.toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) builder).2.2]
    exact image
  let f := Frame.mk rows.team rows.calls rows.cells
  have patched : OwnerTable pub (written parts.2.1.val.2.2 src.merge src.count) f (rows.owner old) := by
    rw [merge,count]
    exact ownerTable_supplemented rows old p geom extra fp fields room actual span ⟨low,low'⟩ ⟨high,high'⟩
  have guards := SparseExterior.frame_owners_outside arena rows.frame ctl src.count src.owned f global width early calls cells
  have result := src.return_roster f (rows.owner old) patched (by
    rw [layout]
    intro i hi k hk
    have small : k < 112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact guards.1 i hi k small) (by rw [layout]; exact guards.2) parts.2.2
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac s m => r.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply r)
  change parts.2.2.val.2.2=r.val.2.2 at endState
  rw [←endState]; exact result

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeReportReconstruction
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The physical per-team suffix returned by the joint native report bijection -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- On any simultaneous proposal, the suffix for each team consists of its
selected four control calls, sampled chronological report, and actual fitted
argument return after those same report words. -/
theorem nativeOwnedReportEquiv_rebuilt (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2)
    (a : Subtype pins) (rows : (u : Fin (R+1)) → ReportAssignments (data a u).cells) (u : Fin (R+1)) :
    let physical := owned.symm a.val u
    let ctl := ((controlPaths a.val).returns.mpr a.property).some u
    let d := data a u
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm (rows u)
    let input := (nativeOwnedReportEquiv ar owners decl raw id pub mac reg mem constants owned pins
      controlsAt controlPaths data).symm ⟨a,rows⟩
    input u=(inputCut id (pub u) (mac u) (constants u)).symm ⟨physical,tail⟩ := by
  rfl

/-- Unsorting the declared report rows restores the unique compatible
physical word table and leaves every proposed report on its original team. -/
theorem jointRowReportsEquiv_rebuilt
    (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (a : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw a u)))
    (pn : PinnedDeclared ar owners decl pins)
    (rows : let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
      (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u)) :
    let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
    (jointRowReportsEquiv ar owners decl pins layout cells).symm ⟨pn,rows⟩=⟨x.1,x.2,rows⟩ := by
  rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedTerminalPayload
section
/-! # Scalar counts on the record payload of the full enriched physical history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedOuterReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BigOperators BorderVNP.Epoch.Cube

attribute [local instance] portFintype

universe u

variable {D m exp start T : ℕ} [NeZero D] {K E Team Param Gadget Hidden P : Type}
  [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
  {shape : ℕ → Shape} {W : ℕ → Type} [∀ j, Fintype (W j)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
  {w : ℕ → ℕ → ℕ} {good : ∀ j, EnrichedOuter.State S start P bits shape W j → Prop}
  {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- Enumerate nested team labels in the actual outer recursion. -/
noncomputable local instance {n : ℕ} : Fintype (Port (fan S) Team n) := Replay.batchFinite (fan S) Team n

omit [∀ j, Fintype (W j)] in
private theorem transported_bound {n : ℕ} {c : Fin (fan S) → Admissible good n}
    {r : ∀ i, RecordData (c i).val.pack.layout} {p q : ProfileSum (Admissible good (n+1))}
    (eq : p = q) (tag : ∀ j : p.Index, Tracked (Port (fan S) Team (n+1)) Param Gadget exp (p.term j).val.pack.layout)
    (recs : ReturnedFields c r p) (h : ∀ j, PayloadBound (tag j).tags (recs.field j).payload) :
    ∀ j : q.Index, PayloadBound
      ((OAI.Computability.BorderVNP.Diagonal.CellEntries.FactoryReplay.move (V := fun a => Tracked (Port (fan S) Team (n+1)) Param Gadget exp a.val.pack.layout) eq tag j).tags)
      (((congrArg (ReturnedFields c r) eq.symm).mpr recs).field j).payload := by
  subst q
  exact h

variable (y : e.Entry → E)
  (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
    MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
  (pos : e.Entry → Gadget)

/-- One active enriched outer node preserves the scalar count against the actual
payload recorded by this same node's returned-field operation. -/
theorem node_payloadBound (n : ℕ) (hn : n<T) (c : Fin (fan S) → Admissible good n)
    (tag : ∀ i, Tracked (Port (fan S) Team n) Param Gadget exp (c i).val.pack.layout)
    (r : ∀ i, RecordData (c i).val.pack.layout) (old : ∀ i, PayloadBound (tag i).tags (r i).payload)
    (q : (M.epoch n c).Index) :
    PayloadBound (advance M y hy pos n c tag q).tags ((M.nodeRecords n c r).field q).payload := by
  let : Fintype (Port (fan S) P n) := portFintype
  let epoch := M n hn
  have h (i : (epoch.choice c).Index) :
      PayloadBound (emit epoch y hy pos c tag i).tags ((epoch.returnedFields c r).field i).payload :=
    EnrichedSiteReplay.term_payloadBound epoch.saveNames y hy pos (epoch.run c) tag r old i
  have eq : M.epoch n c = epoch.choice c := dite_eq_left hn
  unfold advance EnrichedOuter.Machine.nodeRecords
  rw [dite_eq_left hn,dite_eq_left hn]
  exact transported_bound eq.symm (emit epoch y hy pos c tag) (epoch.returnedFields c r) h q

variable [Fintype Hidden] (bottom : Admissible good 0)
  (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)
  (fields : RecordData bottom.val.pack.layout)

omit [Fintype Hidden] in
/-- All recursively computed specialized scalar occurrences are covered by the
corresponding original or paid box at the same terminal histogram, even when
several different private bottom assignments share a public transcript. -/
theorem history_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (n : ℕ) (hn : n ≤ T) (z : Fin ((fan S)^n) → Hidden) (q : (packHistory bottom M.epoch n).Index) :
    PayloadBound (Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch base
      (advance M y hy pos) n z q).tags (M.historyFields bottom fields n q).payload := by
  induction n with
  | zero => exact leaf (z 0)
  | succ n ih =>
    let c (i : Fin (fan S)) := (packHistory bottom M.epoch n).term (q.1 i)
    let tags (i : Fin (fan S)) := Outer.term (fun _ (a : Admissible good _) => a.val.pack.layout) bottom M.epoch
      base (advance M y hy pos) n (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)
    let r (i : Fin (fan S)) := M.historyFields bottom fields n (q.1 i)
    exact node_payloadBound M y hy pos n (Nat.lt_of_succ_le hn) c tags r
      (fun i => ih (by omega) (fun j => z (copyIndex (fan S) n (i,j))) (q.1 i)) q.2

omit [Fintype Hidden] in
/-- The flattened row-major terminal tag table uses the same site charge as the
true complete public history's accumulated `RecordData.payload`. -/
theorem terminal_payloadBound (leaf : ∀ z, PayloadBound (base z).tags fields.payload)
    (q : (packHistory bottom M.epoch T).Index) (z : Fin ((fan S)^T) → Hidden) :
    PayloadBound (terminal M y hy pos bottom base q z).flat.tags (M.historyFields bottom fields T q).payload := by
  have h := history_payloadBound M y hy pos bottom base fields leaf T le_rfl z q
  exact fun v wires _ g => h v wires _ g

end Diagonal.CellEntries.EnrichedOuterReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishInput
section
/-! # The shared subtotal field at a genuine post-cell native state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize (Operand)

open scoped BigOperators

variable {T dim width w : ℕ}

/-- The canonical finite bit vector for the actual natural subtotal rows, in
the public team/coordinate/little-endian order. -/
def canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) (i : Fin (T*dim*width)) : Bool :=
  (DiagonalTallyRAM.broadcast width rows).flatten[i.val]'(i.isLt.trans_eq (flat_length rows width).symm)

theorem ofFn_canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) :
    List.ofFn (canonicalSubtotals width rows) = (DiagonalTallyRAM.broadcast width rows).flatten := by
  apply List.ext_getElem (List.length_ofFn.trans (flat_length rows width).symm)
  intro i hi _
  simp only [canonicalSubtotals,List.getElem_ofFn]

/-- Real state and input of the selected-ID and aligned tally suffix. The claim
bank is arbitrary. Its comparison with the local row is performed by the native
program. The operand order and counts come from the actual completed cell path. -/
structure FinishInput (t : Fin T) (rows : Fin T → Fin dim → ℕ) (width : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (fields : List (List Bool)) where
  /-- The reserved output arena for this team. -/
  post : AfterTasks
  /-- Address of its copied common subtotal field. -/
  raw : ℕ
  /-- The ordered cell and cube occurrences actually supplied. -/
  operands : List Operand
  /-- Events of the selected-ID and operand producer. -/
  earlier : List (TeamRAM.Event w)
  /-- Registers at entry to the aligned allocator. -/
  bank : Bank w
  /-- Memory at entry to the aligned allocator. -/
  selected : Memory w
  prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
    state mem earlier bank selected
  allocation : AlignedAllocationInput (post.arenaFor operands.length raw dim T t.val width)
    pub selected operands fields post.descriptors
  counts : ∀ c : Fin dim, (post.arenaFor operands.length raw dim T t.val width).localRow operands c = rows t c
  capacity : operands.length ≤ post.bound.operands

variable {t : Fin T} {rows : Fin T → Fin dim → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w} {xs : List (List Bool)}
local notation "Finish" => finishExpansion signedOccurrences
local notation "Result" => Returns Finish pub mac state mem

/-- Every successful finish at this actual native start constrains its own
transmitted row, also on subsequent zero-valued matrix continuations. -/
theorem FinishInput.sound (h : FinishInput t rows width pub mac state mem xs) (z : Result) (c : Fin dim) :
    fieldWord w xs t c = word w (rows t c) := by
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  have check := signedFinish_sound a pub mac state h.bank mem h.selected h.earlier h.operands xs h.post.descriptors
    h.prepare h.allocation z.property c.val c.isLt
  rw [h.counts c,show a.team=t.val from rfl,claimWord_fieldWord a.frame (show a.dim=dim from rfl) xs t c] at check
  exact check.symm

/-- On the canonical subtotal word the linked finish really runs. Its result
retains the complete chronological unsigned trace and all serialized totals at
the fixed, count-independent address read by the residue stage. -/
theorem FinishInput.complete (h : FinishInput t rows width pub mac state mem xs)
    (canonical : xs = DiagonalTallyRAM.broadcast width rows)
    (bounded : ∀ i c, rows i c < 2^width) (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ z : Result, let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
      traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim,∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i, rows i c).testBit j).toNat) := by
  subst xs
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  obtain ⟨es,z,mz,run,ticks,neutral,output⟩ := signedFinish_runs a pub mac state h.bank mem h.selected
    h.earlier h.operands h.post.descriptors (traceCost h.earlier) rows h.prepare le_rfl h.allocation h.counts bounded sumFit
  refine ⟨⟨(es,z,mz),run⟩,ticks,neutral,?_⟩
  intro c j hj
  exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ output c j hj

/-- All true finish returns of a fixed post-cell state coincide, down to the
complete event sequence, registers and shared output memory. -/
theorem finish_eq (x y : Result) : x=y := by
  obtain ⟨trace,reg,ram⟩ := x.property.unique_of_deterministic
    (finish_det signedOccurrences signedOccurrences_deterministic) y.property
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishClaim
section
/-! # Eliminating exactly one shared claim from all true native finishing runs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM
open scoped BigOperators Classical

variable {reserve axes groups cap T dim width w : ℕ}
local notation "Finish" => finishExpansion signedOccurrences

/-- Fix all source profile and cube bits, varying only the proposed shared
subtotal bank as the true native contraction does. -/
def withSubtotals (p : (PositiveFields reserve axes groups cap T dim width)) (raw : (Fin (T*dim*width) → Bool)) : (PositiveFields reserve axes groups cap T dim width) := {p with subtotals := raw}

theorem canonical_tallyWords (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) :
    (p.withSubtotals (canonicalSubtotals width rows)).tallyWords = DiagonalTallyRAM.broadcast width rows := by
  unfold tallyWords withSubtotals
  rw [ofFn_canonicalSubtotals,splitFields_broadcast]

/-- At one genuine collection of post-cell states, the all-team condition is
equivalent to equality of the complete raw common claim with its true bit vector. -/
theorem finishes_iff (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ) (pub : Fin T → Arg → Word w)
    (mac : Fin T → TeamOpcode.Macros w 8) (state : Fin T → Bank w) (mem : Fin T → Memory w)
    (input : ∀ u, FinishInput u rows width (pub u) (mac u) (state u) (mem u) p.tallyWords)
    (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w) :
    (∀ u, Nonempty (Returns Finish (pub u) (mac u) (state u) (mem u))) ↔ p.subtotals = canonicalSubtotals width rows := by
  constructor
  · intro returns
    have unique := JointHeader.unique_claim_bits rows wordFit bounded
    have canonical := ofFn_canonicalSubtotals width rows
    apply List.ofFn_inj.mp
    apply Eq.trans _ canonical.symm
    exact unique.unique (y₁:=List.ofFn p.subtotals) (y₂:=(DiagonalTallyRAM.broadcast width rows).flatten)
      ⟨List.length_ofFn,fun u c => (input u).sound (returns u).some c⟩
      ⟨flat_length rows width,fun u c => by rw [splitFields_broadcast,fieldWord_broadcast rows bounded]⟩
  · intro eq u
    have xs : p.tallyWords = DiagonalTallyRAM.broadcast width rows := by
      unfold tallyWords
      rw [eq,ofFn_canonicalSubtotals,splitFields_broadcast]
    exact ⟨((input u).complete xs bounded sumFit).choose⟩

variable (p : (PositiveFields reserve axes groups cap T dim width)) (rows : Fin T → Fin dim → ℕ)
variable (pub : (Fin (T*dim*width) → Bool) → Fin T → Arg → Word w) (mac : (Fin (T*dim*width) → Bool) → Fin T → TeamOpcode.Macros w 8)
variable (state : (Fin (T*dim*width) → Bool) → Fin T → Bank w) (mem : (Fin (T*dim*width) → Bool) → Fin T → Memory w)
variable (input : ∀ raw u, FinishInput u rows width (pub raw u) (mac raw u) (state raw u) (mem raw u)
    (p.withSubtotals raw).tallyWords)
variable (wordFit : width ≤ w) (bounded : ∀ u c, rows u c < 2^width) (sumFit : ∀ c, ∑ u,rows u c < 2^w)

/-- The genuinely dependent claim and all actual native finishing histories have
multiplicity exactly one. Even their starting memories may depend on the raw claim. -/
noncomputable def finishClaimEquiv : (Σ raw : (Fin (T*dim*width) → Bool), (u : Fin T) →
    Returns Finish (pub raw u) (mac raw u) (state raw u) (mem raw u)) ≃ Unit := by
  let canonical := canonicalSubtotals width rows
  let result := fun u : Fin T => ((input canonical u).complete (canonical_tallyWords p rows) bounded sumFit).choose
  refine { toFun := fun _ => ()
           invFun := fun _ => ⟨canonical,result⟩
           left_inv := ?_
           right_inv := fun _ => rfl }
  rintro ⟨raw,path⟩
  have eq : raw=canonical := (finishes_iff (p.withSubtotals raw) rows (pub raw) (mac raw) (state raw)
    (mem raw) (input raw) wordFit bounded sumFit).mp (fun u => ⟨path u⟩)
  subst raw
  exact congrArg (Sigma.mk canonical) (funext fun u => finish_eq (result u) (path u))

/-- The inverse puts the canonical digits on the wire. -/
theorem finishClaimEquiv_raw :
    ((finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()).1 = canonicalSubtotals width rows := rfl

/-- The inverse retains the actual final memory. Its serialized total cells are
at the physical address needed by the entry reader, even when the reader returns zero. -/
theorem finishClaimEquiv_output (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let final := (finishClaimEquiv p rows pub mac state mem input wordFit bounded sumFit).symm ()
    let h := input final.1 u
    (final.2 u).val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
      word w (((∑ v,rows v c).testBit j).toNat) := by
  exact ((input (canonicalSubtotals width rows) u).complete (canonical_tallyWords p rows) bounded sumFit).choose_spec.2.2 c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveFinishTeam
section
/-! # The unique transmitted subtotal bank on a genuine joint private candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalResidueRAM (word)
open scoped BigOperators Classical

variable {axes box lanes selectors symbols w T n reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}

/-- A fixed routing, pin and original private candidate as the shared claim is
varied. Every native prefix carries its actual report and builder memory. The
selected operand receipt counts that same source candidate at each possible claim. -/
structure PositiveClaimCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (p : (PositiveFields reserve axes groups cap T dim width)) where
  /-- Natural subtotal rows of the original physical source. -/
  rows : Fin T → Fin dim → ℕ
  /-- Physical positive teams at each proposed shared claim. -/
  team : (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- The ordered owned cells of the actual team preparations. -/
  joined : ∀ raw (a : (u : Fin T) → (team raw u).Prefix),
    JoinedCells (fun u => (team raw u).pub) (fun u => (team raw u).postMemory) (fun u => (team raw u).generated) a
  /-- Native prefixes and private bit vectors at each claim. -/
  candidate : ∀ raw, PositiveAssignment (team raw) (joined raw)
  /-- The selected operand and allocation receipt at each post-cell state. -/
  input : ∀ raw u, let S := team raw u
    let a := (candidate raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

namespace PositiveClaimCandidate

variable {p : (PositiveFields reserve axes groups cap T dim width)} (X : PositiveClaimCandidate id gen n w p)

/-- The shared bit vector of this candidate’s actual subtotal rows. -/
abbrev canonical := PositiveFields.canonicalSubtotals width X.rows

/-- On all actual finishing states, success is equivalent to transmitting the
one true claim. This comparison precedes and is independent of the lead residue. -/
theorem tallyReturns_iff (raw : (Fin (T*dim*width) → Bool)) :
    (∀ u, (X.team raw u).tallyReturns ((X.candidate raw).1 u)) ↔ raw=X.canonical :=
  PositiveFields.finishes_iff (p.withSubtotals raw) X.rows _ _ _ _ (X.input raw) X.widthFit X.rowFit X.sumFit

/-- The original private cell bank at its true reports. -/
noncomputable abbrev canonicalCellWeight := (X.joined X.canonical (X.candidate X.canonical).1).privateWeight (X.candidate X.canonical).2

/-- For this passing private candidate, the full positive predicate forces and
is forced by its canonical raw field. No condition is imposed on residue values. -/
theorem pass_iff (ok : X.canonicalCellWeight ≠ 0) (raw : (Fin (T*dim*width) → Bool)) :
    positivePass (X.team raw) (X.joined raw) (X.candidate raw) ↔ raw=X.canonical := by
  constructor
  · intro accepted
    exact (X.tallyReturns_iff raw).mp accepted.2
  · rintro rfl
    exact ⟨ok,(X.tallyReturns_iff X.canonical).mpr rfl⟩

/-- The selected native finish used by the actual entry reader stores the sum
of this original candidate's counts at every numbered bit of its fixed output. -/
theorem finish_output (raw : (Fin (T*dim*width) → Bool)) (pass : positivePass (X.team raw) (X.joined raw) (X.candidate raw))
    (u : Fin T) (c : Fin dim) (j : ℕ) (hj : j<w) :
    let h := X.input raw u
    ((X.team raw u).finish ((X.candidate raw).1 u) (pass.2 u)).val.2.2
      (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) = word w (((∑ v,X.rows v c).testBit j).toNat) := by
  have eq := (X.tallyReturns_iff raw).mp pass.2
  subst raw
  let h := X.input X.canonical u
  obtain ⟨z,_,_,image⟩ := h.complete (PositiveFields.canonical_tallyWords p X.rows) X.rowFit X.sumFit
  have same := PositiveFields.finish_eq ((X.team X.canonical u).finish ((X.candidate X.canonical).1 u) (pass.2 u)) z
  rw [same]
  exact image c j hj

/-- Forget the only returning shared claim while retaining the full source
candidate. The inverse installs the prescribed digits in precisely its native
prefix family, so the reader can reuse the returned memory above. -/
def sourceClaimEquiv {Source : Type*} (A : Source → PositiveClaimCandidate id gen n w p)
    (ok : ∀ a,(A a).canonicalCellWeight ≠ 0) :
    (Σ a : Source, {raw : (Fin (T*dim*width) → Bool) // positivePass ((A a).team raw) ((A a).joined raw) ((A a).candidate raw)}) ≃ Source where
  toFun x := x.1
  invFun a := ⟨a,(A a).canonical,((A a).pass_iff (ok a) _).mpr rfl⟩
  left_inv := by
    rintro ⟨a,raw,h⟩
    exact congrArg (Sigma.mk a) (Subtype.ext (((A a).pass_iff (ok a) _).mp h).symm)
  right_inv _ := rfl

end PositiveClaimCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
section
/-! # Signed tally time and serialized words on every returning shared claim -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalResidueRAM

/-- A single team's returning aligned program writes the bits of the sum
of the actual claims in the header. Other teams may have guessed arbitrary
rows and the sum is taken at the physical machine word width. -/
theorem aligned_return_claim {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (input : AlignedAllocationInput a pub m os xs p) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, ∀ j<w, mt ((a.bitFrame w).dst+(c*w+j)) =
      word w (((∑ i : Fin a.teams,claimWord (w:=w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ input.seed.2.1 input.seed.2.2.1
    (by have := input.frameFit; omega) (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have h := input.after_align image
  obtain ⟨v,mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) align
  subst v
  subst mv
  obtain ⟨_,q,mq,alloc,_,out,dir,frame,ptr⟩ := allocateTallies_runs a pub mac u mu p h.seed h.fit h.frameFit
  obtain ⟨z,mz,_,_,_,first,ev⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) alloc
  subst z
  subst mz
  have source := a.source_after_allocation pub mu mq os xs p h.fit out dir frame ptr h.operands
    h.operandsDisjoint h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  have same := evaluateTallies_sound a pub mac q mq os xs p source ev
  obtain ⟨_,_,_,canonical,_,_,bits⟩ := evaluateTallies_runs a pub mac q mq os xs p source same
  obtain ⟨_,_,rfl⟩ := ev.unique_of_deterministic (by decide) canonical
  exact bits

end DiagonalTallyRAM

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyRAM DiagonalResidueRAM

/-- The real ID and cube-operand writer followed by the signed allocator has a
uniformly charged returning trace, even prior to checking the other teams. Its
serializer always writes the low bits of its own physically asserted column. -/
theorem FinishInput.returned {T dim width w : ℕ} {t : Fin T} {rows : Fin T → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {fields : List (List Bool)} (h : FinishInput t rows width pub mac state mem fields)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
    traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,claimWord (w:=w) a.frame fields i.val c.val).val.testBit j).toNat) := by
  intro a
  obtain ⟨u,mu,ps,tail,order,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) h.prepare
  have ticks := aligned_return_cost a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  have bits := aligned_return_claim a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  refine ⟨?_,fun c j hj => ?_⟩
  · rw [order,show traceCost (h.earlier++tail)=traceCost h.earlier+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add_left ticks _
  · exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ bits c.val c.isLt j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalClaimFinish
section
/-! # The genuine local finish receipt on an arbitrary returning team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyRAM
open DiagonalTallyMaterialize DiagonalResidueRAM

/-- Build the signed native finish receipt without a passing path on any
other team. The rows here are the actual words in the proposed header.
The native guards force this team's raw operands to have valid coordinates
and unwrapped local sums. Its own row comparison then proves that its
decoded header words are exactly those local sums. -/
theorem localFinishOfReturn {w dim teams width raw : ℕ} (team : Fin teams) (post : AfterTasks)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state start : Bank w) (mem selected : Memory w)
    (events : List (TeamRAM.Event w)) (os : List Operand) (xs : List (List Bool))
    (prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem events start selected)
    (seed : SelectedSeed post pub mem raw dim teams team.val width)
    (keep : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+(teams*dim)*width ≤ post.start)
    (room : post.localBase+dim+teams*dim+dim+dim+1+dim*w<2^w)
    (teamsFit : teams<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (operands : supplied selected post.fresh post.descriptors os)
    (count : (selected ((pub 0).val+35)).val=os.length) (capacity : os.length ≤ post.bound.operands)
    (apart : ∀ k, operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34)
    (data : DiagonalTallyBits.WordsAt mem raw xs) (length : xs.length=teams*dim) (sizes : ∀ b∈xs,b.length=width)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := post.arenaFor os.length raw dim teams team.val width
    let rows := fun (i : Fin teams) (c : Fin dim) => (claimWord (w := w) a.frame xs i.val c.val).val
    ∃ h : FinishInput team rows width pub mac state mem xs,
      h.post=post ∧ h.raw=raw ∧ h.operands=os ∧ h.earlier=events ∧ h.selected=selected := by
  intro a rows
  obtain ⟨u,mu,_,_,_,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨_,us,mus⟩ := first.unique_of_deterministic (by decide) prepare
  subst u
  subst mu
  have read (i : ℕ) (hi : i ≤ 101) (hne : i≠35) :
      selected ((pub 0).val+i)=mem ((pub 0).val+i) := keep _ (by omega) (by omega)
  have before : post.start ≤ post.fresh := by rw [post.footprint]; omega
  have low : post.fresh ≤ post.localBase := Nat.le_add_right ..
  have fit : a.Fits w (pub 0).val :=
    post.arena_fits capacity (by omega) (by omega) room team.isLt teamsFit widthFit wpos
  have initial : a.alignedSeed pub selected post.descriptors := by
    refine post.aligned_seed pub selected raw dim teams team.val width os.length capacity ?_ ?_ count ?_ ?_ ?_ ?_ ?_ ?_
    · rw [read 33 (by decide) (by decide)]; exact seed.dimensions.1
    · rw [read 34 (by decide) (by decide)]; exact seed.dimensions.2
    · rw [read 36 (by decide) (by decide)]; exact seed.common.1
    · rw [read 38 (by decide) (by decide)]; exact seed.common.2.1
    · rw [read 39 (by decide) (by decide)]; exact seed.common.2.2.1
    · rw [read 40 (by decide) (by decide)]; exact seed.common.2.2.2
    · rw [read 44 (by decide) (by decide)]; exact seed.words.1
    · rw [read 101 (by decide) (by decide)]; exact seed.words.2
  obtain ⟨coords,sums⟩ := a.guards_of_aligned pub mac start selected os post.descriptors initial fit
    (by omega) (supplied_mono _ (post.arena_lower capacity raw dim teams team.val width) _ _ operands) apart rfl aligned
  have input := seed.alignedInput post pub mem selected raw dim teams team.val width os xs keep frame rawLo rawHi room
    team.isLt teamsFit widthFit wpos operands count capacity apart coords sums data length sizes
  have matching := alignedAllocateAndEvaluate_sound a pub mac start selected os xs post.descriptors input aligned
  have total (c : Fin dim) : a.localRow os c.val=rows team c := by
    exact (word_val w _ (sums c.val c.isLt)).symm.trans (congrArg Fin.val (matching c.val c.isLt))
  exact ⟨⟨post,raw,os,events,start,selected,prepare,input,total,capacity⟩,rfl,rfl,rfl,rfl,rfl⟩

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedFinishWindow
section
/-! # The selected public finish window on each returning private-call suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalTallyAllocation
open BorderVNP.Cube

/-- The measured cube-ID writer, actual report descriptor list, and physically
owned vertices bound every returning finish at the already allocated phase
window, including a finish which will feed a zero residue entry. -/
theorem FinishInput.returned_phase {teams dim width w : ℕ} {t : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {xs : List (List Bool)} (receipt : FinishInput t rows width pub mac state mem xs)
    {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    {n b h K s packetWidth vertices units pubWords powers : ℕ}
    (cubeRecords : Fin vertices → Operand)
    (actual : receipt.operands=cellOperands cs q++List.ofFn cubeRecords)
    (widthOne : ∀ v, (cubeRecords v).digits.length=1)
    (writer : traceCost receipt.earlier ≤ selectedOperandsTicks vertices packetWidth)
    (countFields : cs.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords)
    (use : teamWeighted cs ≤ powers) (wordFit : width ≤ w)
    (nonempty : 1 ≤ units) (visited : vertices ≤ TeamRowClock.physicalCoefficient n b h K s * units)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    traceCost z.val.1 ≤ cubeCoefficient n b h K s packetWidth*units +
      64*(pubWords+powers+TeamRowClock.physicalCoefficient n b h K s*units)+
      512*(teams+1)*(dim+1)*(w+1) := by
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw dim teams t.val width
  have clock := (receipt.returned z).1
  have cost := alignedWork_le a cs q vertices cubeRecords widthOne pubWords powers w countFields use
    (by change receipt.operands.length=_; rw [actual]) wordFit
  change alignTallies.slots+allocateTallies.slots+a.work w (cellOperands cs q++List.ofFn cubeRecords) ≤
    64*(pubWords+powers+vertices)+512*(teams+1)*(dim+1)*(w+1) at cost
  rw [←actual] at cost
  change traceCost receipt.earlier ≤ packetIDTicks vertices packetWidth at writer
  exact clock.trans ((Nat.add_le_add writer cost).trans (finish_window nonempty visited))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedReaderClock
section
/-! # Native reader time on a lead-team return with arbitrary other claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.Evaluator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Charge the true immutable gate table on the memory of any returning signed
finish. The lead pin run supplies the row and column bits, and the returned
allocator supplies the possibly wrapped words from the other teams' claims. -/
theorem ChosenReader.returnedClaimTicks {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {startBank : Bank w} {startMem : Memory w} {claim : List (List Bool)} {claimWidth : ℕ}
    {rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows claimWidth pub mac startBank startMem claim)
    (finish : Returns (Evaluator.finishExpansion Evaluator.signedOccurrences) pub mac startBank startMem)
    (bankOut : finish.val.2.2=out) :

    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    receipt.post.localBase+(par+Fintype.card J)+(T+1)*(par+Fintype.card J)+(par+Fintype.card J)+(par+Fintype.card J)+1=l.tallyBits →
    ∀ next : Returns Evaluator.leadEntry pub mac finish.val.2.1 out, traceCost next.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom output next
  have pklen : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  apply reader.leadTicks_le pub mac finish.val.2.1 out (l.valuation w) start A.dense A.ibase A.hbase l.tallyBits
    extension _ next
  intro _
  refine ⟨addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_⟩
  let a := receipt.post.arenaFor receipt.operands.length receipt.raw (par+Fintype.card J) (T+1) (0 : Fin (T+1)).val claimWidth
  let value (c : Fin (par+Fintype.card J)) := (∑ i : Fin (T+1), DiagonalTallyRAM.claimWord (w:=w) a.frame claim i.val c.val).val
  let power (i : Fin par) := value (Fin.castAdd (Fintype.card J) i)
  let gadget (g : J) := value (Fin.natAdd par (Fintype.equivFin J g))
  refine ⟨_,sourceAddress_value out A.ibase A.hbase l.tallyBits row col power gadget
    (fun j => (kept.row j.val j.isLt).trans (pinSource.1 j)) (fun j => (kept.col j.val j.isLt).trans (pinSource.2 j)) ?_ ?_⟩
  · intro i j
    have bit := (receipt.returned finish).2 (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [power,value,a,Fin.val_zero,Fin.val_castAdd,Nat.add_assoc,word,wordBit] using bit
  · intro g j
    have bit := (receipt.returned finish).2 (Fin.natAdd par (Fintype.equivFin J g)) j.val j.isLt
    rw [output,bankOut] at bit
    simpa only [gadget,value,a,Fin.val_zero,Fin.val_natAdd,Nat.add_assoc,word,wordBit] using bit

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalFinishReceipt
section
/-! # The signed finish receipt for the parsed header of a physical path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open scoped BigOperators Classical

variable {l : ReportLayout} {n d blocks b h K s D B T w : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (pos : Packet n d blocks → TableEntry n b h K s → Fin l.gadgets)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Cell → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s) (t : Fin T)
    (o : Orders tags words label team a t)
    (uses : PowerSlot (Fin T) (Fin l.parameters) B → UseRead)
    (cells : ∀ c : Cell, CellRead {v : N.Site // cell v = c} l.gadgets)
    (packets : Packet n d blocks × Vertex (n+1) → PacketRead)
    (reports : Cell → ReportCell l)
variable {reserve axes groups cap width : ℕ} (p : PositiveFields reserve axes groups cap T (l.parameters+l.gadgets) width)

local notation "rows" => physicalRow slot tags x pos words label team a
local notation "cs" => teamReports tags words label team a t o reports
local notation "Finish" => Evaluator.finishExpansion Evaluator.signedOccurrences

/-- The chronological operands whose addresses the team's selected-ID suffix
actually materializes, including all repeated table entries. -/
noncomputable abbrev receiptOperands (post : AfterTasks) (q : ReportCursor) (frame trueAddr : ℕ) : List Operand :=
  let earlier := cellOperands cs q
  let f := post.suffixFrame earlier.length o.nVertex l.zeroAddr l.parameters
  earlier++f.packetOperands frame trueAddr (fun i => (pathPacketID pos a (o.vertices i).val).val)

/-- A positive-header receipt at the actual post-cell state. The common claim is read
from the parsed bit bank. The local counts are obtained independently, from the
checked cells and native packet lookups of this same physical path. -/
noncomputable def finishReceipt (post : AfterTasks) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (state bank : Bank w) (mem selected : Memory w) (es : List (TeamRAM.Event w))
    (q : ReportCursor) (raw trueAddr : ℕ)
    (prepared : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      state mem es bank selected)
    (seed : SelectedSeed post pub mem raw (l.parameters+l.gadgets) T t.val width)
    (kept : ∀ k,k<post.start → k≠(pub 0).val+35 → selected k=mem k)
    (frame : (pub 0).val+101<post.start) (rawLo : (pub 0).val+45 ≤ raw)
    (rawHi : raw+T*(l.parameters+l.gadgets)*width ≤ post.start)
    (room : post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(l.parameters+l.gadgets)*w<2^w)
    (teamsFit : T<2^w) (widthFit : width ≤ w) (wpos : 0<w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ u, let i := (source u).val
      occurrencePair cs u = (i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts =
      countFields ((reports c).privateWires+(reports c).supplied) l.gadgets l.countWidth)
    (digits : ∀ c g j,(reports c).counts g j=
      (cells c).bank ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val))
    (rawBits : DiagonalTallyBits.WordsAt mem raw p.tallyWords)
    (bounded : ∀ j, rows t j<2^w) :
    let os := receiptOperands tags pos words label team a t o reports post q (pub 0).val trueAddr
    supplied selected post.fresh post.descriptors os → (selected ((pub 0).val+35)).val=os.length →
    os.length ≤ post.bound.operands →
    (∀ k,operandReads post.descriptors os k → outsidePointers (pub 0).val k ∧ k≠(pub 0).val+34) →
    FinishInput t rows width pub mac state mem p.tallyWords := by
  intro os suppliedRows count capacity sep
  let item (i : Fin o.nVertex) := packetOperand l.parameters (post.ids+i.val) l.zeroAddr ((pub 0).val+82)
    trueAddr (pathPacketID pos a (o.vertices i).val).val
  have perm : (os.map Operand.pair).Perm ((operands tags pos words label team a t o uses cells packets).map Operand.pair) :=
    emittedPairs_perm tags pos words label team a t o uses cells packets reports q item source align fields digits
      (fun _ => packetOperand_pair ..)
  have claims := signedClaim_source slot tags x pos words label team a t o uses cells packets post pub mac
    state bank mem selected es raw width os p.tallyWords prepared seed kept frame rawLo rawHi room teamsFit
    widthFit wpos suppliedRows count capacity sep rawBits p.tallyWords_length p.tallyWords_width perm
    useBit siteID bounded prepared
  exact ⟨post,raw,os,es,bank,selected,prepared,claims.1,claims.2,capacity⟩

omit [Fintype Cell] in
/-- On the canonical claim, every actual finish returns the typed path tally in
the query bank, with the parameter powers summed across their routed owner teams. -/
theorem finishReceipt_physical_bits (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w)
    (mem : Memory w) (receipt : FinishInput t rows width pub mac state mem p.tallyWords)
    (canonical : p.subtotals = canonicalSubtotals width rows)
    (bounded : ∀ i c,rows i c<2^width) (sumFit : ∀ c, ∑ i,rows i c<2^w)
    (z : Evaluator.Returns Finish pub mac state mem) (c : Fin (l.parameters+l.gadgets)) (j : ℕ) (hj : j<w) :
    z.val.2.2 (receipt.post.localBase+(l.parameters+l.gadgets)+T*(l.parameters+l.gadgets)+
      (l.parameters+l.gadgets)+(l.parameters+l.gadgets)+1+(c.val*w+j)) =
    word w (((∑ i : Fin T,tallyRow (pathTally slot tags x pos words label team a) i c).testBit j).toNat) := by
  have eq : p.tallyWords=DiagonalTallyRAM.broadcast width rows := by
    change splitFields width (T*(l.parameters+l.gadgets)) (List.ofFn p.subtotals) = _
    rw [canonical,ofFn_canonicalSubtotals,splitFields_broadcast]
  obtain ⟨z',_,_,actual⟩ := receipt.complete eq bounded sumFit
  rw [finish_eq z z']
  exact (actual c j hj).trans (congrArg (fun v : ℕ => word w (v.testBit j).toNat)
    (sum_physicalRow slot tags x pos words label team a c))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
end
end
