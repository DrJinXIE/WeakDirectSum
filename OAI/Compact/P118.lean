module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Compact.P103
public import OAI.Grouped.G027
public import OAI.Grouped.G036
public import OAI.Grouped.G025
public import OAI.Grouped.G052
public import OAI.Fused.W0074
public import OAI.Grouped.G043
public import OAI.Grouped.G053
public import OAI.Grouped.G050
public import OAI.Grouped.G039
public import OAI.Fused.W0076
public import OAI.Grouped.G031
public import OAI.Grouped.G046
public import OAI.Grouped.G051
public import OAI.Grouped.G047
public import OAI.Fused.W0082
public import OAI.Fused.W0030
public import OAI.Grouped.G048
public import OAI.Grouped.G035
public import OAI.Grouped.G034
public import OAI.Fused.W0085
public import OAI.Grouped.G037

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedWorkBottom
section


/-! # Private work of the true repeated original boxes

The fixed fine/report padding is present only at live original rows. The
remaining work is exactly the physical incoming width of the repeated cable
and exterior rectangles. Computing this width by the virtual scan also
covers empty and zero-copy sites without inspecting any opaque box.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

/-- Grouping all copies scales the true incoming area by their multiplicity. -/
theorem incoming_wide (copies : ℕ) (v : N.Site) : incoming (wide N copies) v = copies*incoming N v := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

/-- Length-only padding on the fixed original site rectangle. The same two
literal wires supply every bit of all rows. -/
noncomputable def bottomPad (w amount : ℕ) : Frame σ (Fin s × Fin w) :=
  (constants σ).select fun z => constPins w (if occupied z.1 then amount else 0) z.2

theorem bottomPad_size (amount : ℕ) : (bottomPad (σ := σ) occupied w amount).size ≤ 2 := by
  simpa only [bottomPad,Frame.select_size] using constants_size σ

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)
local notation3 "G₀" => wide N copies
local notation3 "prefix" => copies*(capFine+capReport)
local notation3 "stride" v => bottomStride (capFine+incoming N v) capReport

/-- The computed original work table agrees with the repeated program for
every opaque factor list, using the true grouped endpoint pins. -/
theorem bottom_covers (x : σ → Bool)
    (rep : Views.EndpointData (wide N copies) F site edge port x)
    (mask : ∀ i, occupied i = true ↔ i ∈ Set.range site)
    (boxes : N.Site → List CellSparse.Factor)
    (room : ∀ v, copies * bottomStride (capFine+incoming N v) capReport < 2^w) :
    let f := (exists_extent F (bottomPad occupied w (copies*(capFine+capReport)))).choose
    Covers site (fun v => (bornWith N edge port v copies capFine (stride v) (boxes v)).work) f x := by
  intro f
  let pad := bottomPad (σ := σ) occupied w prefix
  let temp (v : N.Site) : Site := ⟨prefix,incoming G₀ v,[],[]⟩
  have total (v : N.Site) : (temp v).size = copies * stride v := by
    simp only [temp,Site.size,incoming_wide,bottomStride]
    ring
  have hpad : Covers site (fun v => (temp v).work) pad x := by
    constructor
    · intro v
      have hv := (mask (site v)).mpr ⟨v,rfl⟩
      have fit : prefix < 2^w := (Nat.le_add_right prefix (incoming G₀ v)).trans_lt ((total v).trans_lt (room v))
      simpa only [pad,bottomPad,Frame.select_eval,hv,ite_true,temp,Function.comp_def] using
        constPins_value x w prefix fit
    · intro i hi
      have hn : occupied i = false := Bool.eq_false_iff.mpr (fun h => hi ((mask i).mp h))
      simpa only [pad,bottomPad,Frame.select_eval,hn,Bool.false_eq_true,ite_false,Function.comp_def] using
        constPins_value x w 0 (Nat.two_pow_pos w)
  have h := extent_covers G₀ F site edge port pad rep temp (fun _ => rfl) hpad
    (fun v => (total v).trans_lt (room v)) f ((exists_extent F pad).choose_spec.2 x)
  constructor
  · intro v; exact (h.live v).trans (total v)
  · exact h.hole

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0090
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceOwnedVisit
section
/-! # The owned scanner and actual constant installation at a decoded pinned assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)


set_option maxHeartbeats 1600000 in
/-- The original chronological native returns reconstructed at a pinned
assignment contain the route selected by the exact exterior replay and
the complete owned scan selected by its physical selector. Every
report history above this same underlying scan has these same three stages. -/
theorem PreparationFrame.sourceEquiv_native_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.routing.val,v.constants.val,v.owned.val) = ((z.2 u).val,((B raw).constants u).val,(physical u).val) := by
  intro full raw z physical v
  apply visits_rebuilt_observation id (F.schedule z.1 u) (F.empty z.1 u) (z.2 u) ((B raw).constants u) (physical u)

private theorem ownedHistory_eq_by_values
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w}
    (v : OwnedRuns ar p mac₀ b m) (z : OwnedRuns ar p' mac₁ b' m')
    (pubs : p=p') (macros : mac₀=mac₁) (registers : b=b') (memories : m=m')
    (runs : ∀ u, (v u).val=(z u).val) :
    ownedHistory ar p mac₀ b m v = ownedHistory ar p' mac₁ b' m' z := by
  subst p'; subst mac₁; subst b'; subst m'
  exact congrArg (ownedHistory ar p mac₀ b m) (funext fun u => Subtype.ext (runs u))

set_option maxHeartbeats 1250000 in
/-- All public arguments, initial banks, full chronological words and output
banks in the original decoded family equal those on the genuine scanner
receipt for its declared routed assignment. -/
theorem PreparationFrame.sourceEquiv_owned_history (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let z := F.replay fixed raw
    let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
        (fun u => (v u).owned) =
      ownedHistory ar (pub z.1) (mac z.1) (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2)
        physical := by
  intro full raw z physical v
  have ext : full.1=z.1 := Subtype.ext rfl
  have seen := F.sourceEquiv_native_visits fixed S B agree q reports
  have result (u : Fin (R+1)) : (v u).constants.val=((B raw).constants u).val ∧ (v u).owned.val=(physical u).val :=
    Prod.mk.inj (Prod.mk.inj (seen u)).2
  exact ownedHistory_eq_by_values (ar:=ar) (fun u => (v u).owned) physical (congrArg pub ext) (congrArg mac ext)
    (funext fun u => congrArg (fun x => x.2.1) (result u).1)
    (funext fun u => congrArg (fun x => x.2.2) (result u).1) (fun u => (result u).2)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrameSourceOwnedAt
section
/-! # The public arguments and complete ownership return of a prepared source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (builders : F.Builders fixed id owners) (agree : F.SourceAgreement fixed S builders)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val)

/-- The decoded source provides its own public words and ownership return.
The trace, register bank and RAM come from splitting its original native
preparation on the actual source exterior. -/
noncomputable def PreparationFrame.sourceOwnedAt (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  let original := (F.sourceEquiv fixed S builders agree).symm ⟨q,reports⟩
  let v := (visitsEquiv id (pub original.1 u) (mac original.1 u) (reg original.1 u)
    (mem original.1 u)).symm (original.2 u)
  (pub original.1 u,v.owned.val)

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalUniformSourceOwnedAt
section
/-! # Reindexing the actual issued ownership state at the common frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {Φ : Type} (atFrame : Φ → SourceReports ar owners) {physical uniform : Φ}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (builders : F.Builders fixed id owners)

/-- The native ownership register bank, trace and memory are the same after
the installed frame coordinates are replaced by their common value. The cast
carries the original report proposal and the selected padded route. -/
theorem PreparationFrame.sourceOwnedAt_onUniform (alignment : physical=uniform)
    (agree : F.SourceAgreement fixed (atFrame physical) builders)
    (q : {v : Declared ar owners decl // (atFrame physical).pins v.val})
    (reports : (atFrame physical).actual q.val.val) (u : Fin (R+1)) :
    let canonical := (congrArg (fun f => F.SourceAgreement fixed (atFrame f) builders) alignment).mp agree
    let padded : {v : Declared ar owners decl // (atFrame uniform).pins v.val} :=
      ⟨q.val,(congrArg (fun f => (atFrame f).pins q.val.val) alignment).mp q.property⟩
    let tape := cast (congrArg (fun f => (atFrame f).actual q.val.val) alignment) reports
    F.sourceOwnedAt fixed (atFrame physical) builders agree q reports u =
      F.sourceOwnedAt fixed (atFrame uniform) builders canonical padded tape u := by
  cases alignment
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceOwnedReceipt
section
/-! # Identifying the physically recovered ownership receipt at the exact source route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

open VPVNP.BurstRAM BorderVNP.Cube Physical Scatter Scatter.Assignment TeamContraction


variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (B : DeliveredBuilder ar owners decl raw id pub mac reg mem)
    (z : OwnedRuns ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2))
    {group : Fin ar.header.d → Fin (R+1)}

local notation3 (prettyPrint := false) "family" => ownedHistory ar pub mac (fun u => (B.constants u).val.2.1)
  (fun u => (B.constants u).val.2.2) z

/-- Every physical recovery of the native ownership pass has the very selector,
common traffic and private choices returned by its builder. The proof uses
injectivity of the full routed encoding, including each team's ordered tape. -/
theorem observedReceipt (any : ∃ v, ObservedOwned ar decl group family owners raw v) :
    ObservedOwned ar decl group family owners raw (B.owned z).val := by
  obtain ⟨v,obs⟩ := any
  have native := (Routed.realizes_iff owners Fin.valEmbedding ((family).layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) v _).mp obs.observed
  have same : v=(B.owned z).val := OAI.Computability.BorderVNP.Cube.Scatter.Assignment.Routed.native_injective owners (native.trans (B.observes z).symm)
  exact same ▸ obs

end RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)


/-- On the exact original prepared registers, the physical recovery witness
returned by the trace scanner belongs to the decoded route. No separate
identification or uniqueness premise on decoded selectors is required. -/
theorem PreparationFrame.sourceEquiv_owned_receipt (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let reached := ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1)
      (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)
    (∃ v, ObservedOwned ar decl F.group reached owners raw.val v) →
      ObservedOwned ar decl F.group reached owners raw.val q.val.val := by
  intro full raw v reached
  let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
  have restored := F.sourceEquiv_owned_history fixed S B agree q reports
  change reached = _ at restored
  rw [restored]
  intro any
  have seen := (B raw).observedReceipt physical any
  simp only [physical,Equiv.apply_symm_apply] at seen
  exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportFrame
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


/-- The physical source inverse reconstructs its local preparation by
passing each chosen report to its own physical assignment on the same pinned packet. -/
theorem PreparationFrame.sourceEquiv_return_reports (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let pin : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
    let input := (F.returnEquiv fixed id owners B).symm ⟨pin,fun t =>
      (agree.cells raw checked t).equiv.symm (reports t)⟩
    full=input := by
  intro full raw a checked pin input
  apply congrArg (F.returnEquiv fixed id owners B).symm
  rfl

/-- The remainder of the native computation at the exact state of the
shared router replay. Both cuts use this same dependent family. -/
abbrev PreparationFrame.RoutedInputs (raw : SharedWords ar decl) :=
  let z := F.replay fixed raw
  (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
    (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2

/-- All reports on one physically compatible assignment of the shared words. -/
abbrev PreparationFrame.LocalSelections (raw : SharedWords ar decl) :=
  Σ c : Subtype (B raw).pins, (u : Fin (R+1)) → ReportAssignments ((B raw).localRows c u).cells

/-- The joint equivalence at the routing cut, before the per-team scalar
constants, owned scans, report traversals and typed argument calls. -/
noncomputable def PreparationFrame.preparedRawEquiv :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)))
      (pub x u) (mac x u) (reg x u) (mem x u)) ≃
    Σ raw : SharedWords ar decl, F.RoutedInputs (id:=id) fixed raw :=
  exteriorPreparedEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed header
    F.length id pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame

/-- The remaining joint input returns after the physical router replay. -/
noncomputable def PreparationFrame.reportInputEquiv (raw : SharedWords ar decl) :
    F.RoutedInputs (id:=id) fixed raw ≃ F.LocalSelections fixed B raw :=
  let z := F.replay fixed raw
  nativeOwnedReportEquiv ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1)
    (fun u => (z.2 u).val.2.2) (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt
    (B raw).paths (B raw).localRows

/-- Separate the routing, local report and global indexing equivalences
before using any concrete RAM return as their argument. -/
theorem PreparationFrame.returnEquiv_decomposition :
    let pins := fun raw => (B raw).pins
    let rows := jointRowReportsEquiv ar owners decl pins (fun raw q u => ((B raw).localRows q u).layout)
      (fun raw q u => ((B raw).localRows q u).cells)
    F.returnEquiv fixed id owners B = (F.preparedRawEquiv (id:=id) fixed).trans
      ((Equiv.sigmaCongrRight (fun raw => F.reportInputEquiv fixed B raw)).trans rows) := by
  unfold PreparationFrame.returnEquiv nativePreparedReportEquiv PreparationFrame.preparedRawEquiv
    PreparationFrame.reportInputEquiv
  rfl

/-- The simulator's original schedule and routed return are concatenated
with precisely the selected post-routing continuation on each team. -/
theorem PreparationFrame.preparedRawEquiv_rebuilt (raw : SharedWords ar decl)
    (inputs : let z := F.replay fixed raw
      (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
        (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2) :
    let z := F.replay fixed raw
    (F.preparedRawEquiv (id:=id) fixed).symm ⟨raw,inputs⟩ =
      ⟨z.1,fun u => (fixedScheduleEquiv id (F.schedule z.1 u) (F.empty z.1 u)) ⟨z.2 u,inputs u⟩⟩ := by
  unfold PreparationFrame.preparedRawEquiv exteriorPreparedEquiv
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportReconstruction
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Chronological rows of the physical source inverse -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


private theorem orderedInverse {I X Y : Type*} {V W : I → Type*} (all : X ≃ Y) (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (sort : Sigma W ≃ Y)
    (decomposed : all=start.trans ((Equiv.sigmaCongrRight localEquiv).trans sort)) (y : Y) (i : I) (w : W i)
    (picked : sort.symm y=⟨i,w⟩) :
    all.symm y=start.symm ⟨i,(localEquiv i).symm w⟩ := by
  subst all
  exact congrArg (fun pair => start.symm ((Equiv.sigmaCongrRight localEquiv).symm pair)) picked

local notation3 (prettyPrint := false) "reportPins" => fun raw : SharedWords ar decl => (B raw).pins
local notation3 (prettyPrint := false) "assignedCharts" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).layout
local notation3 (prettyPrint := false) "assignedCells" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).cells
local notation3 (prettyPrint := false) "allSorted" => jointRowReportsEquiv ar owners decl reportPins assignedCharts assignedCells
local notation3 (prettyPrint := false) "inputsOf(" p ")" => (pinnedMatchingEquiv ar owners decl reportPins).symm p

/-- Taking the inverse at the declared row cut recovers the unique native
word table together with its selected owned and local returns. -/
theorem PreparationFrame.returnEquiv_input (pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins))
    (rs : let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
      (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells) :
    let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
    (F.returnEquiv fixed id owners B).symm ⟨pn,rs⟩ =
      (F.preparedRawEquiv (id:=id) fixed).symm ⟨x.1,(F.reportInputEquiv fixed B x.1).symm ⟨x.2,rs⟩⟩ := by
  have shapeProof := F.returnEquiv_decomposition fixed B
  have sorted := jointRowReportsEquiv_rebuilt ar owners decl reportPins assignedCharts assignedCells pn rs
  with_reducible_and_instances
    have actual := orderedInverse (V:=F.RoutedInputs (id:=id) fixed) (W:=F.LocalSelections fixed B)
      (F.returnEquiv fixed id owners B) (F.preparedRawEquiv (id:=id) fixed) (fun raw => F.reportInputEquiv fixed B raw)
      allSorted shapeProof ⟨pn,rs⟩ (inputsOf(pn)).1 ⟨(inputsOf(pn)).2,rs⟩ sorted
  dsimp only at actual ⊢
  with_reducible_and_instances exact actual

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceChosenReturn
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The routed physical return selected by a particular joint report proposal -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 550000
set_option maxRecDepth 6500

local notation3 (prettyPrint := false) "chosenAt(" packet "," ok ")" =>
  (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm ⟨(packet).val,ok⟩

private theorem changeInputIndex {I X : Type*} {V W : I → Type*} (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (i j : I) (a : W i) (b : W j) (h : Sigma.mk i a=Sigma.mk j b) :
    start.symm ⟨i,(localEquiv i).symm a⟩=start.symm ⟨j,(localEquiv j).symm b⟩ :=
  congrArg (fun packet : Sigma W => start.symm ⟨packet.1,(localEquiv packet.1).symm packet.2⟩) h

/-- A declared proposal reconstructs the particular shipped router and the
matching owned/local input continuation for every team. The equality retains
the whole source run, including its registers and memory. -/
theorem PreparationFrame.sourceEquiv_chosen_return (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
    let z := F.replay fixed raw
    let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
    (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩ =
      ⟨z.1,fun t => (fixedScheduleEquiv id (F.schedule z.1 t) (F.empty z.1 t)) ⟨z.2 t,inputs t⟩⟩ := by
  intro raw a checked rs z inputs
  let pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
  have s0 := F.sourceEquiv_return_reports fixed S B agree q reports
  have s1 := F.returnEquiv_input fixed B pn rs
  have s2 := F.preparedRawEquiv_rebuilt (id:=id) fixed raw inputs
  dsimp only [pn,rs,inputs,raw,a,checked] at s0 s1 s2
  with_reducible_and_instances have firstTwo := s0.trans s1
  let named := (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm pn
  let original : Σ word, F.LocalSelections fixed B word := ⟨named.1,named.2,rs⟩
  let current : Σ word, F.LocalSelections fixed B word := ⟨raw,checked,rs⟩
  have name_eq : original=current := by rfl
  let leftData : F.LocalSelections fixed B (chosenAt(q,checked.property)).1 := ⟨(chosenAt(q,checked.property)).2,rs⟩
  have state_eq := changeInputIndex (V:=fun word => F.RoutedInputs (id:=id) fixed word)
      (W:=fun word => F.LocalSelections fixed B word) (F.preparedRawEquiv (id:=id) fixed)
      (fun word => F.reportInputEquiv fixed B word) (chosenAt(q,checked.property)).1 raw leftData ⟨checked,rs⟩ name_eq
  dsimp only [leftData,pn,rs,raw,a,checked] at state_eq
  with_reducible_and_instances have currentState := firstTwo.trans state_eq
  with_reducible_and_instances have fullEq := currentState.trans s2
  dsimp only [z,inputs,rs,checked,a,raw]
  with_reducible_and_instances exact fullEq

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportVisit
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 420000
set_option maxRecDepth 6500

/-- For arbitrary report guesses the actual source equivalence returns that
same report on the previously reconstructed control state and then runs the
typed argument program on its particular output. No equality of field values
or validity test of the private cells is used. -/
theorem PreparationFrame.sourceEquiv_report_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let ctl := (((B raw).paths a).returns.mpr checked.property).some u
    let data := (B raw).localRows checked u
    let bits := ((agree.cells raw checked u).equiv).symm (reports u)
    let report := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let args := (arguments_returns (data.argumentsFit ctl bits)).some
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro full raw a checked ctl data bits report args v
  let physical := (B raw).owned.symm a
  let z := F.replay fixed raw
  let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
  let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
  have fullEq := F.sourceEquiv_chosen_return fixed S B agree q reports
  have last := nativeOwnedReportEquiv_rebuilt ar owners decl raw.val id (pub z.1) (mac z.1)
    (fun t => (z.2 t).val.2.1) (fun t => (z.2 t).val.2.2) (B raw).constants (B raw).owned (B raw).pins
    (B raw).controlsAt (B raw).paths (B raw).localRows checked rs u
  let tail := (fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits
  have localInput : inputs u=(inputCut id (pub z.1 u) (mac z.1 u) ((B raw).constants u)).symm
      ⟨physical u,tail⟩ := last
  with_reducible_and_instances
    have assembled := returned_report_visits id pub mac reg mem z.1 (F.schedule z.1) (F.empty z.1)
      z.2 inputs full fullEq u ((B raw).constants u) (physical u) ctl data bits localInput
  dsimp only [v,report,args]
  with_reducible_and_instances exact assembled

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBroadcastOwnerReceipt
section
/-! # The chronological owner receipt on the inverse complete broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

local notation "AllPreps" => Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c

/-- The route, installed constants, and owned return in one restored physical preparation. -/
noncomputable def broadcastVisitWords (full : AllPreps) (u : Fin (R+1)) :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  (v.routing.val, v.constants.val, v.owned.val)

/-- Joint scanner events in the seven real preparations associated to this broadcast. -/
noncomputable def broadcastOwnedHistory (full : AllPreps) :=
  let v := fun u => (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u)
    (reg full.1 full.2.1 u) (mem full.1 full.2.1 u)).symm (full.2.2 u)
  ownedHistory ar (pub full.1 full.2.1) (mac full.1 full.2.1) (fun u => (v u).constants.val.2.1)
    (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)

section
variable (c : RawBroadcast ar)
    (F : PreparationFrame G (L c) ar (decodedBroadcast ar c) (header c) pin (pub c) (mac c) (reg c) (mem c))
    (B : F.Builders fixed id owners) (agreement : F.SourceAgreement fixed S B)
    (dcl : {v : Declared ar owners (decodedBroadcast ar c) // S.pins v.val}) (rows : S.actual dcl.val.val)

private theorem source_broadcast_visits (u : Fin (R+1)) :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastVisitWords ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ u =
      ((z.2 u).val,(b.constants u).val,(b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩ u).val) :=
  F.sourceEquiv_native_visits fixed S B agreement dcl rows u

private theorem source_broadcast_owned :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastOwnedHistory ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ =
      ownedHistory ar (pub c z.1) (mac c z.1) (fun u => (b.constants u).val.2.1)
        (fun u => (b.constants u).val.2.2) (b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩) :=
  F.sourceEquiv_owned_history fixed S B agreement dcl rows

end

/-- The inverse of the physical cube-header quotient returns the exact
routed wires, constant installation, and complete owned trace at every
team. These reads precede the subsequent independent report guesses. -/
theorem allBroadcastPreparedEquiv_nativeVisits
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastVisitWords ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) u =
      ((z.2 u).val,(B.constants u).val,(physical u).val) := by
  intro c f raw z B physical
  have step := congrArg (fun e => broadcastVisitWords ar id L header pub mac reg mem e u) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_visits G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  with_reducible exact observed

/-- The full original ownership history at this returned broadcast can be used
directly wherever the delivered physical scanner receipt is required. -/
theorem allBroadcastPreparedEquiv_ownedHistory
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastOwnedHistory ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) =
      ownedHistory ar (pub c.val z.1) (mac c.val z.1) (fun u => (B.constants u).val.2.1)
        (fun u => (B.constants u).val.2.2) physical := by
  intro c f raw z B physical
  have step := congrArg (broadcastOwnedHistory ar id L header pub mac reg mem) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_owned G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports
  with_reducible exact observed

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalRetainedBottom
section
/-! # Recovering bottom wire choices from the actual installed private banks

Each original site has a unique final host. Its intrinsic private bank is the
row-major array of completed original copies. All inherited cut and subdivision
records append forced work, and final cell placement appends the current incident
words. The decoder reads the original prefix in the true installed cell slab.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open scoped Classical

variable {D m np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {Cell : Type}
    (N : Network D P bits) (cell : N.Site → Cell) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : Site.Programs N)
    {J : Type*} (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)

/-- Work and incidence width physically allocated for a whole host program. -/
abbrev placedSize (state : Site.Programs N) (v : N.Site) := (state v).program.size

/-- Each original copy starts at its old offset in the actual final site, even
after its private program has retained several subdivisions and crossing epochs. -/
def retainedLocation (j : J) : BottomLocation N (placedSize N state) (slabs j) (mult j) where
  site := host j
  offset := 0
  fits := (Nat.zero_add _).le.trans ((birthWidth j).symm.le.trans
    ((state (host j)).retention.work_le.trans (Nat.le_add_right ..)))

/-- All non-private fields in a completed one-copy bottom slab. -/
abbrev BottomFields (s : Slab) := (Fin s.supplied → Bool) × (Fin s.incoming → Bool) × (Fin s.used → Bool)

/-- The complete work tape at a retained original site at its birth. -/
def originalWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (j : J) (k : Fin (state (host j)).birth.work) : Bool :=
  let coord := finProdFinEquiv.symm (Fin.cast (birthWidth j) k)
  let f := data j coord.1
  (slabs j).complete (z j coord.1) f.1 f.2.1 f.2.2 coord.2

/-- The intrinsic work of a site, using the actual bottom copy contents exactly
when this is the retained host of an original input. -/
noncomputable def sourceWork (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (v : N.Site) : Fin (state v).birth.work → Bool := by
  by_cases hv : ∃ j, host j = v
  · let j := hv.choose
    exact (hv.choose_spec ▸ originalWork N state host slabs mult birthWidth z data j)
  · exact other v

/-- Host injectivity retrieves the prescribed original copy at its own birth address. -/
theorem sourceWork_at (z : BottomChoices slabs mult) (data : ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : ∀ v : N.Site, Fin (state v).birth.work → Bool) (j : J) :
    sourceWork N state host slabs mult birthWidth z data other (host j) =
      originalWork N state host slabs mult birthWidth z data j := by
  have hx : ∃ k, host k = host j := ⟨j,rfl⟩
  have agree (k : J) (e : host k = host j) :
      (e ▸ originalWork N state host slabs mult birthWidth z data k) =
        originalWork N state host slabs mult birthWidth z data j := by
    obtain rfl := host.injective e
    rfl
  unfold sourceWork
  rw [dite_eq_left hx]
  exact agree _ hx.choose_spec

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Cell]
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

variable (supply : Routed (b := b) (s := s) owners → ∀ c, Fin (suppliedSize N cell c) → Bool)
    (fields : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ j, Fin (mult j) → BottomFields (slabs j))
    (other : BottomChoices slabs mult → Routed (b := b) (s := s) owners → ∀ c, (Fin (guessedSize N cell c) → Bool) → ∀ v : N.Site, Fin (state v).birth.work → Bool)

/-- The actual installed incidence data and the uniquely extended intrinsic work
at each site, as addressed by the physical cell's site-word map. -/
noncomputable def retainedExpected (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners) : Expected N cell (placedSize N state) := fun c g =>
  let input := fun v : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID v g (supply q c) ∘ Fin.cast (state v.val).size
  let work := fun v : {v : N.Site // cell v=c} => (state v.val).retention.complete (input v)
    (sourceWork N state host slabs mult birthWidth z (fields z q c g) (other z q c g) v.val)
  siteWords N cell c siteID (placedSize N state)
    (Placement.install N cell c siteID edgeID portID (fun v => (state v).program) (fun v => (state v).size)
      g (supply q c) work)

omit [DecidableEq Cell] in
/-- The particular retained original lane contains the complete designated data of its
birth copy, including the actual fine guessed and supplied bits and the report lanes. -/
theorem retainedExpected_lane (z : BottomChoices slabs mult) (q : Routed (b := b) (s := s) owners)
    (j : J) (i : Fin (mult j)) (g : Fin (guessedSize N cell (cell (host j))) → Bool)
    (k : Fin (slabs j).stride) :
    let f := fields z q (cell (host j)) g j i
    retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
      z q (cell (host j)) g ⟨host j,rfl⟩ (BottomLocation.lane N (placedSize N state)
        (retainedLocation N state host slabs mult birthWidth j) i k) =
      (slabs j).complete (z j i) f.1 f.2.1 f.2.2 k := by
  let c := cell (host j)
  let data := fields z q c g
  let v : {v : N.Site // cell v=c} := ⟨host j,rfl⟩
  let input := fun u : {v : N.Site // cell v=c} =>
    Placement.canonical N cell c edgeID portID u g (supply q c) ∘ Fin.cast (state u.val).size
  let work := fun u : {v : N.Site // cell v=c} => (state u.val).retention.complete (input u)
    (sourceWork N state host slabs mult birthWidth z data (other z q c g) u.val)
  let lane := Fin.cast (birthWidth j).symm (finProdFinEquiv (i,k))
  let here := state (host j)
  have native := Placement.read_install N cell c siteID edgeID portID (fun u => (state u).program)
    (fun u => (state u).size) g (supply q c) work v
  have atLane := congrFun native ((lane.castLE here.retention.work_le).castAdd here.program.incoming)
  have named : BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k =
      (lane.castLE here.retention.work_le).castAdd here.program.incoming := by
    apply Fin.ext
    simp [BottomLocation.lane,retainedLocation,lane]
  change retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other
    z q c g v (BottomLocation.lane N (placedSize N state) (retainedLocation N state host slabs mult birthWidth j) i k) = _
  rw [named]
  refine atLane.trans ((Fin.append_left (work v) (input v) _).trans ?_)
  rw [show work v _ = _ from here.retention.complete_prefix (input v) _ lane]
  change sourceWork N state host slabs mult birthWidth z data (other z q c g) (host j) lane = _
  rw [sourceWork_at]
  simp only [originalWork,lane,Fin.cast_cast,Fin.cast_eq_self,Equiv.symm_apply_apply]
  rfl

omit [DecidableEq Cell] in
/-- The true installed expected banks have the precise bottom-copy images consumed by
the native wire decoder. -/
theorem retainedBottomImages :
    BottomImages N cell (placedSize N state) owners slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j)
      (retainedExpected N cell siteID edgeID portID state host slabs mult birthWidth owners supply fields other) := by
  intro z q j i g
  let f := fields z q (cell (host j)) g j i
  exact ⟨f.1,f.2.1,f.2.2,retainedExpected_lane N cell siteID edgeID portID state host slabs mult birthWidth owners
    supply fields other z q j i g⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalCellRetainedGuard
section
/-! # A placed guard recovers the birth work and the true incident words

The actual sparse row group contains the terminal site's translated records
and the final cable and port ties. At a fixed cell bank, its checked observations
recover the original site's work and every forced retained and incident lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical


variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') {Cell : Type} (cell : N.Site → Cell) (c : Cell)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
variable (state : Site.Programs N)
abbrev prog := fun v : N.Site => (state v).program
abbrev programSizesW0090 := fun v : N.Site => (state v).program.size

/-- A site's successful placed rows are equivalent to one birth work vector,
with the same observation list, whose forced extension and true local input
exactly occupy this site's slice of the original guessed cell bank. -/
theorem checked_site_birth_iff (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (programSizesW0090 N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (merged : List (List Factor)) (base : N.Site → ℕ) (v : {v : N.Site // cell v=c})
    (loc : (state v.val).birth.Local) (schema : (state v.val).program.Schema)
    (span : base v.val+(state v.val).program.boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).program.boxes.length, merged.getD (base v.val+j) [] = (state v.val).program.boxes.getD j [])
    (relative : (state v.val).program.RelativeBoxes) (os : List (Bool × Option ℕ)) :
    let L := state v.val
    let inputs := canonical N cell c edgeID portID v g x ∘ Fin.cast L.size
    let z := siteWords N cell c siteID (programSizesW0090 N state) a v
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID (prog N state) base v,[]⟩ : Directory)
    dir.guardedObservations (lookup (bank N cell c (programSizesW0090 N state) g a x)) = some os ↔
      ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some os ∧
        z = Fin.append (L.retention.complete inputs orig) inputs := by
  intro L inputs z dir
  let program := prog N state
  let s := L.program
  let mem := lookup (bank N cell c (programSizesW0090 N state) g a x)
  let shift := siteBase N cell c siteID (programSizesW0090 N state) v
  let work : Fin s.work → Bool := fun j => z (Fin.castAdd s.incoming j)
  have tiesSpec : (∀ r ∈ ties N cell c siteID edgeID portID program v, r.Valid merged mem) ↔ z = Fin.append work inputs := by
    have both := ties_valid N cell c siteID edgeID portID program v L.size g a x merged
    constructor
    · intro all
      have same := both.mp all
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · exact (Fin.append_left work inputs k).symm
      · rw [Fin.append_right]
        exact congrFun same (Fin.cast L.size k)
    · intro eq
      apply both.mpr
      funext j
      change z (Fin.natAdd s.work (Fin.cast L.size.symm j)) = _
      rw [eq,Fin.append_right]
      simp [inputs]
  have result (placed : z=Fin.append work inputs) :
      s.placedObserve merged shift (base v.val) mem = s.observe (bits work inputs) := by
    rw [s.placed_observe merged shift (base v.val) (fun r hr => (schema r hr).1) span get (relative.reachable shift)]
    apply L.retention.locality loc
    intro j hj
    change j < s.work+L.program.incoming at hj
    rw [bits,dite_eq_left hj]
    exact (site_at N cell c (programSizesW0090 N state) siteID g a x v ⟨j,hj⟩).trans (congrFun placed ⟨j,hj⟩)
  change (⟨merged,siteRows N cell c siteID edgeID portID program base v,[]⟩ : Directory).guardedObservations mem = _ ↔ _
  rw [site_checked]
  by_cases hz : z=Fin.append work inputs
  · rw [ite_eq_left (tiesSpec.mpr hz)]
    change s.placedObserve merged shift (base v.val) mem = some os ↔ _
    rw [result hz,L.retention.observe_iff loc]
    constructor
    · rintro ⟨orig,birth,complete⟩
      exact ⟨orig,birth,complete ▸ hz⟩
    · rintro ⟨orig,birth,complete⟩
      refine ⟨orig,birth,funext fun j => ?_⟩
      exact (Fin.append_left _ _ j).symm.trans (congrFun complete (Fin.castAdd _ j)).symm
  · rw [ite_eq_right (mt tiesSpec.mp hz)]
    constructor
    · intro bad; cases bad
    · rintro ⟨orig,_,complete⟩
      apply hz.elim
      have eq : work = L.retention.complete inputs orig := funext fun j =>
        (congrFun complete (Fin.castAdd _ j)).trans (Fin.append_left _ _ j)
      exact eq.symm ▸ complete

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0095
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSameReportVisits
section
/-! # Actual signed report visits on the source's immutable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalResidueRAM DiagonalTallyAllocation DiagonalTallyCellReports



variable {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {w description : ℕ} {pub : Arg → Word w} {m : Memory w}

include same

/-- Resetting or guessing different counts and uses on an otherwise
identical directory leaves the genuine allocation valid. -/
theorem SameReportCells.source_allocation (alloc : ReportAllocation pre post banks l cs q) :
    ReportAllocation pre post banks k ds q := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have equal : cellsOfTape cs tape=ds := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  rw [←equal]
  exact alloc.tape _ _

/-- Every tape maps to identical chronological scanner inputs on the same
physical control RAM. The prepared source is valid before a report is chosen. -/
theorem SameReportCells.source_seed (seed : PreparedReportInput pub m cs q description) :
    PreparedReportInput pub m ds q description := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨ds,clear.symm⟩
  have length : ds.length=cs.length := z.length
  refine ⟨seed.framePointer,seed.first,by simpa only [length] using seed.seeded,seed.frameRoom,seed.controlRoom,
    by simpa only [length] using seed.headerRoom,seed.rawRoom,?_⟩
  intro a
  have equal : tapeCells a 0 cs=tapeCells a 0 ds :=
    (redecode a (fun _ => false) cs 0 0).symm.trans
      ((congrArg (tapeCells a 0) clear).trans (redecode a (fun _ => false) ds 0 0))
  exact equal ▸ seed.inputs a

/-- The sampled tail changes neither the immutable headers nor the occupied
site's delivered operand words and bounds. This also holds on failed proposals. -/
theorem SameReportCells.source_received (m₀ : ℕ → ℕ)
    (held : ∀ c∈cs, c.Received w description m₀) (source : ReportAssignments ds) :
    ∀ c∈source.val, c.Received w description m₀ := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let z : ReportAssignments cs := ⟨source.val,source.property.trans clear.symm⟩
  let tape := (reportAssignmentEquiv cs).symm z
  have eqn : cellsOfTape cs tape=source.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply z)
  intro c h
  rw [←eqn] at h
  obtain ⟨d,hd,offset,rfl⟩ := from_cells _ cs 0 h
  exact tape_Received (held d hd) _ offset

variable (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ReportAssignments ds)

/-- The inverse report assignment on the physical rows returns exactly the
same trace and memory as running the source row assignment on that control
state. The bit equality is obtained from the program's choice stream. -/
theorem SameReportCells.source_return :
    assignedReportReturnEquiv seed mac s (same.equiv.symm src) =
      assignedReportReturnEquiv (same.source_seed seed) mac s src := by
  apply (reportReturnEquiv (same.source_seed seed) mac s).symm.injective
  apply List.ofFn_injective
  rw [←reportReturnEquiv_recover,←reportReturnEquiv_recover]
  have bits := same.equiv_bits (same.equiv.symm src)
  rw [Equiv.apply_symm_apply] at bits
  exact ((assignedReportReturnEquiv_spec seed mac s (same.equiv.symm src)).1.2.1.trans bits.symm).trans
    (assignedReportReturnEquiv_spec (same.source_seed seed) mac s src).1.2.1.symm

/-- On this actual report return the ledger's source tape is the exact
private report tape read by the machine, including unused or false bits. -/
theorem SameReportCells.returned_source_tape {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    (reportReturnEquiv (same.source_seed seed) mac s).symm z=(reportAssignmentEquiv ds).symm src := by
  rw [ret,same.source_return seed mac s src]
  exact Equiv.symm_apply_apply _ _

/-- The ledger's cell list on that real native visit is exactly the source
proposal. This identifies the addresses, count bits, selections and order
together. -/
theorem SameReportCells.returned_source_rows {z : Returns prepareCellReports pub mac s m}
    (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src)) :
    cellsOfTape ds ((reportReturnEquiv (same.source_seed seed) mac s).symm z)=src.val := by
  rw [same.returned_source_tape seed mac s src ret]
  exact congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply src)

/-- The binding records, supplemental counters and physical tail bits read
from the report output have the source candidate's exact contents. -/
theorem SameReportCells.returned_source_bindings (alloc : ReportAllocation pre post banks l cs q)
    {z : Returns prepareCellReports pub mac s m} (ret : z=assignedReportReturnEquiv seed mac s (same.equiv.symm src))
    (i : Fin src.val.length) :
    let previous := (src.val.take i.val).foldl (fun a c => c.after a) q
    src.val[i.val].BindingReadback previous (readings z.val.2.2) := by
  rw [ret,same.source_return seed mac s src]
  exact assignedReportReturn_bindingReadback (same.source_allocation alloc) (same.source_seed seed) mac s src i

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSameReportIntervals
section
/-! # Reindex the physical descriptor, bank and word bounds at the report installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports


/-- Transfer the actual source's slot intervals and private-word bound to the
builder's inputs, even if a different tape is installed on its proposed rows. -/
theorem SameReportCells.physicalRoom {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) {description stride w : ℕ} (intervals : SiteIntervals ds description stride)
    (words : ∀ c∈ds, c.privateWires+c.supplied+c.tailWidth<2^w) :
    SiteIntervals cs description stride ∧ ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w := by
  obtain ⟨layout,clear⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at clear
  let rows : ReportAssignments ds := ⟨cs,clear⟩
  let tape := (reportAssignmentEquiv ds).symm rows
  have eq : cellsOfTape ds tape=cs := congrArg Subtype.val ((reportAssignmentEquiv ds).apply_symm_apply rows)
  rw [←eq]
  constructor
  · intro c hc b hb
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    obtain ⟨original,hm,j,rfl⟩ := from_bundles _ row.bundles _ hb
    have seen := intervals row hr original hm
    rw [ReportCell.withTape_tailWidth]
    exact seen
  · intro c hc
    obtain ⟨row,hr,i,rfl⟩ := from_cells _ ds 0 hc
    rw [ReportCell.withTape_tailWidth]
    exact words row hr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReturnedInputs
section
/-! # Fitted inputs on the observed control and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m v : Memory w} {l : ReportLayout} {ds : List (ReportCell l)}

/-- The fitted report scanner and argument writer on the same reached states,
together with the actual values of all the report choices. -/
structure ReportArgumentCut (actual : Returns prepareCellReports pub mac t v)
    (src : ReportAssignments ds) (q : ReportCursor) (description : ℕ) where
  /-- The scanner starts at the actual control memory. -/
  seed : PreparedReportInput pub v ds q description
  /-- Its chronological private tape agrees with the original assignment. -/
  chosen : (reportAssignmentEquiv ds).symm src = (reportReturnEquiv seed mac t).symm actual
  /-- The sparse argument program reads the observed report bank and memory. -/
  argument : ArgumentInput pub mac actual.val.2.1 actual.val.2.2

/-- Use equality of the native return values to put both fitted programs
on the observed execution. The source and physical report directories
may differ in all their sampled fields. -/
noncomputable def LocalReportData.observedCut (data : LocalReportData pub mac s m)
    (ctl : Returns controls pub mac s m) (same : SameReportCells data.cells ds)
    (src : ReportAssignments ds) (actual : Returns prepareCellReports pub mac t v)
    (start : (t,v)=ctl.val.2)
    (returned : actual.val=(assignedReportReturnEquiv (data.seed ctl) mac ctl.val.2.1 (same.equiv.symm src)).val) :
    ReportArgumentCut actual src data.cursor data.description := by
  have eqReg : t=ctl.val.2.1 := congrArg Prod.fst start
  have eqMem : v=ctl.val.2.2 := congrArg Prod.snd start
  subst t v
  have run := Subtype.ext returned
  let fit := data.argumentsFit ctl (same.equiv.symm src)
  exact ⟨same.source_seed (data.seed ctl), (same.returned_source_tape (data.seed ctl) mac ctl.val.2.1 src run).symm,
    (congrArg (fun z => ArgumentInput pub mac z.2.1 z.2.2) returned).mpr fit⟩

/-- The typed-task memory seen on the true sparse suffix is the builder's
published image. In particular the writer's fitted sparse source can be
evaluated on this very memory. -/
theorem ArgumentInput.visited_publication (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    readings parts.2.1.val.2.2=fit.tasks.published (readings parts.1.val.2.2) := by
  intro parts
  obtain ⟨_,_,_,run,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    fit.tasks fit.frame (fit.fields parts.1) (fit.room parts.1)
  exact (congrArg readings (parts.2.1.property.unique_of_deterministic (by decide) run).2.2).trans image

/-- The sparse launcher selected by the checked local builder on the
attained argument history. -/
noncomputable def ArgumentInput.visitedSource (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    SparseCallInput pub parts.2.1.val.2.2 :=
  fit.sparse _ _ (fit.visited_publication args)

/-- The fragment emitter's fitted layout is exactly the one loaded from
the observed post-report memory. -/
theorem ReportArgumentCut.fragment_fit {actual : Returns prepareCellReports pub mac t v} {src : ReportAssignments ds}
    {q : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual src q description) :
    (FragmentRows.Layout.fromFrame (pub 0).val (readings actual.val.2.2)).Fits w (readings actual.val.2.2) :=
  cut.argument.fragments.loaded ▸ cut.argument.fragments.fit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalTapeDirectory
section
/-! # The native private tape in a single returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder


variable (dir : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (l : ReportLayout)
    (host : Fin dir.bundles → Fin dir.cells) (sources : Fin dir.bundles → ReportBundle)
    (loaded : ℕ → ℕ) (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local notation3 (prettyPrint := false) "cs" => directoryCells dir rows l host sources loaded digits

/-- Position of this global cell in the team's chronological choice tape. -/
noncomputable def localTapePosition (first c : ℕ) : ℕ :=
  first+(((cs).take (rows.before loaded c)).map ReportCell.tailWidth).sum

/-- The local scanner's actual grouped cell with its private selected bits. -/
noncomputable def localTapedCell (tape : ℕ → Bool) (first c : ℕ) : ReportCell l :=
  (directoryCell dir rows l host sources loaded digits c).withTape tape
    (localTapePosition dir rows l host sources loaded digits first c)

/-- The private row at the returned global ordinal uses exactly the bits
following all preceding local rows. No other team's ownership enters. -/
theorem localTapedCell_at (tape : ℕ → Bool) (first : ℕ) (i : Fin (rows.before loaded rows.cells)) :
    localTapedCell dir rows l host sources loaded digits tape first (globalCell rows.toLayout loaded i.val) =
      (tapeCells tape first cs)[i.val]'(by simpa only [tapeCells_length,directoryCells,List.length_ofFn] using i.isLt) := by
  let j : Fin (cs).length := ⟨i.val,by simpa only [directoryCells,List.length_ofFn] using i.isLt⟩
  have which := (global_spec rows.toLayout loaded i.isLt).2.2
  change rows.before loaded (globalCell rows.toLayout loaded i.val)=i.val at which
  rw [localTapedCell,localTapePosition,which,tapeCells_get tape first cs j]
  simp only [directoryCells,List.getElem_ofFn,j]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPublicCap
section
/-! # Word room from the public descriptors and separately charged private work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover CellAddresses

open scoped Classical

variable {D : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {K : Type*} {lev : ℕ}
variable (p : PlacedPack D P bits K I lev) (program : Site.Programs p.pack.layout)

/-- The programmed site's numeric extent is bounded using only its public
descriptor prior, its separately charged expanded work, and the physical
incident words. The opaque body syntax is not used in this estimate. -/
theorem size_lt_of_bankWithin {B w : ℕ} (cap : RecordsWithin p program.bankFields true B)
    (word : 2*B < 2^w) (v : p.pack.layout.Site) : (program v).program.size < 2^w := by
  let data := program.bankFields
  let one := localRecords p.pack.layout true data.prior data.payload (fun u => u=v)
  have hw : (program v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (program v).program.work ≤ (program v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (program v).program.incoming ≤ one := (program v).size.le.trans
    (wireCapacity_le p.pack.layout id v data.prior data.payload)
  have hb : one ≤ B := (localRecords_mono p.pack.layout true data.prior data.payload
    (fun u hu => congrArg (fun z => productAddress lev (p.site z)) (show u=v from hu))).trans
    ((Nat.le_add_left _ 1).trans (cap _))
  exact (Nat.add_le_add (hw.trans hb) (hi.trans hb)).trans_lt ((two_mul B).symm.trans_lt word)

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Shortening Packing Packing.Inherited InheritedBank
open scoped Classical

variable {D m k d lev : ℕ} [NeZero D] {K P I Bin : Type} [Field K] [Fintype P] [Fintype I] [Fintype Bin]
variable {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin lev child)
variable (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable {V E np : ℕ} (site : (s.result e q).pack.layout.Site ↪ Fin V) (edge : (s.result e q).pack.layout.Edge ↪ Fin E)
variable (port : Fin k × P ↪ Fin np) (seeds : ((I → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (data : ∀ i, RecordData (child i).pack.layout)

/-- The true installed lineage at the selected output obeys its bank field
budget in both modes, before the destination's dense cable reindexing. -/
theorem privatePrograms_bankWithin {C T : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (hT : 0<T)
    (cap : ∀ i, RecordsWithin (child i) (data i) ex T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v) :
    RecordsWithin (s.result e q) (s.privatePrograms e q old site edge port seeds position).bankFields ex
      (loadMultiplier e*C*k*T) := by
  intro t
  have bounded := s.bankRecordData_within e q data cert ex T hT cap t
  have small := bankRecords_le (s.result e q).pack.layout (s.privatePrograms e q old site edge port seeds position)
    (s.bankRecordData e q data) ex (fun v =>
      ⟨s.privatePrograms_public_le e q old data site edge port seeds position (fun i u => (charge i u).1) v,
       s.privatePrograms_expanded_le e q old data site edge port seeds position (fun i u => (charge i u).2) v⟩)
    (fun v => productAddress lev ((s.result e q).site v) = t)
  exact (Nat.add_le_add_left small 1).trans bounded

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReportInputs
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The fitted source tape and sparse inputs on a decoded preparation -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500

/-- At the inverse of the actual source equivalence the scanner on the
source rows chooses exactly the supplied tape. The fitted argument launcher
starts at this same native report return. -/
theorem PreparationFrame.sourceEquiv_report_cut (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    Nonempty (ReportArgumentCut v.reports (reports u) data.cursor data.description) := by
  intro full raw a checked data v
  let ctl := (((B raw).paths a).returns.mpr checked.property).some u
  have h := F.sourceEquiv_report_visits fixed S B agree q reports u
  exact ⟨data.observedCut ctl (agree.cells raw checked u) (reports u) v.reports
    (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2.1) h)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportCutBroadcast
section
/-! # The observed report tape after restoring the physical broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

/-- The report scanner and argument launcher of one specified joint return.
All native registers and RAM addresses are obtained by splitting that return. -/
def broadcastReportCutAt (u : Fin (R+1)) {l : ReportLayout} {cells : List (ReportCell l)}
    (rows : ReportAssignments cells) (cursor : ReportCursor) (description : ℕ)
    (full : Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c) : Prop :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  Nonempty (ReportArgumentCut v.reports rows cursor description)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source


local notation3 (prettyPrint := false) "broadcast(" x ")" => routeBroadcast ar owners (Subtype.val x)

set_option maxHeartbeats 350000
set_option maxRecDepth 7500

/-- Decoding the full broadcast preserves the chronological report return.
The sparse launcher on its output and the chosen source tape are fitted to
that same preparation memory. -/
theorem allBroadcastPreparedEquiv_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let B := builders c (honest q.val) raw
    let a : Matching ar owners (decodedBroadcast ar c.val) raw.val := ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    let checkedRows : Subtype B.pins := ⟨a,((source c (honest q.val)).pins raw a).mpr q.property⟩
    let data := B.localRows checkedRows u
    broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
      ((joint).symm ⟨q,reports⟩) := by
  intro c raw B a checkedRows data
  let observed := broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
  change observed ((joint).symm ⟨q,reports⟩)
  apply (congrArg observed (allBroadcastPreparedEquiv_restored G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports)).mpr
  have sourceCut := PreparationFrame.sourceEquiv_report_cut (G:=G) (L:=L (broadcast(q)).val) (ar:=ar) (decl:=decodedBroadcast ar (broadcast(q)).val)
    (header:=header (broadcast(q)).val) (pin:=pin) (pub:=pub (broadcast(q)).val) (mac:=mac (broadcast(q)).val) (reg:=reg (broadcast(q)).val) (mem:=mem (broadcast(q)).val)
    (id:=id) (owners:=owners) fixed S (frames (broadcast(q)) (honest q.val)) (builders (broadcast(q)) (honest q.val)) (source (broadcast(q)) (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  dsimp only at sourceCut
  dsimp only [observed,broadcastReportCutAt]
  dsimp only [data,checkedRows,a,B,raw,c] at sourceCut ⊢
  exact sourceCut

/-- Both the initial cursor and the source-description width can be retained
with the fitted inputs when the control frame will subsequently supply their
physical addresses. -/
theorem allBroadcastPreparedEquiv_exists_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v})
    (reports : S.actual q.val) (u : Fin (R+1)) :
    ∃ cur desc, broadcastReportCutAt ar id L header pub mac reg mem u (reports u) cur desc
      ((joint).symm ⟨q,reports⟩) :=
  ⟨_,_,allBroadcastPreparedEquiv_reportCut G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports u⟩


end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCellRoom
section
/-! # Merged physical address room from the expanded public-program budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round CellAddresses
open scoped Classical

variable {D : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (programs : Site.Programs N) (cell : N.Site → C) (c : C)

/-- The complete cell address range is bounded by the actual public descriptors and
private expanded work at that cell, including every canonical and staged wire. -/
theorem merged_program_capacity :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c ≤
      3*localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) := by
  apply stagedCapacity_le N cell c _ _ _ 2
  intro v
  let data := programs.bankFields
  let one := localRecords N true data.prior data.payload (fun u => u=v)
  have hw : (programs v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (programs v).program.work ≤ (programs v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (programs v).program.incoming ≤ one := (programs v).size.le.trans
    (wireCapacity_le N id v data.prior data.payload)
  exact (Nat.add_le_add hw hi).trans_eq (two_mul _).symm

/-- Word-fit corollary for the address frame on the selected final cell. -/
theorem merged_program_room {bound w : ℕ}
    (cap : localRecords N true programs.bankFields.prior programs.bankFields.payload (fun v => cell v=c) ≤ bound)
    (fit : 3*bound < 2^w) :
    guessedSize N cell c + siteSize N cell c (fun v => (programs v).program.size) + suppliedSize N cell c < 2^w :=
  (merged_program_capacity N programs cell c).trans_lt ((Nat.mul_le_mul_left 3 cap).trans_lt fit)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkInstalled
section
/-! # Exact width outputs for the installed lineage and its physical record budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork

open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B σ : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype σ] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (port : Fin k × P ↪ Fin np) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
  (n := n) (np := np) (w := w) e B σ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables port binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
local notation3 "layers" => OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.cuts e s q pdir.cables port binName
local notation3 "tape" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => (old z.1 z.2).program) layers

/-- The selected node computes both actual fields of the canonical
privatePrograms lineage in stable cut order. Word room follows from
the checked physical stage's resource factor and the incoming child
record caps. -/
theorem node_installed (room : ∀ a, s.matched a < 2^w) (x : σ → Bool)
    (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (attach : ∀ p, src.host (port p) = (pdir.dense.sites ((saved).attach p)).val)
    (width : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    Covers pdir.dense.sites (fun v => (next v).program.work) (column (node e seed src) false) x ∧
      Covers pdir.dense.sites (fun v => (next v).program.size) (column (node e seed src) true) x := by
  have same (v) : (next v).program = tape v := by rcases v with v | z <;> rfl
  have bound := s.privatePrograms_bankWithin e q old pdir.sites pdir.cables port binName position data cert true hT cap charge
  have hfit (v) : (tape v).size < 2^w := by
    rw [← same v]
    exact size_lt_of_bankWithin (s.result e q) next bound word v
  simpa only [same] using node_covers e s names q pdir seed src port position binName
    (fun i v => (old i v).program) layers room x site childOK hist ready attach width fits holes hfit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkTransport
section
/-! # Transporting the computed widths with a densely saved named state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Cover PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {V w : ℕ} {σ : Type*} [Fintype σ] {N : Type*}

/-- A second circuit reads the same named word when each corresponding bit
agrees on the actual assignment. Both live and unused row facts transfer. -/
theorem Covers.of_bits {τ : Type*} [Fintype τ] {name : N ↪ Fin V} {width : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {g : Frame τ (Fin V × Fin w)} {x : σ → Bool} {y : τ → Bool}
    (hf : Covers name width f x) (hg : ∀ i j, g.eval y (i,j) = f.eval x (i,j)) : Covers name width g y := by
  constructor
  · intro v; simpa only [hg] using hf.live v
  · intro i hi; simpa only [hg] using hf.hole i hi

/-- Equality of numerical widths survives a change of names between equal
site capacities. The returned field uses the actual integer row. -/
theorem Covers.resize {U : ℕ} (eq : U=V) (id : N ↪ Fin U) {amt : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {x : σ → Bool} (hf : Covers (id.trans (finCongr eq).toEmbedding) amt f x) :
    Covers id amt (f.select fun z => (Fin.cast eq z.1,z.2)) x := by
  subst V
  exact hf.of_bits (fun _ _ => by simp only [Frame.select_eval,Fin.cast_refl,id_eq])

variable {D lev E : ℕ} {K P : Type} {bits : P → ℕ} {p saved : PlacedPack D P bits K (Cube D) lev}
variable {fin fin' : Fintype P} (dir : Directory p V E) (names : Directory saved V E)
variable (eq : saved = p.dense dir.cables) (named : HEq names dir.dense)
variable (installed : @Site.Programs D P fin bits p.pack.layout) (f : Frame σ (Fin V × Fin w)) (x : σ → Bool)

include named in
/-- Keep the complete numerical width word, including zero holes, while
transporting the installed program through the actual second dense save. -/
theorem Covers.stored (measure : Site → ℕ)
    (h : Covers dir.sites (fun v => measure (installed v).program) f x) :
    Covers names.sites (fun v => measure ((carryPrivatePrograms p saved dir.cables eq (fin' := fin') installed v).program))
      f x := by
  subst saved
  cases eq_of_heq named
  exact h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
section
/-! # Genuine lineage readback on the assembled geometry and width kernel -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork

open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B Old : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype B] [Fintype Old] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (p : Ports np) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "sites" => siteCapacity e (k*V) n
local notation3 "nextPorts" => p.parallel k V
local notation3 "portRows" => Parallel.portRows k port
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables portRows binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (siteFit : siteCapacity e (k*V) n ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom

include geom in
/-- Both true program fields appear at their actual saved site, and the
geometry is exactly the preceding physical pass. Static external pointer
provenance is propagated from the child rectangles. -/
theorem joint_image (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z : Inputs B sites E w w => geom.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z : SavedPins B sites E w => (f).eval x (.inl (.inl z))) = fun z => geom.eval prior (.inl z : SavedPins B sites E w ⊕ Unit)) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  let src := jointFields (k := k) (V := V) (w := w) (Old := Old) (A := Seeds) (B := B) (E := E) e (nextPorts).host (nextPorts).width siteFit
  let full : WidthInput Old Seeds k V e.count w ⊕ (SavedPins B sites E w ⊕ Unit) → Bool := Sum.elim x ((shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x)
  have hg : (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x = geom.eval prior := by
    funext z
    simp only [shape,Frame.subst_eval]
    congr 1
    funext t
    rcases t with t | t <;> simp only [Frame.initial_eval,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq]
  have selected (i j) : full (src.child (i,j)) = y i (.inr (j.1,true,j.2)) := rfl
  have oldRead (i) : Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) full :=
    (input i).of_bits (fun _ _ => by simp only [Frame.initial_eval,assignedColumn,selected])
  have ep : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (full ∘ src.saved) := by
    have eq : full ∘ src.saved = fun z => geom.eval prior (.inl (.inr (.inr z))) := by
      funext z
      exact congrFun hg (.inl (.inr (.inr z)))
    rwa [eq]
  have hp := Ports.sewn e s q names seed pdir p port site ports holes
  have hz := node_installed e s q old names pdir seed portRows binName position src room full site oldRead rfl ep
    hp.attach hp.size (fun i => width (finProdFinEquiv.symm i).2) hp.hole data hT cert cap charge word
  constructor
  · funext z
    have h := Retained.joint_geometry (Frame.initial id) (shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom) (node e seed src) x z
    have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
    rw [hx,hg] at h
    exact h
  · intro b
    have he (i j) : (assignedColumn b).eval ((f).eval x ∘ Sum.inl) (i,j) =
        (column (node e seed src) b).eval full (i,j) := by
      simp only [assignedColumn,Frame.initial_eval,Function.comp_apply,column,Frame.select_eval]
      exact jointNode_words (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom x i b j
    cases b
    · exact hz.1.of_bits (he · ·)
    · exact hz.2.of_bits (he · ·)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0109p0
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame
section
/-! # Compiling the subdivision's two width columns for a whole tuple of children -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

/-- Alias each original full extent, and introduce the shared zero for the inserted and
reserved sites. Transport the result to the stage's scheduled site rectangle. -/
noncomputable def workTable : Frame (σ ⊕ Bool) (Fin V × Fin w) :=
  (subdivision extra (Frame.initial (Sum.inl ∘ previous))).select fun z => (Fin.cast hv z.1,z.2)

abbrev fields := TerminalCells.endpointFields fit endpoint p.host p.width

/-- One physical child's work and full extent. The width adder takes its incidence
area from the actual newly subdivided endpoint directory. -/
noncomputable def cell : Frame σ (Fin V × Bool × Fin w) :=
  (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose.subst (constants σ)

/-- Complete row cost, including the virtual endpoint sort and the row additions. -/
noncomputable def charge (V E n w : ℕ) :=
  6 + gateBound V E n V w w w + labelBound V E n w w +
    Fintype.card (View V E n V)*w*(60*w+16) + V*3*(100*(w+1)^2)

theorem cell_size : (cell extra hv previous endpoint p fit).size ≤ charge V E n w := by
  have hwork := subdivision_size extra (Frame.initial (Sum.inl ∘ previous : _ → σ ⊕ Bool))
  have hs := (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose_spec.1
  have hg := Views.frame_size (fields endpoint p fit)
  have hc := constants_size σ
  simp only [Frame.initial_size,zero_add] at hwork
  have h₀ : (workTable extra hv previous).size ≤ 1 := hwork
  simp only [cell,Frame.subst_size,charge]
  exact (Nat.add_le_add hc hs).trans (by omega)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

/-- Reading the two generated rows at a named site gives the work or the full extent of
the actual installed program. Both words vanish on every vacant row. -/
theorem cell_covers
    (raw : Covers sites (fun v => (programs v).program.work) (workTable extra hv previous) ((constants σ).eval x))
    (ready : Represents N sites edges dummy (x ∘ endpoint)) (portOK : p.Reads N sites ports)
    (width : ∀ r, p.width r < 2^w) (room : ∀ v, (programs v).program.size < 2^w) (b : Bool) :
    Covers sites (fun v => if b then (programs v).program.size else (programs v).program.work)
      (column (cell extra hv previous endpoint p fit) b) x := by
  let fld := fields endpoint p fit
  let wrk := workTable extra hv previous
  let y := (constants σ).eval x
  have rep := TerminalCells.named_endpoints fit endpoint p.host p.width N sites edges dummy ports x ready
    portOK.attach portOK.size width portOK.hole
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have res := directory_covers fld wrk N sites edges ports rep (fun v => (programs v).program)
    (fun v => (programs v).size) raw room (exists_directory fld wrk).choose (hw y) (he y)
  cases b
  · exact res.1.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])
  · exact res.2.of_bits (fun _ _ => by simp only [cell,column,Frame.select_eval,Frame.subst_eval,fld,wrk])

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]
local notation3 "old" => WithWidths Old s.sites w
local notation3 "geo" => SavedPins B V E w
local notation3 "allPins" => (Fin k × old) ⊕ (Fin k × geo)

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

/-- Read only the old extent of this child. Its geometric inputs are handled by the
common pass over the whole tuple. -/
def prevPin (i : Fin k) (z : Fin s.sites × Fin w) : allPins :=
  .inl (i,.inr (z.1,true,z.2))

/-- Newly computed cable pointer/width fields, selected from this child's geometric rows. -/
def endPin (i : Fin k) (z : Inputs B V E w w) : allPins := .inr (i,.inr (.inr z))

noncomputable abbrev shapePass : Frame (Fin k × old) (Fin k × geo) :=
  g.subst (Frame.initial fun z => (z.1,.inl z.2))

noncomputable abbrev children := fun i : Fin k => cell extra hv
  (prevPin (Old := Old) (B := B) (V := V) (E := E) i)
  (endPin (s := s) (Old := Old) i) p fit

/-- Evaluate the geometric subdivision just once, then compute both widths independently
on the endpoint table of each physical child. -/
noncomputable def batch : Frame (Fin k × WithWidths Old s.sites w)
    (Fin k × WithWidths (SavedPins B V E w) V w) :=
  let f := (exists_parallelFrames (children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit)).choose
  (f.withInput.select (fun z => match z.2 with
    | .inl j => .inl (.inr (z.1,j))
    | .inr a => .inr ⟨z.1,a⟩)).subst (shapePass g).withInput

theorem batch_size : (batch extra hv p fit g).size ≤ g.size + 1 + k*charge V E n w := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  have h := (exists_parallelFrames f).choose_spec.1
  have each (i : Fin k) : (f i).size ≤ charge V E n w := cell_size ..
  have total : ∑ i, (f i).size ≤ k*charge V E n w := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  change ((exists_parallelFrames f).choose.withInput.select _ |>.subst (shapePass g).withInput).size ≤ _
  simp only [shapePass,Frame.subst_size,Frame.withInput_size,Frame.select_size,Frame.initial_size,zero_add]
  omega

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

/-- The geometric assignment of each child in the augmented pre-frame. -/
theorem batch_geo (i : Fin k) (j : geo) : (batch extra hv p fit g).eval x' (i,.inl j) =
    g.eval (fun z => x' (z.1,.inl z.2)) (i,j) := by
  have eq : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  simp [batch,shapePass,Frame.subst_eval,eq]

/-- Each width pin belongs to the child whose incidence pass was evaluated on these
exact geometric outputs. -/
theorem batch_width (i : Fin k) (b : Bool) (r : Fin V) (j : Fin w) :
    (batch extra hv p fit g).eval x' (i,.inr (r,b,j)) =
      (cell extra hv (prevPin i) (endPin i) p fit).eval
        (Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))) (r,b,j) := by
  let f := children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit
  let full := Sum.elim x' (g.eval (fun z => x' (z.1,.inl z.2)))
  have geom : (Frame.initial (fun z : Fin k × Old => (z.1,Sum.inl z.2))).eval x' =
      fun z => x' (z.1,.inl z.2) := by funext z; exact Frame.initial_eval ..
  have eq : (shapePass g).withInput.eval x' = full := by
    funext z
    cases z with
    | inl z => simp [full]
    | inr z => simp [full,shapePass,Frame.subst_eval,geom]
  have h := (exists_parallelFrames f).choose_spec.2 full i (r,b,j)
  simpa only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,eq] using h

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPrepCost
section
/-! # Sparse gate cost of the subdivision's inherited width columns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing CellAddressCircuit CellAddressViews PackedHistogram

open scoped Classical

/-- The two width fields add a linear number of word operations in the sparse site, cable
and port rectangle. The sorter and row additions cost at most a cubic in the word budget. -/
theorem charge_cubic {V E n w R W : ℕ} (rows : 1+CellAddressCircuit.count V E n V ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    charge V E n w ≤ 4000*R*(W+1)^3 := by
  let unit := R*(W+1)^3
  have ar : 1+((E+V)+(V+V))+(((E+E)+n)+V) ≤ R := by
    simpa only [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0<R := by omega
  have hu : 0<unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans depth
  have label : labelBound V E n w w ≤ 1000*unit := by
    have lrows : V+(E+E+n) ≤ R := by omega
    unfold labelBound
    exact (Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded lrows hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.lookup_poly width width (logBound _ lrows))).trans
      (by dsimp [unit]; ring_nf; rfl)
  have cap : CellAddressCircuit.count V E n V ≤ R := by omega
  have sort := Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded cap hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.sort_poly width width (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at sort
  have gate : gateBound V E n V w w w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*w+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show E+E+n+(V+3*V) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  have square : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have addition := Nat.mul_le_mul (by omega : V ≤ R) (Nat.mul_le_mul_left 300 square)
  rw [show R*(300*(W+1)^3) = 300*unit by dsimp [unit]; ring] at addition
  simp only [charge,View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (E+E+n+(V+3*V)) w,show V*3*(100*(w+1)^2) = V*(300*(w+1)^2) by ring,
    Nat.mul_assoc 4000 R,←show unit = R*(W+1)^3 from rfl]
  omega

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0109p1
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrep
section
/-! # Initial work and extent from the grouped seed's emitted endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Crossing CellAddressCircuit CellAddressViews BottomRepeat BottomReports
open Shortening.PublicEndpoints PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

abbrev fields := TerminalCells.endpointFields fits read ports.host ports.width
noncomputable abbrev work := (exists_extent (fields read ports fits)
  (bottomPad occupied w (copies*(fine+report)))).choose
noncomputable abbrev widths := (exists_directory (fields read ports fits)
  (work read ports fits occupied copies fine report)).choose

/-- Run the shared geometric seed once, compute the private work slab, and add the current
incidences to obtain the full extent. The original geometric pins are retained in the output. -/
noncomputable def frame : Frame σ (WithWidths Geo V w) :=
  (((widths read ports fits occupied copies fine report).subst (constants Geo)).withInput).subst geom

/-- Cost of both incidence passes and word additions, in addition to the shared seed initializer. -/
theorem frame_size : (frame geom read ports fits occupied copies fine report).size ≤
    geom.size + 2*Prep.charge V E n w := by
  have hs := (exists_directory (fields read ports fits) (work read ports fits occupied copies fine report)).choose_spec.1
  have hw := (exists_extent (fields read ports fits) (bottomPad occupied w (copies*(fine+report)))).choose_spec.1
  have hp := bottomPad_size (σ := Geo ⊕ Bool) (w := w) occupied (copies*(fine+report))
  have he := Views.frame_size (fields read ports fits)
  have hc := constants_size Geo
  change (widths read ports fits occupied copies fine report).size ≤ _ at hs
  change (work read ports fits occupied copies fine report).size ≤ _ at hw
  simp only [frame,Frame.subst_size,Frame.withInput_size,Prep.charge]
  omega

/-- All unaugmented words come from the same original seed initializer. -/
theorem frame_geometry (x : σ → Bool) :
    (frame geom read ports fits occupied copies fine report).eval x ∘ Sum.inl = geom.eval x := by
  funext j
  simp [frame]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

/-- At each occupied row the two actual gate words are the size fields of the executable
repeated box with its own private factors. Both columns evaluate to zero in every hole. -/
theorem frame_covers (x : σ → Bool)
    (ready : Represents (wide N copies) site edge dummy (geom.eval x ∘ read))
    (header : ports.Reads (wide N copies) site port) (width : ∀ j, ports.width j < 2^w)
    (mask : ∀ j, occupied j = true ↔ j ∈ Set.range site)
    (room : ∀ v, (birth v).size < 2^w) (b : Bool) :
    Covers site (fun v => if b then (birth v).size else (birth v).work) (assignedColumn b)
      ((frame geom read ports fits occupied copies fine report).eval x) := by
  let x₀ := geom.eval x
  let y := (constants Geo).eval x₀
  let fld := fields read ports fits
  let wrk := work read ports fits occupied copies fine report
  let both := widths read ports fits occupied copies fine report
  have rep := TerminalCells.named_endpoints fits read ports.host ports.width (wide N copies) site edge dummy port x₀
    ready header.attach header.size width header.hole
  have wr := bottom_covers N occupied fld site edge port copies fine report y rep mask boxes
    (fun v => (Nat.le_add_right _ _).trans_lt (room v))
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have h := directory_covers fld wrk (wide N copies) site edge port rep (fun v => birth v)
    (fun _ => rfl) wr room both (hw y) (he y)
  have ev (c : Bool) (i : Fin V) (j : Fin w) :
      (assignedColumn c).eval ((frame geom read ports fits occupied copies fine report).eval x) (i,j) =
        (column both c).eval y (i,j) := by
    simp [assignedColumn,frame,column,both,y,x₀]
  cases b
  · exact h.1.of_bits (ev false)
  · exact h.2.of_bits (ev true)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSewnStage
section
/-! # Recomputing the site extent after sewing and grouping the external ports

The previous terminal site's complete extent becomes the new private prefix.
The grouped layout supplies the new incident cable and port area. The gates
below share the previous assignment and scan the updated sparse endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 900000

variable {s m n C d k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C d k w σ) (source : Frame τ σ)

noncomputable abbrev oldExtent := Frame.initial fun z : Fin s × Fin w => F.auxWidth z.1 z.2

/-- The stored old extent and the live singleton incidence sum of the newly
sewn network feed a binary adder at each sparse site row. -/
noncomputable def sewnExtent : Frame τ (Fin s × Fin w) :=
  (exists_extent F (oldExtent F)).choose.subst source

/-- One pass through the source plus the actual sparse scan and the word additions. -/
theorem sewnExtent_size : (sewnExtent F source).size ≤
    source.size+(Views.frame F).size+1+s*3*(100*(w+1)^2) := by
  let ext := (exists_extent F (oldExtent F)).choose
  have bound : ext.size ≤ (oldExtent F).size+(Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    (exists_extent F (oldExtent F)).choose_spec.1
  have small : ext.size ≤ (Views.frame F).size+1+s*3*(100*(w+1)^2) :=
    bound.trans_eq (by rw [show (oldExtent F).size=0 from rfl,Nat.zero_add])
  exact (Frame.subst_size ext source).le.trans ((Nat.add_le_add_left small source.size).trans_eq (by ac_rfl))

/-- At the processor's common word width this extra pass is sparse-linear
with a cubic word-arithmetic overhead. -/
theorem sewnExtent_cubic (F : Fields s m n C w k w σ) {R W : ℕ} (rows : 1+count s m n s ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (sewnExtent F source).size ≤ source.size+4000*R*(W+1)^3 := by
  have size := sewnExtent_size F source
  have view := Views.frame_size F
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  omega

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (cell : N.Site → Fin C) (state : N.Site → Site)
variable (runs : N.Site → List SewnField.Interval) (x : τ → Bool)

/-- The original saved word at each site and the true post-sewing pointers
suffice for the extent of the adapted site program. Vacant rows stay zero. -/
theorem sewnExtent_covers (rep : Represents N cell (fun v => (state v).size) siteID edgeID portID F (source.eval x))
    (room : ∀ v, (state v).size + incoming N v < 2^w) :
    Covers siteID (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size) (sewnExtent F source) x := by
  let adapt := fun v => SewnField.stage (state v) (incoming N v) (runs v)
  have previous : Covers siteID (fun v => (adapt v).work) (oldExtent F) (source.eval x) := by
    constructor
    · intro v
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def,SewnField.stage,adapt] using rep.stage v
    · intro i hi
      simpa only [oldExtent,Frame.initial_eval,Function.comp_def] using rep.stageHole i hi
  have read := extent_covers N F siteID edgeID portID (oldExtent F) (Views.EndpointData.of_rep N F siteID edgeID portID rep)
    adapt (fun _ => rfl) previous room (exists_extent F (oldExtent F)).choose ((exists_extent F (oldExtent F)).choose_spec.2 _)
  constructor
  · intro v; simpa only [sewnExtent,Frame.subst_eval] using read.live v
  · intro i hi; simpa only [sewnExtent,Frame.subst_eval] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalStagedFields
section
/-! # The physical private-program staging widths on the sewn network

The exterior sewing stage replaces every surviving site's incident ports.
Its private prefix is the retained program's complete former extent. The
new extent adds the true current cable and external-port lanes. The joined
source evaluates the old geometry once and forwards the newly scanned sizes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- Current public fields, the final private staging extent per site, and the
original shared Boolean constants of the terminal geometry. -/
abbrev StagedWires (σ : Type) (s w : ℕ) := (σ ⊕ (Fin s × Fin w)) ⊕ Bool

def oldWire : σ ⊕ Bool → StagedWires σ s w := Sum.map Sum.inl id

/-- One evaluation of the sewn routing source followed by the shared
per-site incidence scan. The constant wires remain available for controls. -/
noncomputable def stagedSource : Frame Γ (StagedWires σ s w) :=
  (((sewnExtent F (Frame.initial (id : σ ⊕ Bool → _))).withInput).select
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))).subst src

theorem staged_old (x : Γ → Bool) (z : σ ⊕ Bool) :
    (stagedSource F src).eval x (oldWire z) = src.eval x z := by
  cases z <;> simp [oldWire,stagedSource]

/-- The staged field bus forwards both original constant inputs verbatim. -/
theorem staged_constant (x : Γ → Bool) (b : Bool) :
    (stagedSource F src).eval x (.inr b) = src.eval x (.inr b) := staged_old F src x (.inr b)

/-- The scanned extent word is the one read from the original native
branch's shared source assignment. -/
theorem staged_word (x : Γ → Bool) (i : Fin s) (j : Fin w) :
    (stagedSource F src).eval x (.inl (.inr (i,j))) = (sewnExtent F src).eval x (i,j) := by
  have eq : (Frame.initial (id : σ ⊕ Bool → _)).eval (src.eval x) = src.eval x := funext fun _ => Frame.initial_eval ..
  simp [stagedSource,sewnExtent,Frame.subst_eval,eq]

/-- Only the staging column is changed. All remaining columns refer to the
real previous fields, including the updated exterior edges and attachments. -/
def stagedFields : Fields s m n C d k w (StagedWires σ s w) where
  sites := F.sites
  cells := F.cells
  owner i := oldWire ∘ F.owner i
  ptr e := oldWire ∘ F.ptr e
  edgeWidth i := oldWire ∘ F.edgeWidth i
  auxWidth i j := .inl (.inr (i,j))
  portWidth i := oldWire ∘ F.portWidth i

/-- The real scanned source costs one use of the terminal source plus one
near-linear pass on the current sparse sewn rows. -/
theorem staged_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n s ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+4000*R*(W+1)^3 := by
  have charge := sewnExtent_cubic (source := Frame.initial (id : σ ⊕ Bool → _)) F rows width depth
  simpa only [Frame.initial_size,zero_add,stagedSource,Frame.subst_size,Frame.select_size,Frame.withInput_size] using
    (Nat.add_le_add_left charge src.size)

/-- The complete signed/field packet estimator can charge this scan to
the same fixed routing-row count, even if there are more sites than cells. -/
theorem staged_routing_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n C ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+432000*R*(W+1)^3 := by
  have range : 1+count s m n s ≤ 4*R := by unfold count at *; omega
  have bound : R ≤ 2^W := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) depth)
  have enlarged : 4*R ≤ 2^(W+2) := by rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm (2^W) 4]; exact Nat.mul_le_mul_left 4 bound
  have log := (Nat.clog_mono_right 2 enlarged).trans (by rw [Nat.clog_pow _ _ (by decide : 1<2)])
  have work := staged_cost (src:=src) F range (width.trans (Nat.le_add_right W 2)) log
  have p : ((W+2)+1)^3 ≤ (3*(W+1))^3 := Nat.pow_le_pow_left (by omega) 3
  apply work.trans (Nat.add_le_add_left _ _)
  calc
    4000*(4*R)*((W+2)+1)^3 ≤ 4000*(4*R)*(3*(W+1))^3 := Nat.mul_le_mul_left _ p
    _ = 432000*R*(W+1)^3 := by ring

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

/-- Every final slot, occupied or vacant, represents the actual adapted
private program on this sewn physical network. -/
theorem staged_represents (rep : CellAddressPhysical.Represents N cell (fun v => (state v).size) site edge port F (src.eval x))
    (room : ∀ v, (state v).size+incoming N v < 2^w) :
    CellAddressPhysical.Represents N cell (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size)
      site edge port (stagedFields F) ((stagedSource F src).eval x) := by
  have extent := sewnExtent_covers F src N site edge port cell state runs x rep room
  constructor
  all_goals simp only [stagedFields,Function.comp_def,staged_old,staged_word]
  exacts [rep.owner,rep.src,rep.dst,rep.attach,rep.edge,extent.live,rep.port,rep.edgeHole,extent.hole,rep.portHole]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section
/-! # One shared physical subdivision pass for an entire tuple of saved tapes

The batched width frame publishes the real new endpoint columns. Each
child reads its old widths and tape directly from its own source rectangle
and appends the records compiled from these returned hop fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
local notation3 "newS" => (s.subdivide extra).sites
local notation3 "newE" => (s.subdivide extra).edges
local notation3 "X" => Fin k × T.Output Old s.sites w w
local notation3 "Y" => WithWidths (SavedPins B newS newE w) newS w
local notation3 "J" => (Fin k × T.Output Old s.sites w w) ⊕ (Fin k × WithWidths (SavedPins B newS newE w) newS w)
variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

def oldRead (i : Fin k) (a : Inputs A s.sites s.edges w w) : J := .inl (i,.inl (.inl (prior a)))
def newRead (i : Fin k) (a : Inputs B newS newE w w) : J := .inr (i,.inl (.inr (.inr a)))

/-- Old site/cable endpoints in this child's own physical source. -/
def oldFields (i : Fin k) : CellAddressCircuit.Fields s.sites s.edges np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields ((Nat.le_add_right s.sites _).trans fit)
  (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width

/-- The new hop and port directory read from this child's width-bearing geometry result. -/
def newFields (i : Fin k) : CellAddressCircuit.Fields newS newE np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields fit
  (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i) ports.host ports.width

/-- Both old per-site numerical fields, before updating the work and complete extent. -/
def siteWord (i : Fin k) (b : Bool) (r : Fin s.sites) (j : Fin w) : J ⊕ Bool :=
  .inl (.inl (i,.inl (.inr (r,b,j))))

/-- An actual successor hop's occupancy in the computed child directory. -/
def hopPresent (i : Fin k) (r : Fin newE) : J ⊕ Bool := .inl (.inr (i,.inl (.inl r)))

/-- The previous chronology at one physical child, forwarded directly from its source slots. -/
noncomputable def earlier (i : Fin k) : Frame (J ⊕ Bool) (Pins T.Rows T.Payload w) :=
  Frame.initial fun r => .inl (.inl (i,.inr r))

local notation3 "F0" => oldFields (B := B) T prior ports fit
local notation3 "F1" => newFields (B := B) (Old := Old) T ports fit
local notation3 "words" => siteWord (B := B) (Old := Old) (extra := extra) T
local notation3 "present" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 "Out" => T.append (Format.subdivision s.edges np extra w)

/-- All frozen records at one child in their actual chronological order. -/
noncomputable def leaf (i : Fin k) : Frame (J ⊕ Bool) (Pins (Out).Rows (Out).Payload w) :=
  Gates.completeTape (F0 i) (F1 i) (words i false) (words i true) (present i) (initial i)

/-- Raw budget of this genuine copy's whole record tape, including all earlier owner queries. -/
noncomputable def leafCharge (i : Fin k) : ℕ :=
  lookupCost s.sites (Fintype.card T.Rows) w w +
    ((Gates.inputs (F0 i) (F1 i) (words i false) (words i true) (present i)).size+1+
      Fintype.card (Gates.Row s.edges np extra)*(4500*(w+1)^2))

theorem leaf_size (i : Fin k) : (leaf (B := B) T prior ports fit i).size ≤ leafCharge (B := B) T prior ports fit i := by
  have h := Gates.completeTape_size (s := s) (extra := extra) (F0 i) (F1 i)
    (words i false) (words i true) (present i) (initial i)
  simp only [earlier,Frame.initial_size,Nat.zero_add] at h
  exact h.trans_le (Nat.add_le_add (rekey_size ..) (Gates.frozen_size ..))

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

/-- Shared raw pins and computed endpoint fields, with one pair of constants for all children. -/
noncomputable def joint : Frame X (J ⊕ Bool) :=
  (constants J).subst ((pre.subst (Frame.initial fun z : Fin k × WithWidths Old s.sites w => ((z.1,Sum.inl z.2) : X))).withInput)

noncomputable def copies := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose

/-- One width-bearing geometry pass followed by all real children, with the calculated new
geometry and complete tape joined by output wiring. -/
noncomputable def batch : Frame X (Fin k × (Y ⊕ Pins (Out).Rows (Out).Payload w)) :=
  let f := copies (k := k) (B := B) T prior ports fit
  (f.withInput.select (fun z => match z.2 with
    | .inl g => .inl (.inl (.inr (z.1,g)))
    | .inr r => .inr ⟨z.1,r⟩)).subst (joint T pre)

/-- The gate list charges the shared width-bearing pass once, and each original child once. -/
theorem batch_size : (batch T prior ports fit pre).size ≤ pre.size + 3 +
    ∑ i : Fin k, leafCharge (B := B) T prior ports fit i := by
  have hj : (joint T pre).size ≤ pre.size + 2 := by
    simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.initial_size,Nat.zero_add]
    exact Nat.add_le_add_left (constants_size _) _
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin k) _ => leaf_size (B := B) T prior ports fit i)
  have hf := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.1
  simp only [batch,Frame.subst_size,Frame.select_size,Frame.withInput_size,copies]
  omega

variable (x : Fin k × T.Output Old s.sites w w → Bool)

/-- The shared prepared geometry and widths are exactly those computed by the original pre-frame. -/
theorem batch_geo (i : Fin k) (j : Y) :
    (batch T prior ports fit pre).eval x (i,.inl j) = pre.eval (fun z => x (z.1,.inl z.2)) (i,j) := by
  have sel : (Frame.initial (fun z : Fin k × WithWidths Old s.sites w => (z.1,Sum.inl z.2))).eval x =
      fun z => x (z.1,.inl z.2) := funext (Frame.initial_eval _ _)
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inl,joint,constants_eval,Sum.elim_inl,
    Frame.withInput_eval_inr,sel]

/-- Each frozen record bit is read from this very child's previous tape and new endpoint computation. -/
theorem batch_tape (i : Fin k) (j : Pins (Out).Rows (Out).Payload w) :
    (batch T prior ports fit pre).eval x (i,.inr j) =
      (leaf (B := B) T prior ports fit i).eval ((joint T pre).eval x) j := by
  simp only [batch,Frame.subst_eval,Frame.select_eval,Frame.withInput_eval_inr,copies]
  exact (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose_spec.2 _ i j

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepFreshCost
section
/-! # Gate count for freshly frozen subdivision records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints PackedHistoryCircuit WorkWords
open CellAddressCircuit Subdivision VPVNP.VerifierNetwork ParseBatchSort


variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
    (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np)
    (fit : (s.subdivide extra).sites ≤ 2^w)

private theorem dimensions (s m np extra : ℕ) :
    let R := 8*(extra+1)*(s+m+np+1)
    1+CellAddressCircuit.count s m np s ≤ R ∧
      1+CellAddressCircuit.count (s+extra*m) ((extra+1)*m) np (s+extra*m) ≤ R ∧
      s+(m+m+np)+1 ≤ R ∧ Fintype.card (Gates.Row m np extra) ≤ R := by
  simp only [Gates.Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,CellAddressCircuit.count]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor
  · nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]
  constructor <;> nlinarith only [Nat.zero_le (extra*s),Nat.zero_le (extra*m),Nat.zero_le (extra*np),Nat.zero_le extra]

set_option maxHeartbeats 1500000 in
/-- The two site-address scans, both prefix lookups and every newly frozen
record cost a cubic word factor per allocated site, cable or port. The old
owner-key queries retain their separate charge. -/
theorem leafCharge_cubic (i : Fin k) (W : ℕ) (hw : w ≤ W)
    (hlog : Nat.clog 2 (8*(extra+1)*(s.sites+s.edges+np+1)) ≤ W) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*(W+1)^3 := by
  let R := 8*(extra+1)*(s.sites+s.edges+np+1)
  let unit := R*(W+1)^3
  let old := oldFields (B := B) T prior ports fit i
  let new := newFields (B := B) (Old := Old) T ports fit i
  let col := siteWord (s := s) (w := w) (B := B) (Old := Old) (extra := extra) T i
  let present := hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i
  obtain ⟨rows₀,rows₁,prefixRows,rows⟩ := dimensions s.sites s.edges np extra
  have oldSize : (Views.frame old).size ≤ 3200*unit := (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic old rows₀ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have newSize : (Views.frame new).size ≤ 3200*unit := (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic new rows₁ ⟨hw,hw,hlog⟩).trans_eq (by ring)
  have prefixes (b : Bool) : (Layer.prefixFrame old (col b)).size ≤ 1000*unit := by
    have log := (Nat.clog_mono_right 2 ((Nat.le_succ _).trans prefixRows)).trans hlog
    exact (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.prefix_size old (col b)).trans ((lookupCost_cubic s.sites (s.edges+s.edges+np) w w W log hw hw).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 prefixRows)).trans_eq (by ring)))
  let Q := Fintype.card (Gates.Row s.edges np extra)
  have command : Q*(1+w+6*w)*(30*(w+w)+18) ≤ 500*unit := by
    rw [Nat.mul_assoc]
    have factor : (1+w+6*w)*(30*(w+w)+18) ≤ 500*(W+1)^3 := by
      calc _ ≤ (1+W+6*W)*(30*(W+W)+18) := by gcongr
           _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
    exact (Nat.mul_le_mul rows factor).trans_eq (by ring)
  have emission : Q*(4500*(w+1)^2) ≤ 4500*unit := by
    have factor : (w+1)^2 ≤ (W+1)^3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
    exact (Nat.mul_le_mul rows (Nat.mul_le_mul_left 4500 factor)).trans_eq (by ring)
  have scan := Gates.inputs_size old new (col false) (col true) present
  change (Gates.inputs old new (col false) (col true) present).size ≤
    (Views.frame old).size + ((Views.frame new).size +
      ((Layer.prefixFrame old (col false)).size + (Layer.prefixFrame old (col true)).size)) +
    Q*(1+w+6*w)*(30*(w+w)+18) at scan
  have p₀ := prefixes false
  have p₁ := prefixes true
  have pos : 0 < unit := by dsimp [unit,R]; positivity
  unfold leafCharge
  apply Nat.add_le_add_left
  change (Gates.inputs old new (col false) (col true) present).size + 1 + Q*(4500*(w+1)^2) ≤ 15000*R*(W+1)^3
  rw [Nat.mul_assoc 15000 R]
  change _ ≤ 15000*unit
  have sum := Nat.add_le_add (Nat.add_le_add oldSize (Nat.add_le_add newSize (Nat.add_le_add p₀ p₁))) command
  refine (Nat.add_le_add (Nat.add_le_add_right (scan.trans sum) 1) emission).trans ?_
  omega

/-- Closed near-linear bound at the true subdivision widths. Its sorting
depth depends logarithmically on the incoming rectangle and the hop count. -/
theorem leafCharge_polynomial (i : Fin k) :
    leafCharge (B := B) T prior ports fit i ≤
      lookupCost s.sites (Fintype.card T.Rows) w w + 15000*(8*(extra+1)*(s.sites+s.edges+np+1))*
        (w + Nat.clog 2 (s.sites+2*s.edges+np+2) + Nat.clog 2 (8*(extra+1)) + 1)^3 := by
  apply leafCharge_cubic T prior ports fit i _ (by omega)
  have base : s.sites+s.edges+np+1 ≤ s.sites+2*s.edges+np+2 := by omega
  apply Nat.clog_le_of_le_pow
  rw [pow_add,pow_add]
  have a := Nat.le_pow_clog (by decide : 1<2) (8*(extra+1))
  have b := base.trans (Nat.le_pow_clog (by decide : 1<2) (s.sites+2*s.edges+np+2))
  exact (Nat.mul_le_mul a b).trans (by
    rw [Nat.mul_comm (2^Nat.clog 2 (8*(extra+1))) _]
    gcongr
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) w))

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSchedule
section
/-! # The work kernel on the scheduled successor rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
variable (e : PaidIdentity K D m) {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
variable (seed : A ↪ Fin n) (p : Ports np) (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Compile the literal selected stage on its prescribed source-path
rectangle, retaining both site-width words in its output. -/
noncomputable def jointAt : Frame (WidthInput Old A k V e.count w) (WithWidths (SavedPins B V' E w) V' w ⊕ Unit) := by
  subst V'
  exact jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (p.parallel k V).host (p.parallel k V).width fit geom

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)
local notation3 "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 "next" => s.privatePrograms e q old pdir.sites pdir.cables (Parallel.portRows k port) binName position
local notation3 "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointAt (k := k) (V := V) (V' := V') (w := w) (E := E) (B := B) (Old := Old) e code p eq fit kernel

/-- The actual branch in the scheduler's rectangle has the evaluated
geometry and exact numeric fields of its complete installed programs. -/
theorem jointAt_image (site : pdir.sites.trans (finCongr eq).toEmbedding = siteRows e s.input (parallelName names) code)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z => kernel.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z => (f).eval x (.inl (.inl z))) = kernel.eval prior ∘ Sum.inl) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  subst V'
  exact joint_image e s q old names pdir code p port binName position fit kernel y room site input ready ports width holes
    data hT cert cap charge word

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkNodeCost
section
/-! # Gate charge of one work-augmented crossing node in its actual sparse rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows CellAddressCircuit VPVNP.VerifierNetwork

open scoped Classical

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)
local notation "N" => siteCapacity e (k*V) n

/-- A sparse incidence scan plus one fixed arithmetic template per physical seed. -/
theorem node_cubic {R W : ℕ} (rows : 1+count N E np N ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (node e seed a).size ≤ (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  let term := 2*e.count+1+birthNodes e
  let unit := R*(W+1)^3
  have hr : 0<R := by omega
  have pos : 0<unit := Nat.mul_pos hr (by positivity)
  have sq : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤3))
  have birth : Fintype.card A*term*(100*(w+1)^2) ≤ 100*term*unit :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right term seeds) (Nat.mul_le_mul_left 100 sq)).trans_eq
      (by dsimp only [unit]; ring)
  have shape := Views.frame_size (physical e a)
  have hs := node_size e seed a
  have cost := Prep.charge_cubic rows width depth
  unfold Prep.charge at cost
  change _ ≤ 4000*R*(W+1)^3 at cost
  change (node e seed a).size ≤ 7+Fintype.card A*term*(100*(w+1)^2)+_+_ at hs
  change (node e seed a).size ≤ (4100+100*term)*R*(W+1)^3
  rw [show (4100+100*term)*R*(W+1)^3 = 4100*unit+100*term*unit by dsimp only [unit]; ring]
  rw [show 4000*R*(W+1)^3 = 4000*unit by dsimp only [unit]; ring] at cost
  omega

variable {Old : Type} [Fintype Old] [Fintype B] (p : Ports np) (rect : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Cost of the common geometry and width frame on the scheduled successor rectangle. -/
theorem jointAt_cubic {R W : ℕ} (rows : 1+count V' E (k*np) V' ≤ R) (seeds : Fintype.card A ≤ R)
    (width : w ≤ W) (depth : Nat.clog 2 R ≤ W) :
    (jointAt (k := k) (V := V) (E := E) (w := w) (Old := Old) (B := B) e seed p rect fit geom).size ≤ geom.size + (4100+100*(2*e.count+1+birthNodes e))*R*(W+1)^3 := by
  subst V'
  rw [jointAt,jointNode_size]
  exact Nat.add_le_add_left (node_cubic e seed _ rows seeds width depth) _

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSave
section
/-! # Private bank budget and static port headers at the second dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E np : ℕ} {P K : Type} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) lev)
variable (dir : Directory p V E) (names : Directory saved V E) (eq : saved = p.dense dir.cables)

include eq in
/-- Each represented static exterior port still has the same numeric row
and width on the actual saved named state. -/
theorem Ports.Reads.stored (ports : Ports np) (port : P ↪ Fin np) (hn : HEq names dir.dense)
    (h : ports.Reads p.pack.layout dir.sites port) : ports.Reads saved.pack.layout names.sites port := by
  subst saved
  cases eq_of_heq hn
  exact ⟨h.attach,h.size,h.hole⟩

/-- The same tile cap covers the transported true private programs. It
uses the public descriptors and separately charged private work in the
precise finite-port instance of the saved state. -/
theorem bankWithin_stored {fin fin' : Fintype P}
    (programs : @Site.Programs D P fin bits p.pack.layout) (ex : Bool) (bound : ℕ)
    (h : @RecordsWithin D lev P (Cube D) fin _ bits K p (@Site.Programs.bankFields D P fin bits _ programs) ex bound) :
    let installed := carryPrivatePrograms p saved dir.cables eq (fin' := fin') programs
    @RecordsWithin D lev P (Cube D) fin' _ bits K saved (@Site.Programs.bankFields D P fin' bits _ installed) ex bound := by
  cases Subsingleton.elim fin fin'
  subst saved
  intro installed t
  have sorted := @Names.localRecords_denseLayout D E P bits p.pack.layout dir.cables fin ex
    programs.bankFields.prior programs.bankFields.payload (fun v => productAddress lev (p.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkSewnCapacity
section
/-! # Address cost when final sewing carries the whole preceding extent -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening InheritedBank CellAddresses Finset
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (prior payload amount : N.Site → ℕ)

/-- Sum a site's private charge over an arbitrary region using the exact singleton
decomposition of the physical records. -/
theorem region_amount_le (each : ∀ v, amount v ≤ localRecords N true prior payload (fun u => u=v))
    (test : N.Site → Prop) : testedWidth amount test ≤ localRecords N true prior payload test := by
  let sites := univ.filter test
  have eq : (fun v : N.Site => id v ∈ sites) = test := by
    funext v; apply propext; simp [sites]
  have raw := localRecords_near N true prior payload id sites
  rw [eq] at raw
  simp only [id_eq] at raw
  rw [raw,testedWidth,← sum_filter]
  exact sum_le_sum fun v _ => each v

variable (programs : Site.Programs N)

/-- The complete previous site extents at a cell fit its expanded budget. The private
payload and incident bits are disjoint charges in each singleton count. -/
theorem program_sizes_le (test : N.Site → Prop) :
    testedWidth (fun v => (programs v).program.size) test ≤
      localRecords N true programs.bankFields.prior programs.bankFields.payload test := by
  apply region_amount_le N _ _ _ _ test
  intro v
  have h := payload_incoming_le N programs.bankFields.prior programs.bankFields.payload v (fun u => u=v) rfl
  exact (Nat.add_le_add (Nat.le_add_right _ _) (programs v).size.le).trans h

variable {C : Type} (cell : N.Site → C) (c : C)

/-- The previous extent is staged before the newly sewn incidence area. Canonical
cables and external ports consume at most a second copy of the new region's wire budget. -/
theorem staged_sewn_le (old : N.Site → ℕ) :
    guessedSize N cell c + siteSize N cell c (fun v => old v+incoming N v) + suppliedSize N cell c ≤
      testedWidth old (fun v => cell v=c) + 2*localRecords N true prior payload (fun v => cell v=c) := by
  let test := fun v => cell v=c
  have h := region_amount_le N prior payload (incoming N) (fun v => wireCapacity_le N id v prior payload) test
  have canon := wireCapacity_le N cell c prior payload
  have add : siteSize N cell c (fun v => old v+incoming N v) =
      testedWidth old test + testedWidth (incoming N) test := by
    rw [siteSize_eq]
    unfold testedWidth
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases eq : cell v=c <;> simp [test,eq]
  rw [add]
  change guessedSize N cell c + (testedWidth old test + testedWidth (incoming N) test) + suppliedSize N cell c ≤
    testedWidth old test + 2*localRecords N true prior payload test
  change guessedSize N cell c + suppliedSize N cell c ≤ localRecords N true prior payload test at canon
  omega

/-- A live site's staging extent is contained in its owning cell's complete allocation. -/
theorem size_le_owner (amount : N.Site → ℕ) (v : N.Site) :
    amount v ≤ guessedSize N cell (cell v)+siteSize N cell (cell v) amount+suppliedSize N cell (cell v) := by
  have h : amount v ≤ siteSize N cell (cell v) amount :=
    Finset.single_le_sum (f := fun z : {u : N.Site // cell u = cell v} => amount z.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v,rfl⟩)
  omega

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end
end
