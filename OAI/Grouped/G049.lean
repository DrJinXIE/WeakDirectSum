module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G037
public import OAI.Grouped.G034
public import OAI.Grouped.G039
public import OAI.Grouped.G041
public import OAI.Grouped.G045
public import OAI.Compact.P031
public import OAI.Fused.W0030
public import OAI.Compact.P103
public import OAI.Grouped.G036
public import OAI.Fused.W0019
public import OAI.Grouped.G038
public import OAI.Grouped.G035
public import OAI.Grouped.G001
public import OAI.Fused.B0364
public import OAI.Grouped.G015
public import Mathlib.Order.Prod.Lex.Basic
public import OAI.Grouped.G046

@[expose] public section

-- CLEAN MODULE OAI.Compact.P107
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedSubdivisionGateRows
section


/-! # Static public slots for endpoint and relay records in the subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit PackedHistoryCircuit.RouteRows

/-- Old cable rows interleave the two endpoint candidates; exterior ports follow. -/
abbrev Old (m np : ℕ) := (Fin m × Bool) ⊕ Fin np

/-- The old endpoint candidates followed by the fixed interior relay rectangle. -/
abbrev Row (m np extra : ℕ) := Old m np ⊕ (Fin m × Fin extra)

/-- Old physical end selected by a raw candidate. -/
def oldEnd {m np : ℕ} : Old m np → End m np
  | .inl (e,side) => Layer.edgeEnd e side
  | .inr p => .inr p

/-- Stripe ID of an individual new hop, before checking row occupancy. -/
def hop {m extra : ℕ} (e : Fin m) (j : Fin (extra+1)) : Fin ((extra+1)*m) := edgeIndex m extra (e,j)

/-- Endpoint of the first or last reserved hop. The public last-hop flag selects
the long route, or hop zero for a cable with no inserted relay. -/
def oldTarget {m np extra : ℕ} (r : Old m np) (long : Bool) : End ((extra+1)*m) np :=
  match r with
  | .inr p => .inr p
  | .inl (e,side) => Layer.edgeEnd (hop e (if side then 0 else if long then Fin.last extra else 0)) side

/-- The predecessor word ends at the relay. -/
def relayLeft {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.castSucc) false

/-- The successor word starts at the same relay. -/
def relayRight {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.succ) true

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenRowCapacity
section


/-! # Physical row counts of the immutable public tape

The retained endpoint fragments, terminal hooks, paid birth tables and
subdivision records have fixed finite schemas. Even on inactive slots their
combined row and scalar arities are linear in the actual sewn rectangle.
The one-copy private descriptor is stored through its fixed reference fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening Shortening.StaticRows Shortening.PublicCapacity Crossing BankJoint
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two sparse geometry dimensions whose occupied/empty bands both persist. -/
def physicalRows (s : Shape) := s.sites+s.edges

/-- The old site and cable rectangles survive every physical replacement. -/
theorem retained_le_sewn (s : Shape) (seeds : ℕ) : physicalRows s ≤ physicalRows (s.sew e seeds) := by
  change s.sites+s.edges ≤ siteCapacity e s.sites seeds+edgeCapacity e s.edges seeds
  rw [edgeCapacity_eq]
  unfold siteCapacity
  have cap : s.edges ≤ 3*(2*D+1)*s.edges := Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- Physical site/cable rows never disappear at the initial geodesic subdivision. -/
theorem retained_le_subdivided (s : Shape) (extra : ℕ) : physicalRows s ≤ physicalRows (s.subdivide extra) := by
  simp only [physicalRows,Shape.subdivide]
  nlinarith

/-- The parallel presentation has exactly one complete physical rectangle per child. -/
theorem parallel_physicalRows (s : Shape) (k : ℕ) : physicalRows (s.parallel k) = k*physicalRows s := by
  simp [physicalRows,Shape.parallel,Nat.mul_add]

/-- Actual fixed main birth rows at one seed, including paid sites and terminals. -/
noncomputable def mainRows (first : Fin D × Bool) :=
  ∑ v : TemplateSite e, (rows e first v).length

/-- Exact number of frozen paid/main rows in a whole geometric seed directory. -/
theorem main_card (first : Fin D × Bool) (A : Type*) [Fintype A] :
    Fintype.card (Birth.Row e first A) = Fintype.card A*mainRows e first := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mainRows,Nat.cast_id]

/-- The complete fresh combining record rectangle attached at this node. -/
noncomputable abbrev RoundRows (first : Fin D × Bool) (A : Type*) (old np : ℕ) :=
  Layer.Row old D np ⊕ (Birth.Row e first A ⊕ InheritedHook.Row old D)

/-- The actual payload pin rectangle, with immutable bit widths at the producing node. -/
noncomputable abbrev RoundData (first : Fin D × Bool) (A : Type*) (old np w : ℕ) :=
  (Layer.Row old D np × Fin 9 × Fin w) ⊕ ((A × Output e first × Fin w) ⊕ (InheritedHook.Row old D × Fin 9 × Fin w))

/-- Fixed multiplier for the physical row and scalar counts of a combining node. -/
noncomputable def roundSlots (first : Fin D × Bool) := 9*(6*D+3)+mainRows e first+Fintype.card (Output e first)+1

private theorem stage_capacity (old : Shape) (seeds : ℕ) :
    old.sites ≤ physicalRows (old.sew e seeds) ∧ old.edges ≤ physicalRows (old.sew e seeds) ∧
      seeds ≤ physicalRows (old.sew e seeds) := by
  have retains := retained_le_sewn e old seeds
  have templates : 1 ≤ Fintype.card (TemplateSite e) := Fintype.card_pos
  have bound := Nat.le_mul_of_pos_right seeds templates
  change _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds ∧
    _ ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds
  change old.sites+old.edges ≤ siteCapacity e old.sites seeds+edgeCapacity e old.edges seeds at retains
  unfold siteCapacity at *
  omega

/-- Bound both reserved row slots and payload-bit pins for the actual retained
commands, main template packets and hook commands on this physical step. -/
theorem round_cards (first : Fin D × Bool) (old : Shape) (np w seeds : ℕ) (A : Type*) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = seeds) :
    Fintype.card (RoundRows e first A old.edges np) ≤ roundSlots e first*physicalRows (old.sew e seeds) ∧
    Fintype.card (RoundData e first A old.edges np w) ≤ roundSlots e first*physicalRows (old.sew e seeds)*w := by
  let R := physicalRows (old.sew e seeds)
  obtain ⟨site,edge,seed⟩ := stage_capacity e old seeds
  have ports' : np ≤ R := ports.trans site
  have inherit : Fintype.card (Layer.Row old.edges D np) ≤ (4*D+3)*R := by
    simp only [Layer.Row,Shortening.SeedIntervals.Band,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_option,Fintype.card_bool]
    nlinarith only [ports',Nat.mul_le_mul_right (D*2+1) edge]
  have hook : Fintype.card (InheritedHook.Row old.edges D) ≤ 2*D*R := by
    simp only [InheritedHook.Row,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    nlinarith only [Nat.mul_le_mul_right D edge]
  have main := Nat.mul_le_mul_right (mainRows e first) seed
  have data := Nat.mul_le_mul_right (Fintype.card (Output e first)) seed
  change seeds * mainRows e first ≤ R * mainRows e first at main
  change seeds * Fintype.card (Output e first) ≤ R * Fintype.card (Output e first) at data
  constructor
  · simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at inherit hook
    simp only [RoundRows,main_card,arity,Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold roundSlots
    change _ ≤ _*R
    nlinarith only [inherit,hook,main]
  · simp only [RoundData,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,arity]
    have count : Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
        Fintype.card (InheritedHook.Row old.edges D)*9 ≤ roundSlots e first*R := by
      unfold roundSlots
      nlinarith only [inherit,hook,data]
    apply (le_of_eq (by simp only [Layer.Row,InheritedHook.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]; ring) : _ ≤ (Fintype.card (Layer.Row old.edges D np)*9 + seeds*Fintype.card (Output e first) +
      Fintype.card (InheritedHook.Row old.edges D)*9)*w).trans (Nat.mul_le_mul_right _ count)

/-- Number of endpoint, port and relay rows inserted by the actual subdivision. -/
theorem subdivision_card (s : Shape) (np extra : ℕ) (ports : np ≤ s.sites) :
    Fintype.card (Subdivision.Gates.Row s.edges np extra) ≤ 2*physicalRows (s.subdivide extra) := by
  simp only [Subdivision.Gates.Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,physicalRows,Shape.subdivide]
  nlinarith only [ports]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0051
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankDenseRoundModels
section
/-! # Exact installed sparse sites on a normalized public crossing step

The selected stage sorts the parallel rectangular cable rows. A stage receipt
certifies their common capacity and occupied ordinals, so each child's program
retains the same incidence order on the normalized input. The physically ordered
layer, new birth programs and subsequent stable save all realize their actual
field tables on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- Reading an identically numbered public directory at an equal rectangle capacity preserves all local values. -/
theorem Site.Models.numbered {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (old : p.layout.Edge ↪ Fin m) (new : p.layout.Edge ↪ Fin n) (portID : P ↪ Fin np)
    (v : p.layout.Site) (s : Site) (hs : s.incoming = Inherited.incoming p.layout v)
    (weight : List (Bool × Option ℕ) → R) (hcap : n = m) (hnum : ∀ z, (new z).val = (old z).val)
    (model : s.Models p.layout old portID v hs weight p.table) : s.Models p.layout new portID v hs weight p.table := by
  subst n
  obtain rfl : new = old := DFunLike.ext _ _ fun z => Fin.ext (hnum z)
  exact model

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (programs : ∀ i, (child i).pack.layout.Site → Site)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (values : ℕ → K)
    (models : ∀ i v, (programs i v).Models (child i).pack.layout (rows i) portID v
      (incomingChild i v) (fieldWeight values) (child i).pack.table)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot

include hcap hslot models in
/-- Parallel embedding and stable dense save preserve the child model at every physically numbered input site. -/
theorem input_models (i : Fin k) (v : (child i).pack.layout.Site) :
    (programs i v).Models s.input.layout oldRows nextPorts ⟨i,v⟩
      ((incomingChild i v).trans (s.input_incoming i v).symm) (fieldWeight values) s.input.table := by
  let t := programs i v
  have hp := Site.Models.parallelPacks (fun j => (child j).pack) rows portID i v t
    (incomingChild i v) (fieldWeight values) (models i v)
  have hin := (incomingChild i v).trans (Parallel.incoming_eq (fun j => (child j).pack.layout) i v).symm
  have hp' := Site.Models.numbered (raw child) (parallelName rows) s.slot nextPorts ⟨i,v⟩ t hin
    (fieldWeight values) hcap hslot hp
  exact Site.Models.densePack (raw child) s.slot nextPorts ⟨i,v⟩ t hin (fieldWeight values) hp'

variable (e : PaidIdentity K D m) (q : s.Index e) (binName : ((I → Deck (d'+1)) × B) → ℕ)
    (position : e.Entry → ℕ) (paid : ∀ i, values (position i) = e.entry i)
    {ns ne : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (localChild : ∀ i v, (programs i v).Local)

local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm binName s.orient (0,false) q edgeID
local notation3 "install" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts
  (fun v => programs v.1 v.2) actualCuts

include incomingChild localChild in
/-- Finite locality of all actually installed sites in the stable public descriptor order. -/
theorem installed_local (v : (s.result e q).pack.layout.Site) : (install v).Local :=
  roundSites_local e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID) v

include hcap hslot models localChild paid in
/-- Exact physical field table at every site of the selected branch, after the
children were embedded in their actual parallel slots and sorted before crossing. -/
theorem installed_models (v : (s.result e q).pack.layout.Site) :
    let hs := roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v
    (install v).Models (s.result e q).pack.layout edgeID nextPorts v hs (fieldWeight values) (s.result e q).pack.table :=
  roundSites_models e s.input s.label s.perm s.orient (0,false) q binName position oldRows siteID edgeID nextPorts
    _ actualCuts (fun u => (incomingChild u.1 u.2).trans (s.input_incoming u.1 u.2).symm) (fun u => localChild u.1 u.2)
    (fun u => Layer.ordered_perm s.input oldRows nextPorts u e s.label s.perm binName s.orient (0,false) q edgeID)
    values paid (fun u => s.input_models rows portID hcap hslot programs incomingChild values models u.1 u.2) v

include hcap hslot models localChild paid in
/-- Saving the attained output at its stable sparse rows preserves the complete
installed programs and their physical local values for the following stage. -/
theorem installed_saved_models (v : (s.result e q).pack.layout.Site) :
    let p := (s.result e q).pack
    let saved := DirectoryCircuit.densePack p edgeID
    let hs := (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID nextPorts _ actualCuts v).trans
      (dense_incoming p.layout edgeID v).symm
    (install v).Models saved.layout (CutCircuit.denseRows p.layout edgeID) nextPorts v hs (fieldWeight values) saved.table :=
  Site.Models.densePack (s.result e q).pack edgeID nextPorts v (install v) _ (fieldWeight values)
    (s.installed_models rows portID hcap hslot programs incomingChild values models e q binName position paid siteID edgeID localChild v)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateModels
section
/-! # Field models on the actual site-program lineage

The local values and the observation fibers live on the very same program.
A normalized stage installs its ordered interval rows and true birth programs.
The public rectangular row numbers preserve every child input on the next
dense save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening

/-- All physical site factors equal the contraction of their current private
programs, interpreted with the actual signed field entries. -/
def Site.Programs.FieldModels {D ne np : ℕ} {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (p : Pack D P bits K) (rows : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → K) : Prop :=
  ∀ v, (programs v).program.Local ∧
    (programs v).program.Models p.layout rows ports v (programs v).size (fieldWeight values) p.table

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Shortening Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical

variable {D m k d d' E np ns ne : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (portID : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (siteID : (s.result e q).pack.layout.Site ↪ Fin ns) (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (children : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) portID (old i) values)

local notation3 "nextPorts" => Parallel.portRows k portID
local notation3 "oldRows" => CutCircuit.denseRows (raw child).layout s.slot
local notation3 "actualCuts" => fun v => Layer.orderedCuts s.input oldRows nextPorts v e s.label s.perm seed s.orient (0,false) q edgeID
local notation3 "private₀" => s.privatePrograms e q old siteID edgeID nextPorts seed number
local notation3 "prog₀" => fun i v => (old i v).program

/-- The site belonging to the lineage object is the actual executable installed program. -/
theorem privatePrograms_installed (v : (s.result e q).pack.layout.Site) :
    (private₀ v).program =
      roundSites e s.input s.label s.perm s.orient (0,false) q seed number siteID edgeID nextPorts
        (fun v => (old v.1 v.2).program) actualCuts v := by
  cases v <;> rfl

include hcap hslot paid children in
/-- Every site of this branch has its exact field model on the program whose entire
birth-to-current observation fiber is retained by the history. -/
theorem privatePrograms_models :
    Site.Programs.FieldModels (s.result e q).pack edgeID nextPorts private₀ values := by
  intro v
  have hl := s.installed_local portID prog₀ (fun i v => (old i v).size) e q seed number siteID edgeID
    (fun i v => (children i v).1) v
  have hm := s.installed_models rows portID hcap hslot prog₀ (fun i v => (old i v).size) values
    (fun i v => (children i v).2) e q seed number paid siteID edgeID (fun i v => (children i v).1) v
  cases v <;> exact ⟨hl,hm⟩

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryPrivateSave
section
/-! # Exact fields on the public saved lineage arrays

Each site's old guesses and signed observations persist in the actual saved
program. The local field model follows the very same row and port injections
as the normalized epoch, including the equality transport at its stored state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening Packing Inherited

variable {D ne nf np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- The lineage program and field model survive stable saving of the actual occupied rows. -/
theorem FieldModels.densePack (model : FieldModels p edge port s values) :
    let saved := DirectoryCircuit.densePack p edge
    FieldModels saved (CutCircuit.denseRows p.layout edge) port
      (fun v => (s v).castWidth (dense_incoming p.layout edge v).symm) values := by
  intro saved v
  exact ⟨(model v).1,Site.Models.densePack p edge port v (s v).program (s v).size _ (model v).2⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized

open Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Cover Epoch Epoch.Round Packing Packing.Inherited
open scoped Classical
attribute [local instance] portFintype

section CurrentStage

variable {D m k d d' E np ns ne nf : ℕ} [NeZero D] {K P I B : Type} [Field K]
    [Fintype P] [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (e : PaidIdentity K D m) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    (rows : ∀ j, (child j).pack.layout.Edge ↪ Fin E) (port : P ↪ Fin np)
    (hcap : s.rowCount = k*E) (hslot : ∀ z, (s.slot z).val = (parallelName rows z).val)
    (site : (s.result e q).pack.layout.Site ↪ Fin ns) (edge : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (seed : ((I → Deck (d'+1)) × B) → ℕ) (number : e.Entry → ℕ)
    (values : ℕ → K) (paid : ∀ i, values (number i) = e.entry i)
    (models : ∀ i, Site.Programs.FieldModels (child i).pack (rows i) port (old i) values)

include hcap hslot paid models in
/-- The stage field model is valid for any exterior rectangle having exactly
the row ordinals assigned by parallel copy-and-port embedding. -/
theorem Stage.privatePrograms_ports (dest : Fin k × P ↪ Fin nf)
    (hc : nf = k*np) (hd : ∀ u, (dest u).val = (Parallel.portRows k port u).val) :
    Site.Programs.FieldModels (s.result e q).pack edge dest (s.privatePrograms e q old site edge dest seed number) values := by
  subst nf
  obtain rfl : dest = Parallel.portRows k port := DFunLike.ext _ _ fun u => Fin.ext (hd u)
  exact s.privatePrograms_models e q old rows port hcap hslot site edge seed number values paid models

end CurrentStage

/-- Stable saving carries every local model through the exact physical pack
equality, including a change of finite enumeration at the nested port level. -/
theorem carryPrivatePrograms_models {D d ne nf np : ℕ} {K Q I : Type} [Field K] [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (values : ℕ → K)
    (model : @Site.Programs.FieldModels D ne np K _ Q fin bits p.pack edge port old values)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    @Site.Programs.FieldModels D nf np K _ Q fin' bits saved.pack dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) values := by
  subst saved
  subst nf
  obtain rfl : fin' = fin := Subsingleton.elim _ _
  obtain rfl := eq_of_heq names
  exact Site.Programs.FieldModels.densePack p.pack edge port old values model

namespace Program

variable {D m k E nf : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
    {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := Bin) e view) (store : F.SaveNames) (directory : F.SiteRows)
    (number : e.Entry → ℕ) (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (rows : ∀ j, (view i.val (c j)).pack.layout.Edge ↪ Fin E)
    (hcap : (F.stage i c).rowCount = k*E) (hslot : ∀ z, ((F.stage i c).slot z).val = (parallelName rows z).val)
    (dest : (view (i.val+1) (F.advance i c q)).pack.layout.Edge ↪ Fin nf)
    (savedCap : nf = store.capacity i c q)
    (savedRows : HEq dest (CutCircuit.denseRows ((F.stage i c).result e q).pack.layout (store.number i c q)))
    (portCap : directory.nPort (i.val+1) = k*directory.nPort i.val)
    (portRows : ∀ u, (directory.ports (i.val+1) u).val = (Parallel.portRows k (directory.ports i.val) u).val)
    (values : ℕ → K) (paid : ∀ a, values (number a) = e.entry a)
    (models : ∀ j, Site.Programs.FieldModels (view i.val (c j)).pack (rows j) (directory.ports i.val) (old j) values)

include hcap hslot savedCap savedRows portCap portRows paid models in
/-- Exact local models for the very programs returned by the actual receipt's dense
save, at the public row names consumed by the next stage. -/
theorem savePrivatePrograms_models :
    Site.Programs.FieldModels (view (i.val+1) (F.advance i c q)).pack dest (directory.ports (i.val+1))
      (F.savePrivatePrograms store directory number i c q old) values := by
  let st := F.stage i c
  let edge := store.number i c q
  let newPort := directory.ports (i.val+1)
  let fresh := st.privatePrograms e q old (directory.sites i c q) edge newPort (directory.seeds i) number
  have hm := st.privatePrograms_ports e q old rows (directory.ports i.val) hcap hslot (directory.sites i c q)
    edge (directory.seeds i) number values paid models newPort portCap portRows
  exact carryPrivatePrograms_models (st.result e q) (view (i.val+1) (F.advance i c q)) edge newPort
    (store.stored i c q) fresh values hm dest savedCap savedRows

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterSiteFieldRows
section
/-! # Physical cable and port directories for field models across an epoch

The old input programs pass through the actual initial subdivisions. The
inner row certificate uses these same occupied leaf cables and the returned
outer rectangle uses its terminal cables and flattened free ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)

namespace Epoch

/-- The true occupied rows of an installed input subdivision, transported along
the original pack and realization equalities of this same physical run. -/
noncomputable def installedFieldRows (c : Fin (fan S) → Admissible good t) (i : Fin (fan S)) :
    Rows ((shape t).subdivide ⌈S.budget/S.radius⌉₊) (E.view 0 ((E.run c).flat i)).pack.layout := by
  let run := E.run c
  let a := run.initialSites i
  let orig := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  exact RowTrace.sameRows (congrArg (fun p => p.pack.layout) a.realizes.symm) (orig.siteRoutes a.routes S.radius)

/-- Input, inner and return row witnesses for the exact selected outer epoch. -/
structure FieldRows where
  /-- Actual per-stage sparse names in the native normalized program. -/
  layout : E.F.SiteModelRows E.saveNames rows
  /-- The incoming named leaf's cable rectangle has exactly the subdivision capacity. -/
  inputCap : (Fin (fan S) → Admissible good t) → layout.capacity 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).edges
  /-- Its occupied cable rows are the computed subdivision of the actual outer child. -/
  inputRows : ∀ c i z, (layout.edges 0 ((E.run c).flat i) z).val = ((E.installedFieldRows c i).edge z).val
  /-- The returned rectangle has the full terminal cable capacity. -/
  outputCap : (shape (t+1)).edges = layout.capacity S.rounds
  /-- Every true returned cable keeps the row actually stored at the attained terminal state. -/
  outputRows : ∀ c q z, ((E.rows c q).edge z).val = (layout.edges S.rounds ((E.run c).root q) z).val
  /-- The initial input ports are the external ports of the original child. -/
  inputPortCap : rows.nPort 0 = oldCap
  inputPorts : ∀ z, (rows.ports 0 z).val = (oldPort z).val
  /-- The returned port capacity is the terminal port capacity after flattening. -/
  outputPortCap : newCap = rows.nPort S.rounds
  outputPorts : ∀ z, (nextPort z).val = (Flat.portRows S.rounds (rows.ports S.rounds) z).val

end Epoch
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteHistoryFieldDirectories
section
/-! # Reading the actual modeled site programs as field directories

A history's edge rows, port rows, scalar dictionary, and current sparse
programs supply the field directory consumed by the packet expansion. The
flat version uses the physical port reindex of the last adaptive step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldSiteDirectory

open Crossing Shortening Shortening.Adaptive Packing Packing.Inherited
open scoped Classical

variable {D ne np : ℕ} {F : Type*} [Field F] {P : Type} [Fintype P] {bits : P → ℕ}

/-- Form the raw-assignment directory from the current executable programs and
their proven field invariant at the actual row numbers. -/
noncomputable def ofPrograms (p : Pack D P bits F) (edges : p.layout.Edge ↪ Fin ne) (ports : P ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) : FieldSiteDirectory p.layout p.table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size
  models v := (h v).2

/-- Flattening the terminal port labels gives the same executable private
programs, with the flat port ordinals and the true flattened field tables. -/
noncomputable def ofFlatPrograms {k : ℕ} (n : ℕ) [Fintype (Port k P n)] (p : Pack D (Port k P n) (width bits k n) F)
    (edges : p.layout.Edge ↪ Fin ne) (ports : Port k P n ↪ Fin np)
    (programs : Site.Programs p.layout) (values : ℕ → F)
    (h : Site.Programs.FieldModels p edges ports programs values) :
    FieldSiteDirectory (flattenPack n p).layout (flattenPack n p).table where
  edgeCapacity := ne
  portCapacity := np
  edgeID := edges
  portID := Flat.portRows n ports
  site v := (programs v).program
  values := values
  incoming v := (programs v).size.trans (Flat.incoming_eq n p v).symm
  models v := Site.Models.flattenPack n p edges ports v (programs v).program (programs v).size
    (fieldWeight values) (h v).2

end FiniteDiagonal.FieldSiteDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnFieldDirectory
section
/-! # Actual executable field directories at the exterior-sewn terminal

The inherited original and paid programs read the old lanes reconstructed
by maximal sparse interval records. The new directory realizes the complete
fine view, interval sewing, and free-port grouping on every assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew FiniteDiagonal
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {be bp : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)
    {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (loc : ∀ v, (S.site v).Local)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "source" => sewnRead N lane B gw freeLane owner aligned S.edgeID S.portID edge port

/-- Original site's private source numbering pulled back through its true
incoming-width equality. -/
noncomputable def programRead (v : N.Site) (k : Fin (S.site v).incoming) : Option (Fin (incoming out v)) :=
  source v (Fin.cast (S.incoming v) k)

local notation "read₀" => programRead N lane B gw freeLane owner aligned edge port S

/-- The current terminal program retains every original box and scalar
visit and appends the real zero/equality interval constraints for sewing. -/
noncomputable def sewnSite (v : N.Site) : Site :=
  stage (S.site v) (incoming out v) (intervals (read₀ v))

local notation "site₀" => sewnSite N lane B gw freeLane owner aligned edge port S

include loc in
/-- At every final site, all physical staged reads lie within its own full bank. -/
theorem sewnSite_local (v : N.Site) : (site₀ v).Local :=
  stage_local (S.site v) (loc v) _ _ (intervals_cover (read₀ v))

include loc in
/-- Every actual final site's executable scalar value equals the fine-view
table with its partner wires sewn and remaining port slots grouped. -/
theorem sewnSite_models (v : N.Site) :
    (site₀ v).Models out edge port v rfl (fieldWeight S.values)
      (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) := by
  intro z x
  let input := inputWords out edge port v z x
  have reads := sewnRead_table N lane B gw freeLane owner aligned S.edgeID S.portID edge port T v z x
  obtain ⟨physical,table⟩ := reads
  change (stage (S.site v) (incoming out v) (intervals (read₀ v))).value (fieldWeight S.values) input = _
  rw [stage_value (S.site v) (loc v) _ _ (intervals_cover (read₀ v)),table]
  refine Eq.trans ?_ (S.models v _ _)
  apply congrArg ((S.site v).value (fieldWeight S.values))
  exact funext (fun k => physical (Fin.cast (S.incoming v) k))

/-- The field raw-assignment expansion's actual exterior-sewn directory,
using the true new named sparse edge and port rows. -/
noncomputable def sewnDirectory : FieldSiteDirectory out
    (B.layout.externalTables gw freeLane owner aligned (B.tables (FineView.tables N lane T))) where
  edgeCapacity := be
  portCapacity := bp
  edgeID := edge
  portID := port
  site := site₀
  values := S.values
  incoming _ := rfl
  models := sewnSite_models N lane B gw freeLane owner aligned edge port S loc

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnRecordImage
section
/-! # Exterior-sewn site directories from physically compiled unordered fragments

Correctness uses the actual physical rows' unique cover of the old incidence
word. The chronological order, maximal ranges, looked-up site prefixes and
numeric equality or clamp records are then all determined by the compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding
local notation "xs" => Fragment.list (raw.eval x)

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

include owned cover unique widths fit one in
/-- Every emitted byte and relocation tag agrees with the true site's canonical
sewing intervals, although the authentic input may list pieces in any order. -/
theorem tape_section : (schema n w).Section ((tape code raw col).eval x) key
    (fun v => (intervals (source v)).map (SewnField.Interval.record (prior v))) := by
  let g := sourceFrame code raw col
  let y := g.eval x
  let old := fun v => (prior v).incoming
  have oldRoom (v) : old v < 2^w := by
    have h := fit v
    change (prior v).work+old v+size v < 2^w at h
    omega
  have newRoom (v) : size v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have rawFit := Fragment.raw_fits key old size source owned cover oldRoom newRoom
  have merged := source_fragment code raw col x
  have ev : (tape code raw col).eval x = (frame n w).eval y := funext fun z => Frame.subst_eval _ _ _ z
  rw [ev]
  apply frame_section y key prior size source _ _ _ fit one
  · intro i live
    change Fragment.active ((sourceFrame code raw col).eval x ∘ Sum.inl) i = true at live
    rw [merged] at live
    change ∃ v, (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v
    rw [merged]
    exact (Fragment.maximal_active_owner_fits key old size source (raw.eval x) owned cover oldRoom newRoom i live).1
  · intro v
    change Fragment.siteRuns (key v) (Fragment.list ((sourceFrame code raw col).eval x ∘ Sum.inl)) = _
    rw [merged]
    exact Fragment.maximal_siteRuns_of_cover _ (fun a ha _ => rawFit a ha) (key v) (source v) (cover v) (unique v)
  · intro i v owner b
    change (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v at owner
    rw [merged] at owner
    exact (source_base code raw col x i (site v) b owner).trans (widths v b)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- Preserve the entire accumulated selected history and append the real sewing operands. -/
noncomputable def complete := appendFrame hist (tape code raw col)

include owned cover unique widths fit one in
/-- The jointly emitted public image agrees with the actual staged private programs. -/
theorem complete_image (before : S.Image (hist.eval x) key prior) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have added := tape_section code raw col x site prior size source owned cover unique widths fit one
  have full := appendFrame_section S (schema n w) hist (tape code raw col) x key _ _ (before.toSection S) added
  exact full.image _ _ (fun v => (stage_rows ..).symm)

/-- The predecessor is computed once and its immutable fields are wired directly to the append. -/
theorem complete_size : (complete code raw col hist).size = hist.size + (tape code raw col).size :=
  appendFrame_size _ _

private theorem cast_cover {a b next : ℕ} (h : a=b) (read : Fin b → Option (Fin next)) (runs : List SewnField.Interval)
    (cov : SewnField.Covers runs read) : SewnField.Covers runs (fun k : Fin a => read (Fin.cast h k)) := by subst b; exact cov

private theorem cast_unique {a b : ℕ} (h : a=b) (runs : List SewnField.Interval)
    (u : Fragment.UniqueCover b runs) : Fragment.UniqueCover a runs := h.symm ▸ u

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

local notation "sewn" => Network.packExternal bundle.layout gw owner
local notation "realKey" => (names.trans code).trans Fin.valEmbedding
local notation "readLane" => sewnRead N lane bundle gw freeLane owner aligned dir.edgeID dir.portID edge port
local notation "finalDir" => sewnDirectory N lane bundle gw freeLane owner aligned edge port dir loc

/-- The actual finite or signed field directory at the sewn terminal has the physically
emitted immutable row image, with the exact predecessor and successor incidence orderings. -/
theorem directory_image (before : S.Image (hist.eval x) realKey dir.site)
    (owns : ∀ a ∈ xs, ∃ v : N.Site, a.site=realKey v)
    (covers : ∀ v : N.Site, SewnField.Covers (Fragment.siteRuns (realKey v) xs) (readLane v))
    (once : ∀ v : N.Site, Fragment.UniqueCover (incoming N v) (Fragment.siteRuns (realKey v) xs))
    (reads : ∀ v b, value (fun j => x (col (names v,b,j))) = if b then (dir.site v).size else (dir.site v).work)
    (fits : ∀ v, (dir.site v).size + incoming sewn v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) realKey (finalDir).site :=
  complete_image code raw col x names dir.site (incoming sewn)
    (programRead N lane bundle gw freeLane owner aligned edge port dir) owns
    (fun v => cast_cover (dir.incoming v) (readLane v) _ (covers v))
    (fun v => cast_unique (dir.incoming v) _ (once v)) reads fits one S hist before

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileCount
section
/-! # Public row charge of the real finite candidate's sewn programs

For each site, the final incidence stage uses at most one interval for
each retained incident edge and six for each copy of an attached original
grouped word. Free and linked words are read at the true new row ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The real candidate's exterior sewing supplies a complete public
interval cover with the explicit per-site row bound. -/
theorem sewn_intervals_le (small : g ≤ link) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v) := by
  let who (a : Attached N v) (i : Fin copies) := (tm).symm (a.val.1,i)
  let perCopy (a : Attached N v) (i : Fin copies) :=
    (TileRuns.runs (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small).map (piece₀ a i)
  let chunks (a : Attached N v) := copyIntervals copies g (perCopy a)
  have covers (a : Attached N v) : Covers (chunks a)
      (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (perCopy a) fun i => tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have bounded (a : Attached N v) : (chunks a).length ≤ 6*copies := by
    rw [show (chunks a).length = ∑ i, (perCopy a i).length from copyIntervals_length _]
    calc
      _ ≤ ∑ _ : Fin copies, 6 := Finset.sum_le_sum fun i _ => by
        simpa only [perCopy,List.length_map] using (TileRuns.runs_length (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small)
      _ = 6*copies := by simp [Nat.mul_comm]
  calc
    _ ≤ Fintype.card (Incident N v) + ∑ a, (chunks a).length :=
      port_words_count N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
        oldEdge oldPort edge port v chunks covers
    _ ≤ Fintype.card (Incident N v) + ∑ _ : Attached N v, 6*copies := Nat.add_le_add_left
      (Finset.sum_le_sum fun a _ => bounded a) _
    _ = _ := by simp [Nat.mul_comm]

private theorem intervals_cast {a b c : ℕ} (h : a=b) (read : Fin b → Option (Fin c)) :
    intervals (fun k : Fin a => read (Fin.cast h k)) = intervals read := by
  subst b
  rfl

/-- The sparse physical program adds only these new descriptors to its
previous public rows, with no changes to its old ordered box visits. -/
theorem sewnSite_rows_le {F : Type*} [Field F] {T : N.Tables F} (S : FiniteDiagonal.FieldSiteDirectory N T)
    (small : g ≤ link) :
    (sewnSite N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
      edge port S v).rows.length ≤ (S.site v).rows.length +
      (Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v)) := by
  change (stage (S.site v) (incoming out v) (intervals (programRead N groupLane h.bundle (fun _ : FreeBlock R V => g)
    free owner (h.groupAligned hg room) edge port S v))).rows.length ≤ _
  rw [stage_rows,List.length_append,List.length_map]
  apply Nat.add_le_add_left
  change (intervals (fun k => sewnRead N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner
    (h.groupAligned hg room) S.edgeID S.portID edge port v (Fin.cast (S.incoming v) k))).length ≤ _
  rw [intervals_cast]
  exact sewn_intervals_le G hV count N h hg S.edgeID S.portID edge port v small

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteSewnTileSourcePartition
section
/-! # The exact old-input partition of every grouped physical exterior-sewn host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts

open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The affine descriptors of one retained tile in one original copy, with the actual
post-sewing source pointer for its free, linked, or clamped lanes. -/
noncomputable def copyRoster (small : g ≤ link) (a : Attached N v) (i : Fin copies) : List Interval :=
  (TileRuns.runs (r:=r) (w:=literalWidth) ((tm).symm (a.val.1,i)) a.val.2.val hg small).map (piece₀ a i)

local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v

/-- Distinct physical source kinds inside a single copy never claim the same old lane. -/
theorem copyRoster_separate (small : g ≤ link) (a : Attached N v) (i : Fin copies) :
    (copyList small a i).Pairwise Interval.Separate := by
  let u := (tm).symm (a.val.1,i)
  let tile := a.val.2
  apply List.pairwise_map.mpr
  have nodup := (TileRuns.runs_nodup_kind (r:=r) (w:=literalWidth) u tile.val hg small).of_map TileRuns.Run.kind
  apply nodup.imp_of_mem
  intro a b ha hb ne k ka kb
  change a.first ≤ k ∧ k < a.first+a.width at ka
  change b.first ≤ k ∧ k < b.first+b.width at kb
  have sep := OAI.Computability.BorderVNP.Diagonal.ExternalSew.TileRuns.disjoint_run u tile hg small ha hb ne (by omega) (by omega)
  omega

/-- The complete per-site raw roster before suppression of zero-width reservations. Each
old cable appears once at this host, and each attached original tile contributes its
true per-copy descriptors with their old and new physical ordinals. -/
noncomputable def siteRoster (small : g ≤ link) : List Interval :=
  (Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v)) ++
    (Finset.univ.toList.flatMap fun a : Attached N v =>
      (copyIntervals copies g (copyList small a)).map (atOffset (portStart N oldEdge oldPort v a)))

local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

/-- The old incidence offsets of this site's entire physical descriptor roster give a
complete source map, and no two physical occurrences use the same old lane. -/
theorem siteRoster_partition (small : g ≤ link) :
    Covers (roster small) read₀ ∧ (roster small).Pairwise Interval.Separate := by
  let chunks (a : Attached N v) := copyIntervals copies g (copyList small a)
  have localCover (a : Attached N v) (i : Fin copies) := tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have words (a : Attached N v) : Covers (chunks a) (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (copyList small a) (localCover a)
  refine ⟨covers_port_words N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
    oldEdge oldPort edge port v chunks words,?_⟩
  apply port_words_separate N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v chunks
    (fun a => (words a).oldFit)
  intro a
  exact copyIntervals_separate _ (fun i => (localCover a i).oldFit)
    (fun i => copyRoster_separate G hV count N h hg oldEdge oldPort edge port v small a i)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnTileRoster
section
/-! # Decoding the six genuine exterior-sewing probes at an original port

Each physical copy contributes the occupied intervals of its tile, in the
tile's original order. The two old offsets are applied separately, first for
the original copy and then for its physical port inside the site's input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

/-- What one physical fragment contributes at the requested site. -/
def pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) (j : Fin n) : Option Interval :=
  if active y j then if (parse y j).site=v then some (parse y j).run else none else none

theorem siteRuns_eq_pick {n w : ℕ} (y : Pin n w → Bool) (v : ℕ) :
    siteRuns v (list y) = (List.finRange n).filterMap (pick y v) := by
  rw [siteRuns,list,List.filterMap_filterMap]
  apply List.filterMap_congr
  intro j _
  cases h : active y j <;> simp [pick,h]

/-- Reading all the reserved addresses once discards only the unused suffix. -/
theorem readSlots {α : Type*} (n : ℕ) (xs : List α) (fits : xs.length≤n) :
    (List.finRange n).filterMap (fun i => xs[i.val]?) = xs := by
  induction n generalizing xs with
  | zero => have h := List.eq_nil_of_length_eq_zero (by omega : xs.length=0); subst xs; rfl
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      rw [List.finRange_succ]
      rw [List.filterMap_cons_some (b:=a) (by rfl),List.filterMap_map]
      exact congrArg (a::·) (ih xs (by simpa using fits))

/-- Retaining positive members of a list after applying their true interval coordinates. -/
theorem positiveMap {α : Type*} (xs : List α) (f : α → Interval) :
    xs.filterMap (fun a => if 0<(f a).width then some (f a) else none) =
      (xs.map f).filter (fun z => decide (0<z.width)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => by_cases h : 0<(f a).width <;> simp [h,ih]

end Packing.SewnField.Fragment.Tile

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t

local notation "room" => tile_room G hV
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} [Fintype σ] {w : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) w)
    (x : σ → Bool) (owner : N.Site → ℕ) (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "tile" => a.val.2
local notation "tileRows" => TileRuns.runs (r:=r) (w:=w₀) u (tile).val hg small
local notation "runspec" => TileRuns.Run R r w₀ link g u (tile).val
local notation "rangeOf" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "shiftRun" => fun q : runspec => atOffset (portStart N oldEdge oldPort v a) (atOffset (i.val*g) (rangeOf q))
local notation "itemAt" => item count u tile old hg small room
local notation "y" => (frame f (slot count old hg small room)).eval x

include cols in
/-- One addressed probe either contributes its authentic shifted interval at
the old site or contributes no output, including the tail of a padded tile. -/
theorem tile_pick (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) (j : Fin 6) :
    pick y requested (ordinal R V (u,tile,j)) =
      (tileRows[j.val]?).bind (fun q => if 0<q.width ∧ owner v=requested then some (shiftRun q) else none) := by
  let key := ordinal R V (u,tile,j)
  have sl : slot count old hg small room key = (tileRows[j.val]?).map itemAt := by
    unfold key Fragment.Tile.slot
    rw [Equiv.symm_apply_apply]
  have active := active_iff f (slot count old hg small room) x key
  rw [sl] at active
  change pick y requested key = _
  cases get : tileRows[j.val]? with
  | none =>
    rw [get] at active
    have off : Fragment.active y key = false := Bool.eq_false_iff.mpr (by simpa using active)
    simp [Fragment.Tile.pick,off]
  | some q =>
    rw [get] at sl active
    have enabled : Fragment.active y key = true ↔ 0<q.width := by simpa [item] using active
    by_cases positive : 0<q.width
    · have fields := (parse_eq f (slot count old hg small room) x (by simpa using sl) (fits q positive)).trans
          (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
      simp only [Fragment.Tile.pick,enabled.mpr positive,ite_true,fields,Option.bind_some,positive,true_and]
      rfl
    · have off := Bool.eq_false_iff.mpr (fun on => positive (enabled.mp on))
      simp [Fragment.Tile.pick,off,positive]

include cols in
/-- All six probes at an original copy produce exactly its positive
site-local intervals. Filtering at any other site yields the empty list. -/
theorem tile_picks (fits : ∀ q : runspec, 0<q.width → f.Fits x (itemAt q)) (requested : ℕ) :
    (List.finRange 6).filterMap (fun j => pick y requested (ordinal R V (u,tile,j))) =
      if owner v = requested then ((tileRows).map shiftRun).filter (fun z => decide (0<z.width)) else [] := by
  have lookup := readSlots 6 tileRows (TileRuns.runs_length (r:=r) (w:=w₀) u (tile).val hg small)
  simp_rw [tile_pick G hV count N h hg small oldEdge oldPort f x owner cols v a i fits requested]
  rw [← List.filterMap_filterMap,lookup]
  by_cases same : owner v=requested
  · simp only [same,and_true,ite_true]
    refine Eq.trans ?_ (positiveMap tileRows shiftRun)
    apply List.filterMap_congr
    intro q _
    have size : ((shiftRun) q).width=q.width := rfl
    by_cases pos : 0<q.width <;> simp [size,pos]
  · simp [same]

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSewnGridSourceImage
section
/-! # Exact old-lane coverage and maximal row image of the joined physical sewing operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork (Frame)

/-- A gate-free join transfers the disjoint complete cover of the two mathematical
rosters to the filtered lists of actual positive descriptors at each site. -/
theorem joinFrame_cover {σ : Type} [Fintype σ] {l r w old next : ℕ}
    (a : Frame σ (Pin l w)) (b : Frame σ (Pin r w)) (x : σ → Bool) (v : ℕ)
    (xs ys : List Interval) (read : Fin old → Option (Fin next))
    (one : Covers (xs++ys) read ∧ (xs++ys).Pairwise Interval.Separate)
    (pre : (siteRuns v (list (a.eval x))).Perm (xs.filter fun p => decide (0<p.width)))
    (post : (siteRuns v (list (b.eval x))).Perm (ys.filter fun p => decide (0<p.width))) :
    let rows := siteRuns v (list ((joinFrame a b).eval x))
    Covers rows read ∧ UniqueCover old rows := by
  intro rows
  let pos := fun p : Interval => decide (0<p.width)
  have eq : rows.Perm ((xs++ys).filter pos) := by
    dsimp only [rows]
    rw [joinFrame_siteRuns,List.filter_append]
    exact pre.append post
  have cov := one.1.keep_positive
  have full : Covers rows read := by
    refine ⟨fun p hp => cov.oldFit p (eq.subset hp),fun p hp => cov.newFit p (eq.subset hp),
      fun p hp => cov.agrees p (eq.subset hp),?_⟩
    intro k
    obtain ⟨p,hp,j,hj,he⟩ := cov.covers k
    exact ⟨p,eq.symm.subset hp,j,hj,he⟩
  have sep : rows.Pairwise Interval.Separate := (eq.pairwise_iff fun h k hk hl => h k hl hk).mpr (one.2.filter _)
  exact ⟨full,full.unique_index sep⟩

end Packing.SewnField.Fragment

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

local notation "wires" => Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g)
  owner oldEdge oldPort edge port v)
local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v
local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

variable (small : blockWidth (r*n) V ≤ link)
local notation "portRows" => Finset.univ.toList.flatMap (fun a : Attached N v =>
  List.map (atOffset (portStart N oldEdge oldPort v a)) (copyIntervals copies g (copyList small a)))
local notation "positive" => (fun q : Interval => decide (0 < Interval.width q))
variable {σ : Type} [Fintype σ] {left right w : ℕ} (wireFrame : Frame σ (Fragment.Pin left w))
    (portFrame : Frame σ (Fragment.Pin right w)) (x : σ → Bool) (siteID : ℕ)
local notation "input" => Frame.eval (Fragment.joinFrame wireFrame portFrame) x
local notation "site" => Fragment.siteRuns siteID (Fragment.list input)

/-- The two physical gate images combine to give the exact set of original ordinals at
this site, with a unique physical row index for each lane. All actual source ranges fit
and agree with the true sewn map, including clamps and retained cable loops. -/
theorem joined_source_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    : Covers site read₀ ∧ Fragment.UniqueCover (incoming N v) site := by
  exact Fragment.joinFrame_cover wireFrame portFrame x siteID wires portRows read₀
    (siteRoster_partition G hV count N h hg oldEdge oldPort edge port v small) wireImage portImage

/-- The emitted maximal staging rows of this actual joined source are the canonical
intervals of the genuine exterior-sewn site map. -/
theorem joined_maximal_image
    (wireImage : (Fragment.siteRuns siteID (Fragment.list (wireFrame.eval x))).Perm ((wires).filter positive))
    (portImage : (Fragment.siteRuns siteID (Fragment.list (portFrame.eval x))).Perm ((portRows).filter positive))
    (fit : ∀ a ∈ Fragment.list input, 0 < a.run.width → a.Fits w) :
    Fragment.siteRuns siteID (Fragment.list ((Fragment.maximal (left+right) w).eval input)) = intervals read₀ := by
  have data := joined_source_image G hV count N h hg oldEdge oldPort edge port v small wireFrame portFrame x siteID wireImage portImage
  exact Fragment.maximal_siteRuns_of_cover _ fit siteID _ data.1 data.2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P123
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenLayerSaved
section


/-! # Immutable interval tape on the represented dense saved layout

The physical endpoint table comes from the old sparse names. The single shared cut pass
furnishes the clipped operands on those same names for charged and uncharged cables.
The actual successor tile load bounds all old and new local incidences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing Shortening DirectoryCircuit CellAddressCircuit ParseBatchSort
open scoped Classical

variable {D s n np C d k w : ℕ} {P : Type*} {bits : P → ℕ} {R σ : Type*} [Fintype σ]
variable (p : Pack D P bits R) (F : Fields s n np C d k w σ)
variable (sites : p.layout.Site ↪ Fin s) (slot : p.layout.Edge ↪ Fin n) (ports : P ↪ Fin np)

omit [Fintype σ] in
/-- Stable sorting of the real cables preserves the endpoint table, all external ports,
and the zero-width conditions for holes in both physical row rectangles. -/
theorem EndpointData.dense {x : σ → Bool} (h : EndpointData p.layout F sites slot ports x) :
    EndpointData (densePack p slot).layout F sites (CutCircuit.denseRows p.layout slot) ports x := by
  have name (z) : CutCircuit.denseRows p.layout slot (Names.denseSlot p.layout slot z) = slot z := by
    simp [CutCircuit.denseRows]
  constructor
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.src (Names.denseSlot p.layout slot z) = p.layout.src z :=
      Names.src_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inl r)))) (name z)).trans
      ((h.src z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.dst (Names.denseSlot p.layout slot z) = p.layout.dst z :=
      Names.dst_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inr r)))) (name z)).trans
      ((h.dst z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · exact h.attach
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    exact (congrArg (fun r => value (x ∘ F.edgeWidth r)) (name z)).trans
      ((h.edge z).trans (dense_width p.layout slot z).symm)
  · exact h.port
  · intro i absent
    apply h.edgeHole i
    rintro ⟨z,rfl⟩
    exact absent ⟨Names.denseSlot p.layout slot z,name z⟩
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening DirectoryCircuit Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) {σ : Type*} [Fintype σ]
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A]
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
local notation3 "dense" => densePack p slot
local notation3 "labels" => CutCircuit.denseBin p.layout slot bin
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "orient" => positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q).layout
local notation3 "nextID" => outputRows e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q (CutCircuit.denseRows p.layout slot) seed
local notation3 "nextSite" => siteRows e (densePack p slot) siteID seed
variable (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ)
local notation3 "hist" => nextPrior e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q prior
local notation3 "pay" => nextPayload e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q payload

/-- The shared physical cut pass and the genuine successor tile cap supply all operands and
field-size bounds of the frozen layer on the dense save. No additional cut or address
values need to be provided at the time the nine-word emitter is chosen. -/
theorem saved_inputs (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
    (hc : InheritedHook.ComputesCuts (m := m) pop code perm cut) (name : A → ℕ) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot code x)
    (htotal : ∀ a, count p.layout bin a < 2^w) (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (current : Views.EndpointData G newF nextSite nextID portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (mask : ∀ i, x (successor i) = true ↔ i ∈ Set.range nextID)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (hwcap : ∀ v, (states v).work ≤ payload v)
    {T : Type*} (tile : (G).Site → T)
    (cap : ∀ t, localRecords G true hist pay (fun v => tile v = t) < 2^w) :
    Layer.RealInputs e oldF newF cut work extent successor dense labels perm name orient first q
      siteID oldID portID seed states prior payload x := by
  have hd (v : p.layout.Site) : (states v).incoming = incoming (dense).layout v :=
    (hin v).trans (dense_incoming p.layout slot v).symm
  refine ⟨previous.dense _ _ _ _ _,current,?_,?_,hw,he,?_,mask,hd,hwcap,?_⟩
  · intro v
    have h := (retained_extent_le e dense labels perm orient first q v (states v) prior payload (hd v)
      (hwcap v) (fun u => tile u = tile (.inl v)) rfl).trans_lt (cap (tile (.inl v)))
    change max 1 ((states v).work + (states v).incoming + _) < _ at h
    exact (hd v).symm.le.trans_lt (by omega)
  · intro v
    exact (Nat.le_add_left _ _).trans_lt ((payload_incoming_le G hist pay v
      (fun u => tile u = tile v) rfl).trans_lt (cap (tile v)))
  · intro a b r
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hr := (hc p.layout bin slot x hpop htotal hwidth z b r).trans
      (Layer.live_prior (m := m) p slot bin perm (fun a => (code a).val) name z b r)
    have row : oldID (Names.denseSlot p.layout slot z) = slot z := by simp [CutCircuit.denseRows]
    exact (congrArg (fun i => value fun j => cut.eval x ((i,b),r,j)) row).trans hr
  · intro v
    exact ⟨fun u => tile u = tile (.inl v),rfl,cap (tile (.inl v))⟩

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookBlock
section


/-! # All and only the hook rows of the immutable terminal block

The reserved rectangles can contain holes and both ends of every live selected
cable. Reading the enable and destination columns leaves exactly the rows of
the requested terminal. Sorting these by the original sparse cable row gives
the saved verifier's hook order, including its empty-span equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedHookBlock := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedInheritedHookBlock e p bin perm positive first q).Site → Fin C) (aux : (layoutForPackedInheritedHookBlock e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => layoutForPackedInheritedHookBlock e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
variable {x : σ → Bool} (rep : Represents (layoutForPackedInheritedHookBlock e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)

private theorem source_of_side (src positive side : Bool)
    (h : (if src then positive else !positive) = side) : src = decide (positive = side) := by
  cases src <;> cases positive <;> cases side <;> simp_all

include rep in
omit [Fintype P] in
/-- The enable and destination columns are an exact membership test for the actual
hook rows of each terminal, even when both ends of an old self-loop are live. -/
theorem terminal_rows (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (r : Row old D) :
    ((prog).eval x (r,.inl ()) = true ∧ value (fun k => (prog).eval x (r,.inr (.inl k))) =
        (terminalIndex e seed F (a,t)).val) ↔
      ∃ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
        r = (oldEdge z.val,t.1,decide (positive z.val = t.2)) := by
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  have hp : value (fun k => (prog).eval x (r,.inr (.inl k))) = value (x ∘ F.ptr (.inl (.inr (candidate e r)))) :=
    congrArg value (funext ho.2.1)
  rw [native_enabled,mask,hp]
  constructor
  · rintro ⟨hr,hd⟩
    have hm := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
      r.1 (some (r.2.1,true))).mp hr
    obtain ⟨z,hz,hsel⟩ := hm
    have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
    have charged := ((selected_iff (m := m) p bin perm z (some (r.2.1,true))).mp (hsel.mpr hk)).1
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp charged
    let a' := (perm r.2.1).symm s
    have hbin : bin z = some (perm r.2.1 a') := by rw [Equiv.apply_symm_apply]; exact hs
    let z' : {u : p.layout.Edge // bin u = some (perm r.2.1 a')} := ⟨z,hbin⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a' r.2.1 z' r.2.2).1
    have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
    rw [hrow] at hh
    have he := (terminalIndex e seed F).injective (Fin.ext (hh.symm.trans hd))
    obtain ha : a' = a := congrArg Prod.fst he
    have ht : (r.2.1,if r.2.2 then positive z else !(positive z)) = t := congrArg Prod.snd he
    have hdir := congrArg (fun y : Fin D × Bool => y.1) ht
    have hside := congrArg (fun y : Fin D × Bool => y.2) ht
    have hsrc : r.2.2 = decide (positive z = t.2) := source_of_side _ _ _ hside
    exact ⟨⟨z,by rw [← ha,← hdir]; exact hbin⟩,Prod.ext hz.symm (Prod.ext hdir hsrc)⟩
  · rintro ⟨z,rfl⟩
    let src := decide (positive z.val = t.2)
    refine ⟨⟨seedHook e p bin perm a t.1 z src,(candidate_hook e seed p bin perm positive first q oldEdge a t.1 z src).symm⟩,?_⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a t.1 z src).1
    have hs : (if src then positive z.val else !(positive z.val)) = t.2 := by
      cases hz : positive z.val <;> cases ht : t.2 <;> simp [src,hz,ht]
    rw [hs] at hh
    exact hh

omit [NeZero D] [Fintype P] [Field K] [Fintype S] in
/-- In the actually saved pack, the terminal's enumeration is strictly increasing
in the original public row number, including sparse old layouts. -/
theorem eligible_sparse_order (a : S) (i : Fin D) :
    (eligible (densePack p oldEdge) (CutCircuit.denseBin p.layout oldEdge bin) perm a i).Pairwise
      (fun u v => CutCircuit.denseRows p.layout oldEdge u.val < CutCircuit.denseRows p.layout oldEdge v.val) := by
  let p' := densePack p oldEdge
  let T := {z : p'.layout.Edge // CutCircuit.denseBin p.layout oldEdge bin z = some (perm i a)}
  have hs := eligible_increasing p' (CutCircuit.denseBin p.layout oldEdge bin) perm a i
  refine hs.imp ?_
  intro u v huv
  have h := (Names.denseName_lt p.layout oldEdge ((Names.denseSlot p.layout oldEdge).symm u.val)
    ((Names.denseSlot p.layout oldEdge).symm v.val)).mp
  apply h
  rw [(Names.denseSlot p.layout oldEdge).apply_symm_apply u.val,(Names.denseSlot p.layout oldEdge).apply_symm_apply v.val]
  exact huv

/-- Extract all nine serialized words from the native hook row. -/
noncomputable def payload (f : Frame σ (Row old D × Column d w)) (x : σ → Bool) (r : Row old D) : List ℕ :=
  List.ofFn fun j : Fin 9 => value (fun k => f.eval x (r,.inr (.inr (j,k))))

include rep in
/-- In the terminal's old-cable order the native rectangle supplies the complete list of
nine-word records expected by its persistent block, with neither a width nor a length cutoff. -/
theorem terminal_payloads (room : ∀ v,incoming G₀ v < 2^w)
    (names : S → ℕ) (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (eligible p bin perm a t.1).map (fun z => payload prog x (oldEdge z.val,t.1,decide (positive z.val = t.2))) =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map Packet.record := by
  unfold InheritedProfile.hookRows
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  let src := decide (positive z.val = t.2)
  let data := Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
    sID eID portID names t.1 z src)
  have hn : data.length = 9 := rfl
  have h := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID
    cell aux rep room names a t.1 z src hcount (hcut z) hone (fit z)).2
  change payload prog x (oldEdge z.val,t.1,src) = data
  apply List.ext_getElem
  · rw [payload,List.length_ofFn,hn]
  · intro j hj hk
    have hj' : j < 9 := hk.trans_eq hn
    refine (List.getElem_ofFn (f := fun l : Fin 9 => value (fun k => (prog).eval x
      ((oldEdge z.val,t.1,src),.inr (.inr (l,k))))) hj).trans ?_
    exact (h ⟨j,hj'⟩).trans (by change data[j]?.getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenHookOrder
section


/-! # Stable order and complete filtering of the frozen hook rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open InheritedHook
open scoped Classical

variable {old D : ℕ}

/-- Old cable row first, then direction, then source/destination flag. -/
private def orderKey (r : Row old D) : Fin old ×ₗ (Fin D ×ₗ Bool) := toLex (r.1,toLex r.2)

abbrev Key (old D : ℕ) := Fin old ×ₗ (Fin D ×ₗ Bool)
def unpack (r : Key old D) : Row old D := (ofLex r |>.1,ofLex (ofLex r).2)

/-- One reserved row per old cable, direction, and orientation in public old-row order. -/
noncomputable def rows (old D : ℕ) : List (Row old D) :=
  (Finset.univ : Finset (Key old D)).sort.map unpack

theorem mem_rows (r : Row old D) : r ∈ rows old D :=
  List.mem_map.mpr ⟨orderKey r,by simp,rfl⟩

/-- The fixed rectangle has exactly two orientations for every old row and direction. -/
theorem rows_length : (rows old D).length = old*(D*2) := by
  simp [rows,Key,Fintype.card_prod]

private theorem sorted_rows : (rows old D).Pairwise (fun u v => orderKey u < orderKey v) := by
  rw [rows,List.pairwise_map]
  exact (Finset.univ : Finset (Key old D)).sortedLT_sort.pairwise

/-- A terminal mask selects exactly its eligible sorted cable list from the
static rectangle. Width zero and unused old cable slots require no exceptions. -/
theorem filtered {Z : Type*} (cables : List Z) (slot : Z ↪ Fin old) (d : Fin D) (src : Z → Bool)
    (p : Row old D → Bool) (hp : ∀ r, p r = true ↔ ∃ z ∈ cables, r = (slot z,d,src z))
    (hs : cables.Pairwise (fun u v => slot u < slot v)) :
    (rows old D).filter p = cables.map fun z => (slot z,d,src z) := by
  let f (z : Z) : Row old D := (slot z,d,src z)
  have hright : (cables.map f).Pairwise (fun u v => orderKey u < orderKey v) := by
    rw [List.pairwise_map]
    exact hs.imp (fun huv => Prod.Lex.toLex_lt_toLex.mpr (Or.inl huv))
  have hleft := (sorted_rows (old := old) (D := D)).sublist (List.filter_sublist (p := p))
  have hperm : ((rows old D).filter p).Perm (cables.map f) := by
    have hl := hleft.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    have hr := hright.imp (fun h e => (ne_of_lt h) (congrArg orderKey e))
    apply (List.perm_ext_iff_of_nodup hl hr).mpr
    intro r
    simp only [List.mem_filter,mem_rows,true_and,hp,List.mem_map]
    exact ⟨fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩,fun ⟨z,hz,he⟩ => ⟨z,hz,he.symm⟩⟩
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ huv hvu => False.elim (lt_asymm huv hvu)) hleft hright hperm

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileEmit
section


/-! # Immutable profile-site blocks emitted by the intrinsic packet compiler

All static prefix rows are read from the shared relative raw operand frame.
At a terminal the dynamic hook payload follows the fixed prefix in old-cable
order. Together these are exactly the profile-site state's retained records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedHook BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] [Fintype S] {bits : P → ℕ} (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedProfileEmit := (output e p bin perm positive first q).layout
variable (a : S) {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileEmit e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileEmit e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "rel" => relativeRaw e p bin perm positive first q a edgeID portID
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID

/-- Every profile-prefix row is emitted with the same actual operands as in
the accepted intrinsic state. -/
theorem relative_profile_emitted (r : Unit ⊕ (Fin D × Bool)) :
    emitted e first rel (profileNode e r) = emitted e first raw₀ (profileNode e r) := by
  have h := funext (relative_profile_words e p bin perm positive first q a edgeID portID siteID r)
  exact congrArg (fun x => (BankJoint.rows e first (profileNode e r)).map (RecordCode.read x)) h

/-- All immutable origin rows come from the common native birth encoder. -/
theorem origin_emitted :
    emitted e first rel (.inl ()) = (originSite e p bin perm positive first q a siteID edgeID portID).rows := by
  have he := relative_profile_emitted e p bin perm positive first q a siteID edgeID portID (.inl ())
  change emitted e first rel (.inl ()) = emitted e first raw₀ (.inl ()) at he
  rw [he]
  simp [originSite,Site.rows]

/-- The retained terminal state contains the relative-operand prefix followed by
the complete physical hook block, in that order. -/
theorem terminal_emitted (names : S → ℕ) (t : Fin D × Bool) :
    emitted e first rel (.inr (.inl t)) ++ hookRows e p bin perm positive first q a siteID edgeID portID names t =
      (terminalSite e p bin perm positive first q a siteID edgeID portID names t).rows := by
  have he := relative_profile_emitted e p bin perm positive first q a siteID edgeID portID (.inr t)
  change emitted e first rel (.inr (.inl t)) = emitted e first raw₀ (.inr (.inl t)) at he
  rw [he]
  simp [terminalSite,Site.rows]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedHookSavedBlock
section


/-! # Complete immutable terminal packet on the genuine shared population pass

The frame is chosen before the old saved layout is known. For any represented
layout, all of its active words at a terminal are precisely the fixed profile
prefix followed by the nine-word rows in the physical sparse cable order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev layoutForPackedInheritedHookSavedBlock := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedInheritedHookSavedBlock perm e p slot bin positive first q).Site → Fin C)
variable (aux : (layoutForPackedInheritedHookSavedBlock perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => layoutForPackedInheritedHookSavedBlock perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

omit [Fintype S] [Field K] [Fintype P] in
/-- All three actual cut words for every charged saved cable come from the one
public population, pool, and clipping frame on the prior sparse records. -/
theorem saved_cut (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z) (a : S)
    (z : {u : (p₀).layout.Edge // b₀ u = some a}) (b : Band D) (col : CutCircuit.Result) :
    value (fun k => cut.eval x ((old₀ z.val,b),col,k)) =
      col.read (descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z b) := by
  let u := (Names.denseSlot p.layout slot).symm z.val
  have hu : bin u = some a := z.property
  have hr := CutCircuit.live_charged p.layout slot bin perm m (fun a => (binCode a).val) u a hu b
  let z' : {z : (p₀).layout.Edge // b₀ z = some a} := ⟨(Names.denseSlot p.layout slot) u,by
    change bin ((Names.denseSlot p.layout slot).symm ((Names.denseSlot p.layout slot) u)) = _
    rw [Equiv.symm_apply_apply]; exact hu⟩
  have hz : z' = z := Subtype.ext ((Names.denseSlot p.layout slot).apply_symm_apply z.val)
  have h : CutCircuit.liveDescriptor p.layout slot bin perm m (fun a => (binCode a).val) u b =
      descriptor (p₀).layout b₀ perm m (fun a => (binCode a).val) z' b := hr
  rw [hz] at h
  exact (hc p.layout bin slot x hpop htotal hwidth u b col).trans (congrArg col.read h)

/-- The whole field-word list of the saved terminal, supplied by the immutable
birth packet compiler and its shared live hook frame. -/
theorem saved_terminal_records (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (emitted e first (relativeRaw e p₀ b₀ perm or₀ first q a eID portID) (.inr (.inl t))).map Packet.record ++
      (eligible p₀ b₀ perm a t.1).map (fun z => payload (native e seed F counts cut occupied) x
        (old₀ z.val,t.1,decide (or₀ z.val = t.2))) =
      (terminalSite e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).rows.map Packet.record := by
  have hp := terminal_payloads e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep room
    (fun a => (binCode a).val) a t hone hcount (fun z col =>
      saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit
  let pre := emitted e first (relativeRaw e p₀ b₀ perm or₀ first q a eID portID) (.inr (.inl t))
  have he := terminal_emitted e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t
  exact (congrArg (pre.map Packet.record ++ ·) hp).trans
    ((List.map_append (f := Packet.record)).symm.trans (congrArg (List.map Packet.record) he))

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenHookTape
section


/-! # Frozen-tape schema of the immutable terminal hooks

The fixed rectangle carries the true enable, stable owner, and all nine scalar
fields of the native equality row. Its two bit addresses are tagged for later
cell-local relocation. Grouping by a terminal recovers its saved hook rows in
public old-cable order, with no records for old sites, origins, or paid boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile InheritedHook BankSite BankJoint BankPacket CellSparse
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical FrozenTape
open scoped Classical

variable {D old w d : ℕ}

/-- The two base addresses, at ordinals three and six, move with their owning site. -/
def tags : List Kind := [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- Frozen payload pin indexed by the reserved row, one of nine scalar fields, and its bit. -/
abbrev Data (old D w : ℕ) := Row old D × Fin 9 × Fin w

/-- The static hook rectangle as a persistent nine-scalar tape. -/
noncomputable def schema (old D w : ℕ) : FrozenTape.Schema (Row old D) (Data old D w) :=
  ⟨rows old D,fun _ => tags,fun _ => w,fun r i j => (r,i,j)⟩

variable {σ : Type*} [Fintype σ] (f : Frame σ (Row old D × Column d w))

/-- Reordering the already emitted pins into the owner's frozen-tape interface costs no gates. -/
noncomputable def asTape : Frame σ (FrozenTape.Pins (Row old D) (Data old D w) d) :=
  f.select fun
    | .inl (r,.inl u) => (r,.inl u)
    | .inl (r,.inr j) => (r,.inr (.inl j))
    | .inr (r,i,j) => (r,.inr (.inr (i,j)))

theorem asTape_size : (asTape f).size = f.size := rfl

/-- The freeze operation retains the actual native enable and every bit of its owner key. -/
theorem asTape_owner (x : σ → Bool) (r : Row old D) :
    (asTape f).eval x (.inl (r,.inl ())) = f.eval x (r,.inl ()) ∧
      owner ((asTape f).eval x) r = value (fun j => f.eval x (r,.inr (.inl j))) := by
  simp only [asTape,FrozenTape.owner,Frame.select_eval,and_self]

/-- The physical nine words of a live native equality decode into exactly the marked record. -/
theorem read_equal (x : σ → Bool) (r : Row old D) (n span : ℕ) (p q : Port)
    (hr : ∀ j : Fin 9,value (fun k => f.eval x (r,.inr (.inr (j,k)))) =
      (Packet.record (.equal n span p q))[j.val]?.getD 0) :
    (schema old D w).read ((asTape f).eval x) r = marked (.equal n span p q) := by
  have he : (schema old D w).read ((asTape f).eval x) r =
      List.ofFn (fun j : Fin 9 => (tags[j.val],value (fun k => f.eval x (r,.inr (.inr (j,k)))))) := by
    simp only [FrozenTape.Schema.read,schema,asTape,Frame.select_eval]
    rfl
  apply he.trans
  exact (congrArg (fun g : Fin 9 → ℕ => List.ofFn fun j : Fin 9 => (tags[j.val],g j)) (funext hr)).trans rfl

private theorem collect {T U : Type*} (l : List T) (p : T → Prop) [DecidablePred p] (g : T → U) :
    (l.filterMap fun r => if p r then some (g r) else none) = (l.filter fun r => decide (p r)).map g := by
  induction l with
  | nil => rfl
  | cons r l ih => by_cases h : p r <;> simp [h,ih]

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n sites np C h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedFrozenHookTape := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedFrozenHookTape e p bin perm positive first q).Site → Fin C) (aux : (layoutForPackedFrozenHookTape e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => layoutForPackedFrozenHookTape e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
local notation3 "tape" => asTape prog
variable {x : σ → Bool} (rep : Represents (layoutForPackedFrozenHookTape e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range (outputRows e p bin perm positive first q oldEdge seed))

include rep mask in
omit [Fintype P] in
/-- Every enabled frozen hook belongs to an attained terminal site and therefore
has a true stable owner for all later rekeying steps. -/
theorem attained (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ (a : S) (t : Fin D × Bool), owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val := by
  rw [(asTape_owner prog x r).1] at active
  rw [native_enabled,mask] at active
  obtain ⟨z,hz,hsel⟩ := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
    r.1 (some (r.2.1,true))).mp active
  have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (((selected_iff (m := m) p bin perm z
    (some (r.2.1,true))).mp (hsel.mpr hk)).1)
  let a := (perm r.2.1).symm s
  have hbin : bin z = some (perm r.2.1 a) := by rw [Equiv.apply_symm_apply]; exact hs
  let z' : {z : p.layout.Edge // bin z = some (perm r.2.1 a)} := ⟨z,hbin⟩
  let t := (r.2.1,if r.2.2 then positive z else !(positive z))
  have h := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a r.2.1 z' r.2.2).1
  have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
  rw [hrow] at h
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  exact ⟨a,t,(asTape_owner prog x r).2.trans ((congrArg value (funext ho.2.1)).trans h)⟩

include rep mask in
omit [Fintype P] in
/-- A stable owner outside the actual terminal rectangle collects no hook records. -/
theorem outside (key : ℕ) (hk : ∀ a t,(terminalIndex e seed F (a,t)).val ≠ key) :
    (schema old D w).atSite ((tape).eval x) key = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro r _
  by_cases active : (tape).eval x (.inl (r,.inl ())) = true
  · obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask r active
    simp [active,he,hk]
  · simp [active]

include rep mask in
omit [Fintype P] in
/-- Each enabled owner word names a genuine site of the physical successor. -/
theorem owners (r : Row old D) (active : (tape).eval x (.inl (r,.inl ())) = true) :
    ∃ v : (G₀).Site, owner ((tape).eval x) r = (F.sites (sID v)).val := by
  obtain ⟨a,t,he⟩ := attained e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
    rep mask r active
  exact ⟨seedSite e p bin perm positive first q a (.inr (.inl t)),he⟩

include rep mask in
omit [Fintype P] in
/-- An old site, an inserted origin, or a paid site has an empty hook tape. -/
theorem at_other (v : (G₀).Site) (hv : ∀ a t,v ≠ seedSite e p bin perm positive first q a (.inr (.inl t))) :
    (schema old D w).atSite ((tape).eval x) (F.sites (sID v)).val = [] := by
  apply outside e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep mask
  intro a t h
  apply hv a t
  exact (sID).injective (F.sites.injective (Fin.ext h.symm))

include rep mask in
/-- Extracting an attained terminal by its true stable owner recovers its complete
marked hook block. The sparse-order premise holds on every saved dense layout by
`InheritedHook.eligible_sparse_order`. -/
theorem at_terminal (room : ∀ v,incoming G₀ v < 2^w) (names : S → ℕ) (a : S) (t : Fin D × Bool)
    (order : (eligible p bin perm a t.1).Pairwise (fun u v => oldEdge u.val < oldEdge v.val))
    (hone : 1 < 2^w) (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((tape).eval x) (terminalIndex e seed F (a,t)).val =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map marked := by
  let Z := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let atSlot : Z ↪ Fin old := (Function.Embedding.subtype _).trans oldEdge
  let src (z : Z) := decide (positive z.val = t.2)
  let test (r : Row old D) := (tape).eval x (.inl (r,.inl ())) = true ∧
    owner ((tape).eval x) r = (terminalIndex e seed F (a,t)).val
  let read := (schema old D w).read ((tape).eval x)
  have hp (r : Row old D) : decide (test r) = true ↔ ∃ z ∈ eligible p bin perm a t.1, r = (atSlot z,t.1,src z) := by
    rw [decide_eq_true_eq]
    have hh := terminal_rows e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux
      rep mask a t r
    unfold test
    rw [(asTape_owner prog x r).1,(asTape_owner prog x r).2]
    apply hh.trans
    exact ⟨fun ⟨z,hz⟩ => ⟨z,by simp [eligible],hz⟩,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  have hf := filtered (eligible p bin perm a t.1) atSlot t.1 src (fun r => decide (test r)) hp order
  change ((rows old D).filterMap (fun r => if test r then some (read r) else none)) = _
  refine (collect (rows old D) test read).trans ((congrArg (List.map read) hf).trans ?_)
  unfold InheritedProfile.hookRows
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  have hr := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID cell aux rep room
    names a t.1 z (src z) hcount (hcut z) hone (fit z)).2
  exact read_equal prog x (atSlot z,t.1,src z) _ _ _ _ hr

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenHookSaved
section


/-! # Physical image of the frozen hook schema on the actual dense saved run -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense := densePack p slot
noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev layoutForPackedFrozenHookSaved := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedFrozenHookSaved perm e p slot bin positive first q).Site → Fin C)
variable (aux : (layoutForPackedFrozenHookSaved perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => layoutForPackedFrozenHookSaved perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- On every actually represented old saved pack, the source order is the real
sparse cable order and the cut operands are supplied by the shared live cut pass.
The immutable hook schema recovers the complete tagged terminal block. -/
theorem saved_at_terminal (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (htotal : ∀ a,count p.layout bin a < 2^w)
    (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (rep : Represents G₀ cell aux sID eID portID F x) (room : ∀ v,incoming G₀ v < 2^w)
    (mask : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks (p₀).layout b₀ perm m a)
    (fit : ∀ z : {z : (p₀).layout.Edge // b₀ z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks (p₀).layout b₀ perm m a +
        incoming G₀ ((G₀).dst (seedHook e p₀ b₀ perm a t.1 z (decide (or₀ z.val = t.2)))) +
        count (p₀).layout b₀ (perm t.1 a) < 2^w) :
    (schema old D w).atSite ((asTape (native e seed F counts cut occupied)).eval x)
      (F.sites (sID (seedSite e p₀ b₀ perm or₀ first q a (.inr (.inl t))))).val =
      (InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID (fun a => (binCode a).val) t).map marked :=
  at_terminal e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux rep mask room
    (fun a => (binCode a).val) a t (eligible_sparse_order p bin perm slot a t.1) hone hcount
    (fun z col => saved_cut pop binCode perm cut p slot bin hc x hpop htotal hwidth _ z _ col) fit

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenHookSection
section


/-! # Executable terminal-hook section on a sewn successor

A single physical tile capacity and a bound on the predecessor's bin populations
cover every immutable profile prefix and clipped hook address, even for empty
clipped bands. The compiled tape contributes its exact hook suffix at terminals
and the empty list at all other successor sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev layoutForPackedFrozenHookSection := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (layoutForPackedFrozenHookSection perm e p slot bin positive first q).Site → Fin C)
variable (aux : (layoutForPackedFrozenHookSection perm e p slot bin positive first q).Site → ℕ)

local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => layoutForPackedFrozenHookSection perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- Actual terminal hook suffix of a sewn site, empty at each other site kind. -/
noncomputable def records (v : (G₀).Site) : List Record :=
  match v with
  | .inr ⟨a,.inr (.inl t)⟩ => InheritedProfile.hookRows e p₀ b₀ perm or₀ first q a sID eID portID
      (fun a => (binCode a).val) t
  | _ => []

/-- The numerical room shared by the main seed packet emitter and the independent
hook suffix. The latter's clipped ordinal can reach the entire original bin count. -/
noncomputable def sourceRoom (e : PaidIdentity K D m) (first : Fin D × Bool) (M B : ℕ) : ℕ :=
  BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1)+B

omit [NeZero D] in
/-- The one public numerical bound supplies both emitter fits and unit-tag room. -/
theorem sourceRoom_fits (M B : ℕ) (hf : sourceRoom e first M B < 2^w) :
    BankJoint.addressCoefficient e first*(BankCharges.bound e*M+M+1) < 2^w ∧
      BankCharges.bound e*M+M+B < 2^w ∧ 1 < 2^w := by
  have hpos : 0 < BankJoint.addressCoefficient e first := by unfold BankJoint.addressCoefficient; omega
  have hle := Nat.le_mul_of_pos_left (BankCharges.bound e*M+M+1) hpos
  unfold sourceRoom at hf
  omega

/-- One physical receipt on the genuine saved precursor and sewn successor.
Population widths, profile histogram entries, edge occupancy and stable
addresses are all observations of the concrete input assignment. -/
structure SourceData (x : σ → Bool) (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ) : Prop where
  /-- Real predecessor bin labels, occupied slots and their widths. -/
  population : PublicPopulation.Represents pop p.layout bin slot binCode x
  /-- Width of each actual old cable. -/
  widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z
  /-- Simultaneous upper bound on actual old bin populations. -/
  bins : ∀ a,count p.layout bin a ≤ B
  /-- Actual successor owner, incidence and width columns. -/
  geometry : Represents G₀ cell aux sID eID portID F x
  /-- Every successor edge and only a true successor edge is enabled. -/
  enabled : ∀ k,x (occupied k) = true ↔ k ∈ Set.range eID
  /-- Both the per-seed multiplicity and each accepted histogram component. -/
  histogram : ∀ a i,value (fun k => counts.eval x (a,i,k)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val
  /-- Expanded record capacity on each actual successor tile. -/
  capacity : ∀ c,localRecords G₀ true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
    (fun v => cell v = c) ≤ M
  /-- The fixed word width covers the intrinsic profile fields and the old clipped ordinal. -/
  room : sourceRoom e first M B < 2^w

/-- The native frozen hook program defines a physical section of the whole successor
under its actual named site embedding. -/
theorem successor_section (hc : ComputesCuts (m := m) pop binCode perm cut) (x : σ → Bool)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (data : SourceData pop binCode perm e seed F counts occupied p slot bin positive first q oldSite portID cell aux
      x prior payload M B) :
    (schema old D w).Section ((asTape (native e seed F counts cut occupied)).eval x)
      ((sID).trans (F.sites.trans Fin.valEmbedding))
      (records binCode perm e seed p slot bin positive first q oldSite portID) := by
  obtain ⟨_,room,hone⟩ := sourceRoom_fits e first M B data.room
  have hin (v : (G₀).Site) : incoming G₀ v < 2^w := by
    have h := incoming_le_cap e p₀ b₀ perm or₀ first q cell prior payload M data.capacity v
    exact h.trans_lt (by omega)
  constructor
  · intro r _ active
    exact owners e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
      data.geometry data.enabled r active
  · intro v
    change SiteShape e p₀ S at v
    rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
    · exact at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inl oldV) (by intro _ _ h; cases h)
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inl ()⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases he
    · apply saved_at_terminal pop binCode perm cut e seed F counts occupied p slot bin positive first q oldSite portID cell aux
        hc x data.population (fun b => (data.bins b).trans_lt (by omega)) data.widths data.geometry hin data.enabled
        a t hone (data.histogram a none)
      intro z
      let src := decide (or₀ z.val = t.2)
      let side := if src then or₀ z.val else !(or₀ z.val)
      have hd := (hook_fields e p₀ b₀ perm or₀ first q (fun a => (binCode a).val) a t.1 z src).2.1
      have hi := seed_slab_le e p₀ b₀ perm or₀ first q cell prior payload M data.capacity a (.inr (.inl (t.1,side)))
      have hc' : count (p₀).layout b₀ (perm t.1 a) ≤ B :=
        (CutCircuit.dense_count p.layout slot bin (perm t.1 a)).le.trans (data.bins _)
      rw [hd]
      exact (Nat.add_le_add hi hc').trans_lt room
    · apply at_other e seed F counts cut occupied p₀ b₀ perm or₀ first q oldSite old₀ portID cell aux
        data.geometry data.enabled (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩)
      intro b t h
      have he := congrArg (fun x : Σ _ : S, TemplateSite e => x.2) (Sum.inr.inj h)
      cases Sum.inr.inj he

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenVirtualSource
section


/-! # Immutable seed and hook source with literal singleton-cell metadata

Two shared Boolean literal pins name each virtual cell by its stable site
ordinal and give every auxiliary region width zero. The physical endpoint
columns and actual expanded tile records alone supply the entire virtual
owner/width input required by the seed and hook section compilers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddressCircuit CellAddressPhysical ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D s ne np C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s ne np C d k w σ) (literal : Bool → σ)

/-- The virtual fields use only the successor's actual endpoint pins and two shared literal pins. -/
noncomputable def literalFields : Fields s ne np s d d w σ where
  sites := F.sites
  cells := F.sites
  owner r j := literal ((numberWords d).symm (F.sites r) j)
  ptr := F.ptr
  edgeWidth := F.edgeWidth
  auxWidth _ _ := literal false
  portWidth := F.portWidth

variable {P : Type*} {bits : P → ℕ} (N : Network D P bits) (siteID : N.Site ↪ Fin s)
  (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype σ] in
/-- A real represented endpoint directory supplies all the virtual-cell fields in the
same Boolean assignment, even for unoccupied sparse site, wire, and exterior slots. -/
theorem literal_represents (x : σ → Bool) (hl : ∀ b,x (literal b) = b)
    (h : EndpointData N F siteID edgeID portID x) :
    Represents N siteID (fun _ => 0) siteID edgeID portID (literalFields F literal) x := by
  constructor
  · intro v
    simpa only [literalFields,Function.comp_def,hl] using value_encode (F.sites (siteID v))
  · exact h.src
  · exact h.dst
  · exact h.attach
  · exact h.edge
  · intro _; simpa only [literalFields,Function.comp_def,hl] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · exact h.port
  · exact h.edgeHole
  · intro _ _; simpa only [literalFields,Function.comp_def,hl] using OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value w
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile InheritedHook FrozenTape BankSite BankJoint BankPacket CellSparse DirectoryCircuit InheritedBank
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical

open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {ns : ℕ} (siteID : N.Site ↪ Fin ns)

/-- Increasing the per-site program metadata only increases the total expanded
records on any tested physical region. -/
private theorem fields_mono (prior payload prior' payload' : N.Site → ℕ)
    (hp : ∀ v, prior v ≤ prior' v) (hw : ∀ v, payload v ≤ payload' v) (test : N.Site → Prop) :
    localRecords N true prior payload test ≤ localRecords N true prior' payload' test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · simp only [h,ite_true,boxCost,recordCost]
    exact Nat.add_le_add (hp _) (Nat.add_le_add_left (hw _) 1)
  · simp [h]

/-- Every singleton virtual cell is contained in its actual owner's tile; a reserved
hole has no records. This applies even when many other sites share the true tile. -/
theorem virtual_capacity {T : Type*} (tile : N.Site → T) (M : ℕ) (prior payload : N.Site → ℕ)
    (cap : ∀ t,localRecords N true prior payload (fun v => tile v = t) ≤ M) (r : Fin ns) :
    localRecords N true prior payload (fun v => siteID v = r) ≤ M := by
  by_cases hr : r ∈ Set.range siteID
  · obtain ⟨v,rfl⟩ := hr
    exact (OAI.Computability.BorderVNP.Epoch.localRecords_mono N true prior payload (fun u hu => congrArg tile (siteID.injective hu))).trans (cap (tile v))
  · have empty (v : N.Site) : siteID v ≠ r := fun h => hr ⟨v,h⟩
    simp [localRecords,testedWidth,empty]

variable {m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits)) (perm : Fin D → Equiv.Perm S)
variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ) (literal : Bool → σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old) (bin : p.layout.Edge → Option S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev layoutForPackedFrozenVirtualSource := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
local notation3 "p₀" => dense p slot
local notation3 "b₀" => which p slot bin
local notation3 "old₀" => priorID p slot
local notation3 "or₀" => orient p slot positive
local notation3 "G₀" => layoutForPackedFrozenVirtualSource perm e p slot bin positive first q
local notation3 "sID" => siteRows e p₀ oldSite seed
local notation3 "eID" => outputRows e p₀ b₀ perm or₀ first q old₀ seed

/-- The per-site fields used by the seed packet compiler are covered by the
genuine inherited and newly paid record fields of the geometric successor. -/
theorem successor_capacity {T : Type*} (tile : (G₀).Site → T) (prior payload : (p₀).layout.Site → ℕ) (M : ℕ)
    (cap : ∀ t, localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M) :
    ∀ r,localRecords G₀ true (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks (p₀).layout b₀ perm m z.1) (q z.1).val z.2))
      (fun v => sID v = r) ≤ M := by
  apply virtual_capacity G₀ sID tile M
  intro t
  apply (fields_mono G₀ _ _ _ _ ?_ ?_ _).trans (cap t)
  · rintro (oldV | ⟨a,v⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
  · rintro (oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩)
    · exact Nat.le_add_right _ _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- The actual endpoint directory and true expanded physical tile cap give
the complete seed/hook receipt using only shared literal pins for virtual
ownership and auxiliary widths. -/
theorem virtualSourceData {T : Type*} (tile : (G₀).Site → T) (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (prior payload : (p₀).layout.Site → ℕ) (M B : ℕ)
    (hpop : PublicPopulation.Represents pop p.layout bin slot binCode x) (widths : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (bins : ∀ a,count p.layout bin a ≤ B) (ends : Views.EndpointData G₀ F sID eID portID x)
    (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (blocks (p₀).layout b₀ perm m a) (q a).val)
    (cap : ∀ t,localRecords G₀ true (nextPrior e p₀ b₀ perm or₀ first q prior)
      (nextPayload e p₀ b₀ perm or₀ first q payload) (fun v => tile v = t) ≤ M)
    (room : sourceRoom e first M B < 2^w) :
    SourceData pop binCode perm e seed (Views.literalFields F literal) counts occupied p slot bin positive first q
      oldSite portID sID (fun _ => 0) x prior payload M B :=
  ⟨hpop,widths,bins,Views.literal_represents F literal G₀ sID eID portID x lit ends,enabled,hist,
    successor_capacity perm e seed p slot bin positive first q oldSite tile prior payload M cap,room⟩

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0052a
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenBirthSection
section
/-! # Main birth section at the actual coded directory keys

The directory's static injection can assign an arbitrary binary key to each
physical row. The owner circuit emits that key directly, and the same field
pins still give the true main birth section in source order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} [Fintype S] {n s d w : ℕ} (seed : S ↪ Fin n) (code : Fin (siteCapacity e s n) ↪ Fin (2^d))
    {σ : Type*} [Fintype σ] (packet : Frame σ (S × Output e first × Fin w))

noncomputable def codedLiteral (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm (code (slot e seed s r.1)) b

/-- Constant directory keys and direct wiring of the already compiled seed
packet words. The source packet frame is shared by all the output rows. -/
noncomputable def codedFrame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (codedLiteral e first seed code r.1 r.2)
  parallelFrame keys packet

/-- A constant flag and fixed-width key for each native row. -/
theorem codedFrame_size : (codedFrame e first seed code packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (codedLiteral e first seed code r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold codedFrame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

private theorem coded_active (x : σ → Bool) (r : Row e first S) :
    (codedFrame e first seed code packet).eval x (.inl (r,.inl ())) = true := by
  simp [codedFrame,codedLiteral,StatementCircuit.Expr.eval]

/-- This row's enable and owner name are the actual ones in the physical directory. -/
theorem coded_owner (x : σ → Bool) (r : Row e first S) :
    owner ((codedFrame e first seed code packet).eval x) r = (code (slot e seed s r.1)).val := by
  simp [owner,codedFrame,codedLiteral,StatementCircuit.Expr.eval,value_encode]

private theorem coded_at (x : σ → Bool) (key : Fin (siteCapacity e s n)) :
    (schema e first S w).atSite ((codedFrame e first seed code packet).eval x) (code key).val =
      (schema e first S w).atSite ((frame (d := d) e first seed s packet).eval x) key.val := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  rw [Schema.atSite,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  have h : (schema e first S w).read ((codedFrame e first seed code packet).eval x) r =
      (schema e first S w).read ((frame (d := d) e first seed s packet).eval x) r := by
    simp only [Schema.read,codedFrame,frame,parallelFrame_eval_inr]
  simp only [coded_active,active,coded_owner,owner_value e first seed s packet fit,true_and,Fin.val_inj,
    code.injective.eq_iff,h]

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The immutable seed packets form the exact main section on all real sewn
sites, with no live owner outside the directory's physical image. -/
theorem successor_section (x : σ → Bool)
    (words : ∀ a (z : Output e first), value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edgeID portID)
        z.1))[z.2.val]?.getD 0) :
    (schema e first S w).Section ((codedFrame e first seed code packet).eval x)
      ((siteRows e p oldSite seed).trans (code.trans Fin.valEmbedding))
      (birthRows e p bin perm positive first q edgeID portID) := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  constructor
  · intro r _ _
    exact ⟨.inr ⟨r.1.1,r.1.2⟩,coded_owner e first seed code packet x r⟩
  · rintro (v|⟨a,v⟩)
    · exact (coded_at e first seed code packet x _).trans (at_old e first seed s packet fit x p oldSite v)
    · exact (coded_at e first seed code packet x _).trans
        (at_seed e first seed s packet fit x _ words a v)

section Compile

variable {k u C h : ℕ} (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A single finite circuit, chosen before the geometry and histogram, realizes
the complete main section at the keys stored in the actual public field frame. -/
theorem exists_mainSection (hm : 0 < m) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d),
      f.size ≤ Fintype.card (Row e first S)*(1+d) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (schema e first S w).Section (f.eval x) (site.trans (F.sites.trans Fin.valEmbedding))
            (birthRows e p bin perm positive first q edge portID) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨codedFrame e first seed F.sites packets,
    (codedFrame_size e first seed F.sites packets).trans (Nat.add_le_add_left hsize _),?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
  exact successor_section e first seed F.sites packets p bin perm positive q oldSite edge portID x
    (hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room)

end Compile

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeProgram
section
/-! # Shared-input record emitter of one selected shortening node

The predecessor array, clipped band fields, current count array and next cable
directory all occur as fixed wire names. The new layer, seed checks and hook
suffix are generated by their actual gate lists on that same assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

noncomputable def layer := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose
noncomputable def birth := (Birth.exists_mainSection e first seed newF counts hm).choose
noncomputable def hook := HookTape.asTape (InheritedHook.native e seed newF counts cut successor)

local notation3 "lf" => layer e oldF newF cut work extent occupied ports successor
local notation3 "bf" => birth e first hm seed newF counts
local notation3 "hf" => hook e seed newF cut counts successor

/-- The actual four-way chronological node frame, with the selected three physical
writers fixed before any represented input network or histogram is specified. -/
noncomputable def frame := nodeFrame carried lf bf hf

/-- The carried and the three newly emitted public row rectangles. -/
noncomputable def schema (old np w : ℕ) := nodeSchema S (LayerRows.schema old D np w) (Birth.schema e first A w)
  (HookTape.schema old D w)

/-- Complete size bound of the uniform node emitter, charging every actual gate list. -/
theorem frame_size : (frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).size ≤
    carried.size +
      ((LayerRows.budget e oldF newF cut work extent + lookupCost s (Fintype.card (Layer.Row old D np)) d d') +
      ((Fintype.card (Birth.Row e first A)*(1+d') + (counts.size+(Views.frame newF).size+6+
          Fintype.card A*((InheritedProfile.adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e +
            BankJoint.nodes e first)*(100*(w+1)^2)))) +
        (counts.size+PackedDeckScore.queryCost (PackedDeckScore.batchBits (A × (Fin D × Bool)) (InheritedHook.Row old D)) d' w+
         cut.size+(Views.frame newF).size+1+Fintype.card (InheritedHook.Row old D)*(InheritedHook.nodes e*(100*(w+1)^2))))) := by
  simp only [frame,nodeFrame_size]
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.1
  have hb := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.1
  have hh := InheritedHook.native_size e seed newF counts cut successor
  rw [show (hf).size = (InheritedHook.native e seed newF counts cut successor).size from rfl]
  exact Nat.add_le_add_left (Nat.add_le_add hl (Nat.add_le_add hb hh)) _

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev packed := densePack p slot
noncomputable abbrev labels := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
noncomputable abbrev G := (output e (packed p slot) (labels p slot bin) perm (orient p slot positive) first q).layout
variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 "p₀" => packed p slot
local notation3 "bin₀" => labels p slot bin
local notation3 "or₀" => orient p slot positive
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "sID" => siteRows e p₀ siteID seed
local notation3 "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed
local notation3 "name₀" => (fun a => (code a).val)
local notation3 "key" => (sID).trans (newF.sites.trans Fin.valEmbedding)
local notation3 "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

include cuts in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exact ordered tape installed by this frame at every physical site of the selected
successor. The three fresh sections follow from true geometry, old populations, accepted
counts and measured cell loads. -/
theorem image (x : σ → Bool) (M U : ℕ)
    (h : HookTape.SourceData pop code perm e seed newF counts successor p slot bin positive first q siteID portID cell aux
      x prior payload M U)
    (hc : S.Section (carried.eval x) key (carriedRows e p₀ states))
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (payloads : ∀ v, (states v).work ≤ payload v)
    (tileCap : ∀ t, localRecords (G e first perm p slot bin positive q) true
      (nextPrior e p₀ bin₀ perm or₀ first q prior) (nextPayload e p₀ bin₀ perm or₀ first q payload)
      (fun v => cell v = t) < 2^w)
    (used : ∀ i,x (occupied i) = true ↔ i ∈ Set.range oldID) (hp : ∀ i,ports i = true ↔ i ∈ Set.range portID)
    (name : A → ℕ := name₀) :
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut counts work extent occupied ports successor).eval x) key
      (roundSites e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name)) := by
  have hU : U < 2^w := (Nat.le_add_left _ _).trans_lt h.room
  have hr := LayerRows.saved_inputs e oldF newF cut work extent successor p slot bin perm positive first q siteID portID
    seed states prior payload pop code cuts name x h.population (fun a => (h.bins a).trans_lt hU) h.widths previous
    (Views.EndpointData.of_rep _ _ _ _ _ h.geometry) hw he h.enabled hin payloads cell tileCap
  have hl := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose_spec.2
    p₀ bin₀ perm name or₀ first q siteID oldID portID seed states prior payload x hr used hp
  have layerOk := LayerRows.successor_section e newF p₀ siteID seed ((lf).eval x)
    (fun v => ((pieces name) v).map (Slice.record (states v))) (by simpa only [layer,List.map_map,Function.comp_def] using hl)
  have birthOk := (Birth.exists_mainSection e first seed newF counts hm).choose_spec.2
    p₀ bin₀ perm or₀ q siteID oldID portID cell aux x h.geometry h.histogram prior payload M h.capacity
    (HookTape.sourceRoom_fits e first M U h.room).1
  have hookOk := HookTape.successor_section pop code perm cut e seed newF counts successor p slot bin positive first q
    siteID portID cell aux cuts x prior payload M U h
  have records : HookTape.records code perm e seed p slot bin positive first q siteID portID =
      terminalRows e p₀ bin₀ perm or₀ first q name sID eID portID := by
    funext v
    change SiteShape e p₀ A at v
    rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩ <;> rfl
  rw [records] at hookOk
  exact node_image_key e p₀ bin₀ perm or₀ first q name position sID eID portID states (pieces name) S
    (LayerRows.schema old D np w) (Birth.schema e first A w) (HookTape.schema old D w)
    carried lf bf hf key x hc layerOk birthOk hookOk

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeEnumeration
section
/-! # Changing the enumeration used by the physical frozen writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.SeedIntervals StaticRows DirectoryCircuit CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K]
    {e : PaidIdentity K D m} {first : Fin D × Bool} {hm : 0 < m}
    {A : Type} {left right : Fintype A} {seed : A ↪ Fin n}
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {S : Schema R B}
    {carried : Frame σ (Pins R B d')} {oldF : Fields s old np C d k w σ}
    {newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ}
    {cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)}
    {work extent : Fin s → Fin w → σ} {before : Fin old → σ} {used : Fin np → Bool}
    {after : Fin (edgeCapacity e old n) → σ} {x : σ → Bool} {V : Type*} {key : V ↪ ℕ} {states : V → Site}

/-- A count frame at the specified seed enumeration. Its wires keep their original names. -/
abbrev CountFrame {A σ : Type*} [Fintype σ] (f : Fintype A) (j w : ℕ) : Type _ := by
  letI := f
  exact Frame σ (A × Option (Fin j) × Fin w)

/-- The numerical rows and chronological order of the native node agree
when the same count gates are viewed with either seed enumeration. -/
theorem image_enumeration {l : CountFrame (σ := σ) left e.count w} {r : CountFrame (σ := σ) right e.count w}
    (counts : HEq l r)
    (image : letI := left
      (schema e first (A := A) S old np w).Image
        ((frame e first hm seed carried oldF newF cut l work extent before used after).eval x) key states) :
    letI := right
    (schema e first (A := A) S old np w).Image
      ((frame e first hm seed carried oldF newF cut r work extent before used after).eval x) key states := by
  have same : left = right := Subsingleton.elim _ _
  subst right
  cases counts
  exact image

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenVirtualStage
section
/-! # Real normalized-stage record and public endpoint inputs for the virtual source

Each selected normalized combining stage obtains its expanded singleton cap from
the children's true geometric record-factor certificate. Its public predecessor
receipt supplies the old bins and widths, and its successor endpoint directory
supplies the actual fixed virtual-site pointers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Epoch Epoch.Round
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
abbrev Seed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin s.rowCount) σ bbits w) (col : Columns σ s.rowCount D w)
variable (code : Seed I Bin d' ↪ Fin (2^bbits)) (seed : Seed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e s.rowCount n) → SiteShape e s.input (Seed I Bin d'))
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e s.rowCount n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (Seed I Bin d' × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e s.rowCount n) → σ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 "eID" => outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding
local notation3 "G₀" => (s.result e q).pack.layout

/-- The true per-stage certificate and old child bounds give the whole singleton-cell
source receipt. All current owner and auxiliary-width fields use only two literal pins. -/
theorem frozenVirtualSourceData (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (old : Ready e pop col code seed (raw child) s.bin s.positive oldSite s.slot dummy x)
    (ends : Views.EndpointData G₀ F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    {factor T B : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (pool : ∀ a,count s.input.layout s.label a ≤ B)
    (room : HookTape.sourceRoom e (0,false) (loadMultiplier e*factor*k*T) B < 2^w) :
    HookTape.SourceData pop code s.perm e seed.toEmbedding (Views.literalFields F literal) counts occupied
      (raw child) s.slot s.bin s.positive (0,false) q oldSite portID sID (fun _ => 0) x
      (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) (loadMultiplier e*factor*k*T) B := by
  have cap := s.bankRecordData_within e q data cert true T hT childCap
  refine HookTape.virtualSourceData pop code s.perm e seed.toEmbedding F literal counts occupied
    (raw child) s.slot s.bin s.positive (0,false) q oldSite portID
    (fun v => productAddress d' ((s.result e q).site v)) x lit _ _ _ B old.population old.widths ?_
    ends enabled hist ?_ room
  · intro a
    exact (CutCircuit.dense_count (raw child).layout s.slot s.bin a).symm.le.trans (pool a)
  · intro t
    exact (Nat.le_add_left _ 1).trans (cap t)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSelectedNodeCost
section
/-!
# Size of a selected combining node

The selector, the dense successor directory, the conjunction of child flags,
and every physical histogram input fit one linear row-count factor times a
polynomial in the address length. The coefficients depend on the prepared
stage and on the permitted polynomial payload width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SelectedNodeCost

open Cover Cover.Frame Cover.AddressCircuit Hecke Crossing Epoch Shortening Catalog StaticRows
open PreparedBins Framed PublicSegments PublicRelative PublicPopulation PublicParallel
open Packing DirectoryCircuit PublicDirectory BankCircuit VPVNP.VerifierNetwork PublicDenseReceipt
open BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- The exact post-selection summand in the gate bound of `selectedReceipt_frames`. -/
def backend (bins bank q n C p F s k V E seeds d l : ℕ) : ℕ :=
  (1 + k*E*(C*(d+1)^p) + k*E*Nat.clog 2 bins*(2*bins+1) + 1) +
    seeds*(bank + 90*q*(d+2*n+1)) + (k*V+k*E+seeds+1)*F*l^s

private theorem lane {r R L p e x b : ℕ} (c : ℕ) (hr : r ≤ R) (hL : 1 ≤ L)
    (hx : x ≤ b*L) (hp : p ≤ e) :
    r*c*x^p ≤ (R*L^e)*(c*b^p) := by
  calc
    _ ≤ R*c*(b*L)^p := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) (Nat.pow_le_pow_left hx _)
    _ = (R*L^p)*(c*b^p) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL hp))

/-- The front-end bound and the actual directory callback yield one joint
budget, including the tree conjunction cost and the exact number of guessed
histogram bits. The selected backend word bound is large enough for both its
address key and its paid-count key. -/
theorem bound_le (a : FrontCosts) (kinds bins bank terms q n G g C p F s : ℕ) :
    ∃ A e : ℕ, ∀ (k V E w data lev d vol T seeds : ℕ),
      k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) → lev+1 ≤ Nat.clog 2 vol+2 →
      lev+1 = d+2*n → data ≤ G*(lev+1+2*n+1)^g → seeds = vol*bins →
      ∃ l : ℕ, d+1 ≤ l ∧
        Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l ∧
        a.bound k V E w data kinds q (lev+1) n vol T +
          backend bins bank q n C p F s k V E seeds d l + (2*k+4) + seeds*terms*w ≤
          (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^e := by
  obtain ⟨A₀,e₀,front⟩ := a.bound_le kinds q n G g
  let B := Nat.clog 2 (bins+1) + Nat.clog 2 bins + Nat.clog 2 (terms+1) + 360*q + 10
  let e := max e₀ (max p (max s 1))
  let A := A₀ + C*4^p + Nat.clog 2 bins*(2*bins+1) + bank+360*q + F*B^s + terms + 8
  refine ⟨A,e,?_⟩
  intro k V E w data lev d vol T seeds hv hr hw hdepth hlevel hdata hs
  let L := Nat.clog 2 (T+vol+2)+1
  let R := k*V+2*(k*E)+k*(vol+1)+seeds+1
  let U := R*L^e
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have h1 : 1 ≤ e := by dsimp [e]; omega
  have hp : p ≤ e := by dsimp [e]; omega
  have hs' : s ≤ e := by dsimp [e]; omega
  have hfront := front k V E w data (lev+1) vol T hv hr hw hdepth hdata
  have hR : 1 ≤ R := Nat.le_add_left _ _
  have hRU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL)
  have hrows : k*E ≤ R := by dsimp [R]; omega
  have hseeds : seeds ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hfront' : a.bound k V E w data kinds q (lev+1) n vol T ≤ U*A₀ := by
    have hx : k*V+2*(k*E)+k*(vol+1)+1 ≤ R := by dsimp [R]; omega
    have hy := Nat.mul_le_mul_right A₀ (Nat.mul_le_mul hx
      (Nat.pow_le_pow_right hL (le_max_left e₀ (max p (max s 1)))))
    apply hfront.trans
    simpa only [U,e,L,Nat.mul_right_comm _ A₀] using hy
  have hbits : w ≤ L := hw.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hlogvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdeep : d+2*n+1 ≤ 4*L := by dsimp [L]; omega
  have hd : d+1 ≤ 4*L := by omega
  have hkey : keyWidth q (d+2*n) ≤ 360*q*L := by
    change q*(30*(d+2*n+1)*3) ≤ _
    calc
      _ = 90*q*(d+2*n+1) := by ring
      _ ≤ 90*q*(4*L) := Nat.mul_le_mul_left _ hdeep
      _ = _ := by ring
  have hsort : Nat.clog 2 (seeds+k*E) ≤ Nat.clog 2 (bins+1)+L := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hcap : seeds+k*E ≤ (bins+1)*(T+vol+2) := by rw [hs]; nlinarith only [hr]
    exact hcap.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))))
  have hbank := Nat.le_mul_of_pos_right (Nat.clog 2 bins) hL
  have hterms := Nat.le_mul_of_pos_right (Nat.clog 2 (terms+1)) hL
  have hsort' := Nat.le_mul_of_pos_right (Nat.clog 2 (bins+1)) hL
  let l := B*L
  have hbackend :
      d+1 ≤ l ∧ Nat.clog 2 (seeds+k*E)+(Nat.clog 2 bins+keyWidth q (d+2*n))+w+1 ≤ l ∧
        w+Nat.clog 2 (terms+1)+1 ≤ l := by
    simp only [l,B,Nat.add_mul]
    omega
  refine ⟨l,hbackend.1,hbackend.2.1,hbackend.2.2,?_⟩
  have hreader := lane C hrows hL hd hp
  have hbin := Nat.mul_le_mul_right (Nat.clog 2 bins*(2*bins+1)) (hrows.trans hRU)
  have hseed := Nat.mul_le_mul_right bank (hseeds.trans hRU)
  have hcoord := lane (90*q) hseeds hL hdeep h1
  have hbe : k*V+k*E+seeds+1 ≤ R := by dsimp [R]; omega
  have htable := lane F hbe hL (show l ≤ B*L from le_rfl) hs'
  have hwords := lane terms hseeds hL (show w ≤ 1*L by simpa using hbits) h1
  simp only [pow_one, Nat.mul_one] at hcoord hwords
  change _ ≤ U*_ at hreader hcoord htable hwords
  have hflags := hk.trans hRU
  have hunit := hR.trans hRU
  calc
    _ ≤ U*A := by
      unfold backend
      dsimp only [A]
      nlinarith only [hfront',hreader,hbin,hseed,hcoord,htable,hwords,hflags,hunit]
    _ = _ := by dsimp only [U,R,L]; ring

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)

set_option maxHeartbeats 2100000 in
/-- An actual selected frame with its gate, validity-flag and count-input
budget. Its full receipt for the physical successor is retained. The choice
of the frame precedes the expanded bound `T`, so one can use any such bound,
including an exponential of the word length. -/
theorem selectedReceipt_envelope (hm : 0 < m) (G g : ℕ) :
    ∃ P₀ cut A p : ℕ, 0 < P₀ ∧
      ∀ {P : Type} {bits : P → ℕ} (lev d k : ℕ) (_ : src.floor ≤ lev) (_ : 1 ≤ d)
        (level : lev+1 = d+2*src.word) (hk : 0 < k) (_ : cut ≤ lev+1+2*src.word)
        {Data : Type} [Fintype Data] (V E seeds W w : ℕ)
        (field : FieldBit (↥S) (Cube D) (lev+2*src.word+1) → Data)
        (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds),
        let vol := Fintype.card (Cube D → Deck (lev+1))
        P₀ < 2^w → W < 2^w → packRunWidth vol P₀ k W ≤ w →
        k*V ≤ 2^w → seeds ≤ 2^w → siteCapacity e (k*V) seeds ≤ 2^w →
        edgeCapacity e (k*E) seeds ≤ 2^w → Nat.clog 2 (widthMultiplier e*(k*W)+1) ≤ w →
        ∃ f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (Seed src.bins lev) e.count w)
          (Result src.bins e d src.word k V E seeds w),
          (∀ T : ℕ, k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
            Fintype.card Data ≤ G*(lev+1+2*src.word+1)^g →
            f.size + (2*k+4) + Fintype.card (Words (Seed src.bins lev) e.count w) ≤
              (k*V+2*(k*E)+k*(vol+1)+seeds+1)*A*(Nat.clog 2 (T+vol+2)+1)^p) ∧
          ∀ (child : Fin k → PlacedPack D P bits K (Cube D) (lev+2*src.word))
            (site : ∀ i, (child i).pack.layout.Site ↪ Fin V) (row : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
            (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
            (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
            (∀ i, Catalog.PlacedAt S h (child i)) →
            (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (row i)) →
            (∀ i, SegmentReady S (child i).pack.layout (site i) (row i) (dummy i) (child i).site field
              (child i).charged (fun j => x (i,.inr j))) →
            (∀ i, (∑ c, (child i).pack.layout.width c) ≤ W) →
            NodeReads src level hk seed child site row dummy x f := by
  obtain ⟨P₀,cut,a,C,b,F,s,hP,build⟩ := selectedReceipt_frames src hm
  let q := Fintype.card (Cube D)
  let bins := Fintype.card src.bins.Bin
  let bank := (sitePattern (n := src.word) src.bins).bins
  obtain ⟨A,p,cost⟩ := bound_le a (Fintype.card src.bins.types) bins bank e.count q src.word G g C b F s
  refine ⟨P₀,cut,A,p,hP,?_⟩
  intro P bits lev d k hd hpos level hk hcut Data instData V E seeds W w field seed vol den fits run hv hn hs he hw
  obtain ⟨f,gate,read⟩ := build (P := P) (bits := bits) lev d k hd hpos level hk hcut V E seeds W w
    field seed den fits run hv hn hs he hw
  refine ⟨f,?_,read⟩
  intro T hV hE width data
  have hdepth := depth_le_clog_tiles (Cube D) (lev+1)
  have hseed : Fintype.card (Seed src.bins lev) = seeds := by
    simpa only [Fintype.card_fin] using Fintype.card_congr ((seedLevel level).trans seed)
  have hvol : seeds = vol*bins := by simpa only [Seed,Fintype.card_prod] using hseed.symm
  have words : Fintype.card (Words (Seed src.bins lev) e.count w) = seeds*e.count*w := by
    simp only [Words,Fintype.card_prod,Fintype.card_fin,hseed,Nat.mul_assoc]
  obtain ⟨l,hd',hkey,hterms,ineq⟩ := cost k V E w (Fintype.card Data) lev d vol T seeds hV hE width
    hdepth level data hvol
  have hg := gate T l hE width hd' hkey hterms
  rw [words]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hg (2*k+4)) _).trans ineq

end Packing.SelectedNodeCost

end BorderVNP
end Computability
end OAI
end
end
end
