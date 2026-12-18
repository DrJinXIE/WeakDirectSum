module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G058
public import OAI.Compact.P120
public import OAI.Fused.W0106
public import OAI.Compact.P129
public import OAI.Fused.W0094
public import OAI.Grouped.G040
public import OAI.Grouped.G053
public import OAI.Grouped.G052
public import OAI.Grouped.G031
public import OAI.Fused.W0085
public import OAI.Grouped.G045
public import OAI.Grouped.G048
public import OAI.Fused.W0084
public import OAI.Compact.P118
public import OAI.Grouped.G060
public import OAI.Fused.B0358
public import OAI.Grouped.G056
public import OAI.Grouped.G051
public import OAI.Grouped.G021
public import OAI.Fused.W0111
public import OAI.Grouped.G047
public import OAI.Grouped.G057
public import OAI.Fused.W0086
public import OAI.Fused.W0108
public import OAI.Compact.P122
public import OAI.Grouped.G035

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0116
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedNativeSources
section
/-! # Restoring the native source and its certified report and geometry together -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)

set_option maxHeartbeats 900000 in
/-- Retain the exact data chosen at the routed report and the evidence about
its marker rows, signed private width and published report. This operation is
defined on every original bare visit, including arbitrarily chosen reports. -/
noncomputable def PreparedHistoryDecoder.issuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (z : Bare) : Σ source : Inputs(z), Data z source :=
  decoder.issuedNative routed (fun a => Σ source : Inputs(a), Data a source) make z

/-- At a source tuple, all the original sparse inputs and the proofs about
the actual geometric arrays are recovered at once. -/
theorem PreparedHistoryDecoder.issuedSources_routed
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (f : Issued) : decoder.issuedSources routed Data make (front(f)) = make f :=
  decoder.issuedNative_routed routed (fun a => Σ source : Inputs(a), Data a source) make f

set_option maxHeartbeats 900000 in
/-- On the positive jointly supported part, the same family of inputs is
available before choosing a private continuation. The retained certificate
is indexed by these precise inputs and their reached team memories. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedSources
    (Data : (z : Bare) → (Inputs(z)) → Type*)
    (make : ∀ f : Issued, Σ source : Inputs(front(f)), Data (front(f)) source)
    (x : {ext // PositiveExterior G args pin w ext ∧ active ext})
    (p : PinStart.JointPrefix id (fun u => (B ⟨x.val,x.property.1⟩ u).start)) :
    let z : Bare := ⟨⟨x.val,x.property.1⟩,p⟩
    Σ source : Inputs(z), Data z source :=
  decoder.issuedSources routed Data make ⟨⟨x.val,x.property.1⟩,p⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedIssuedFacts
section
/-! # The issued-source observations on the positive continuation's actual prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)


variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

/-- On the actual all-team pre-call tuple for any proposed report, the decoded
source index is that very proposal, after dropping the derived support proof. -/
theorem PreparedHistoryDecoder.issued_on_positive_prefix (f : Issued) :
    let s := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨s.1.val,s.1.property.1⟩,s.2⟩
    decoder.issuedEquiv routed z=f := by
  intro s z
  have pre := decoder.supported_bare_symm SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw
    size base fit B routed limit burst privateSize next f
  have original : z=(decode).symm f := pre
  change (decode) z=f
  rw [original,Equiv.apply_symm_apply]

/-- Keep a source-indexed certificate while reindexing authentic sparse tables
from the original routed prefix. The recovered evidence belongs to exactly the
same report and native source at which the private continuation will read. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedFacts
    (Fact : Issued → (z : Bare) → Inputs(z) → Type*)
    (actual : ∀ f : Issued, Σ native : Inputs(front(f)), Fact f (front(f)) native)
    (f : Issued) :
    let data := fun (z : Bare) (s : Inputs(z)) => Fact (decoder.issuedEquiv routed z) z s
    let make : ∀ g : Issued, Σ n : Inputs(front(g)), data (front(g)) n := fun g =>
      ⟨(actual g).1,(congrArg (fun h => Fact h (front(g)) (actual g).1)
        ((decoder.issuedEquiv routed).apply_symm_apply g).symm).mp (actual g).2⟩
    let orig := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨orig.1.val,orig.1.property.1⟩,orig.2⟩
    let sampled := decoder.supportedIssuedSources routed data make orig.1 orig.2
    Fact f z sampled.1 := by
  intro data make orig z sampled
  exact (congrArg (fun g => Fact g z sampled.1)
    (decoder.issued_on_positive_prefix routed limit burst privateSize next f)).mp sampled.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedFactFamily
section
/-! # The native source family retained together with its issued facts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)



set_option maxHeartbeats 1200000 in
/-- Select the booted native source from the same original packet that retains
the owner and placement evidence. This family is available before continuing. -/
noncomputable def PreparedHistoryDecoder.issuedNativeFamily
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) : NativeSources id B :=
  let data := fun (z : Bare) (ss : Inputs(z)) => record (decoder.issuedEquiv routed z) z ss
  let make : ∀ f : Issued, Σ ns : Inputs(front(f)), data (front(f)) ns := fun f =>
    ⟨(packet f).1,(congrArg (fun g => record g (front(f)) (packet f).1)
      ((decoder.issuedEquiv routed).apply_symm_apply f).symm).mp (packet f).2⟩
  fun x p => (decoder.supportedIssuedSources routed data make x p).1

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 1400000 in
/-- Recover the simultaneous stored data on the very same native family at
every selected supported positive prefix. -/
noncomputable def PreparedHistoryDecoder.issuedFamilyFacts
    (record : Issued → (z : Bare) → Inputs(z) → Type*)
    (packet : ∀ f : Issued, Σ native : Inputs(front(f)), record f (front(f)) native) (f : Issued) :
    let a := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨a.1.val,a.1.property.1⟩,a.2⟩
    record f z (decoder.issuedNativeFamily routed record packet a.1 a.2) :=
  decoder.supportedIssuedFacts routed limit burst privateSize next record packet f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedLeadDigits
section
/-! # Lead pin digits on the fixed source decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)


/-- The prepared source inverse recovers the original lead pin on every
reported tuple. The physical lead reader uses precisely this vector when
it signs the terminal packet for a guarded completion. -/
theorem PreparedHistoryDecoder.supportedLeadDigits (f : Issued) :
    let found := decoder.supported limit burst privateSize next Route Report routed
    let z := found.val.symm f
    List.ofFn (z.2 0).1=List.ofFn ((G.jointGuess (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase)).symm f.1 0) := by
  obtain ⟨i,q,v,c,a⟩ := f
  exact (((decoder.supported limit burst privateSize next Route Report routed).property i q v c a).2 0).2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedObservedFields
section
/-! # The physical header of the restored source tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

/-- The unfiltered issued header includes its actual raw declaration and all
announced subtotals as well as the padded history. -/
noncomputable def issuedHeader (f : Issued) : Fields :=
  ⟨code f.2.1,((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩).1,f.2.2.2.1⟩

/-- The native inverse returns exactly the bits of its original header. -/
theorem routedBareTuple.observed (f : Issued) (e : Block (R+1)) :
    JointHeader.observed L (routedBareTuple routed f).1.val e=(issuedHeader routed f).bits := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact ((routed i q claim).symm ⟨v,reports⟩).2.1.property e

/-- All three header fields of the restored source are the words on the
actual exterior before validating any later private choice. -/
theorem PreparedHistoryDecoder.issued_observed_fields (z : Bare) (p : Fields)
    (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits) :
    p=issuedHeader routed (decoder.issuedEquiv routed z) := by
  let f := decoder.issuedEquiv routed z
  have back : routedBareTuple routed f=z := (decoder.issuedEquiv routed).symm_apply_apply z
  have stored := congrArg (fun x : Bare => JointHeader.observed L x.1.val fixed) back
  exact PositiveFields.bits_injective ((seen fixed).symm.trans (stored.symm.trans (routedBareTuple.observed routed f fixed)))

/-- The original history recovered before the nominal route is the very
history indexing the source, even if the chosen reports are inconsistent. -/
theorem PreparedHistoryDecoder.issued_history_of_profile (z : Bare) (p : Fields) (h : Hist)
    (seen : ∀ e, observed L z.1.val e=p.bits) (encoded : code h=p.profile) :
    (decoder.issuedEquiv routed z).2.1=h := by
  have actual := decoder.issued_observed_fields routed z p seen
  exact code.injective ((congrArg PositiveFields.profile actual).symm.trans encoded.symm)

/-- Recover a source payload indexed by the observed header and its
pre-call geometry history. Its native tuple retains the original banks and
memories, also for a report proposal whose eventual return is empty. -/
noncomputable def PreparedHistoryDecoder.issuedAtProfile (Data : Hist → Fields → Bare → Sort*)
    (build : ∀ f : Issued, Data f.2.1 (issuedHeader routed f) (routedBareTuple routed f))
    (z : Bare) (p : Fields) (h : Hist) (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits)
    (encoded : code h=p.profile) : Data h p z := by
  let E := decoder.issuedEquiv routed
  let witness (a : Bare) := Data (E a).2.1 (issuedHeader routed (E a)) a
  have give (f : Issued) : witness (routedBareTuple routed f) := by
    change Data (E (routedBareTuple routed f)).2.1 (issuedHeader routed (E (routedBareTuple routed f))) _
    rw [show E (routedBareTuple routed f)=f from E.apply_symm_apply f]
    exact build f
  have result : Data (E z).2.1 (issuedHeader routed (E z)) z := decoder.issuedNative routed witness give z
  have profile : (E z).2.1=h := decoder.issued_history_of_profile routed z p h seen encoded
  have fields : p=issuedHeader routed (E z) := decoder.issued_observed_fields routed z p seen
  rw [profile,←fields] at result
  exact result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPrefixEarly
section
/-! # The measured early clock on the inverse of an issued joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

/-- Restoring an issued prefix gives its own decoded history and header. Transport a
measured front bound onto that tuple before any later private postcondition. -/
theorem routedBareTuple.prefixEarly {cost : PhaseCharges}
    (measured : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c=p.bits) → code h=p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)), frontCost(x,a,u)≤cost.core+cost.before) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u : Fin (R+1), frontCost(z.1,z.2,u)≤cost.core+cost.before := by
  intro f z u
  exact measured f.2.1 (issuedHeader routed f) z.1 (routedBareTuple.observed routed f) rfl z.2 u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket
section
/-! # Original packet readback across the entire signed routing and report prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Packing.RoutingOutputs PackedHistoryCircuit FiniteEvaluator DiagonalTallyAllocation
open DiagonalTallyCellReports CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {origin cables cells entries desc gap next rect team offsets live ports bundles b : ℕ}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {before placed : Memory w} (rows : List Directory.Row) (V : SignedPrep.Visits id pub mac s m)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local notation "frame₀" => readings pub 0
local notation "ctl₀" => controlsBase origin cables cells entries rect
local notation "H" => a.openInputs team frame₀ offsets ctl₀ live ports bundles b owner header
local notation "initial" => readings (Directory.ISA.publish placed frame₀ next rows)
variable (slots : (privateLayout (readings pub 0) origin cables cells entries desc gap).Image
      (readings before) entries (readings placed))
    (lower : readings pub 0+112≤next) (space : next+7*rows.length≤origin)
    {written : ℕ → ℕ} (retained : CubeAllocation.HostRetention a.cube (readings pub 0)
      (readings (Directory.ISA.publish placed (readings pub 0) next rows)) written (readings V.owned.val.2.2))
    (position : OpenSuffix.Placement (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) a.cube a.before (readings pub 0) (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) (readings pub 0) (readings V.owned.val.2.2) w)

include slots lower space retained position ready in
/-- Every word from the signed public packet survives the private-slot writer,
seven-word demand compaction, checked schedule/ownership and all four control
passes. The address is compared to the original geometry result, before all
route and private assignments. -/
theorem signed_geometry_word_on_visits (z : ℕ) (lo : ctl₀+37≤z) (hi : z<a.cube.header.header) :
    V.controls.val.2.2 z=before z := by
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have control : ctl₀+(z-ctl₀)=z := by omega
  have raw := directoryPublished_control (live:=rect) rows slots lower space (z-ctl₀)
  change Directory.ISA.publish placed frame₀ next rows (ctl₀+(z-ctl₀)) = before (ctl₀+(z-ctl₀)) at raw
  rw [control] at raw
  have h := congrFun ((OpenSuffix.run (H) ready).sound V.controls.property).2 z
  change readings V.controls.val.2.2 z=(H).image frame₀ (readings V.owned.val.2.2) z at h
  have frame : frame₀+112≤z := by omega
  have openWord := a.open_image_low owner header position z (hi.trans_le a.open_table_order.1) (by omega)
  apply Fin.ext
  exact (h.trans openWord).trans ((retained.lower z hi (by omega) (by omega)).trans (congrArg Fin.val raw))

include slots lower space retained position ready in
/-- At the actual report return, each original descriptor, public geometry
block and reserved triple still equals the data emitted by the geometry DAG.
The reported counts and use digits can be arbitrary. -/
theorem signed_report_packet_on_visits {O : Type} {P : Placed O} {g last description : ℕ}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    (source : CellMemory P g last (readings before))
    (allocated : ReportAllocation a.before a.after banks l reports q)
    (seed : PreparedReportInput pub V.controls.val.2.2 reports q description)
    (bank : a.cube.header.header ≤ banks.bankStart)
    (descriptors : ctl₀+37≤P.descriptorBase ∧ last≤a.cube.header.header)
    (publicRange : ctl₀+37≤P.publicBase ∧ P.publicBase+((Supplement.prefixParts P).flatMap Part.publicBuffer).length≤a.cube.header.header)
    (geom : ctl₀+37≤g ∧ g+(fieldList record P.rows++fieldList vector P.reports).length≤a.cube.header.header) :
    CellMemory P g last (readings V.reports.val.2.2) := by
  have sourceAt : CellMemory P g last (readings V.controls.val.2.2) :=
    source.at_checkpoint descriptors publicRange geom (fun z lo hi =>
      congrArg Fin.val (signed_geometry_word_on_visits rows V owner header slots lower space retained position ready z lo hi))
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have same : frame₀=l.frame := seed.framePointer
  exact sourceAt.report_return allocated seed V.reports ⟨by rw [←same]; omega,bank⟩ descriptors publicRange geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOpenedPacketBody
section
/-! # The published packet body at the attained signed control cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator Packing Packing.RoutingOutputs PackedHistoryCircuit

variable {w team offsets ctl live ports bundles b : ℕ} {sa : SignedTaskArena.Layout}
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {entry : Memory w}
local notation3 (prettyPrint := false) "frame" => readings pub 0
local notation3 (prettyPrint := false) "H" => sa.openInputs team (readings pub 0) offsets ctl live ports bundles b owner headers

/-- Every published packet word above the control table and below the
secondary cube header is unchanged at the return of the four signed
opening programs. No report or argument return is required. -/
theorem opened_body_from_publication (opened : Returns controls pub mac s entry)
    {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (above : frame+112 ≤ ctl) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=initial j := by
  have body := ((OpenSuffix.run H ready).sound opened.property).2
  exact (congrFun body j).trans ((sa.open_image_low owner headers place j (hi.trans_le sa.open_table_order.1)
    (by omega)).trans (keep.lower _ hi (by omega) (by omega)))

/-- The same control RAM also agrees with the pre-placement geometry RAM
throughout that interval. Private-slot overwrites precede the returned
region, and the compact raw directory fits below the geometry output. -/
theorem opened_body_from_geometry {origin cables cells entries rect desc gap next : ℕ}
    {geometry placed : Memory w} (rows : List Directory.Row)
    (slots : (privateLayout frame origin cables cells entries desc gap).Image (readings geometry) entries (readings placed))
    (low : frame+112 ≤ next) (space : next+7*rows.length ≤ origin)
    {written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame
      (readings (Directory.ISA.publish placed frame next rows)) written (readings entry))
    (opened : Returns controls pub mac s entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (control : ctl=controlsBase origin cables cells entries rect) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=readings geometry j := by
  subst ctl
  let base := controlsBase origin cables cells entries rect
  have above : origin ≤ base := by dsimp only [base,controlsBase,bases]; omega
  have after := opened_body_from_publication owner headers opened keep ready place (by omega) j lo hi
  have raw := directoryPublished_control (live:=rect) rows slots low space (j-base)
  change Directory.ISA.publish placed frame next rows (base+(j-base))=geometry (base+(j-base)) at raw
  have split : base+(j-base)=j := by change base+37 ≤ j at lo; omega
  rw [split] at raw
  exact after.trans (congrArg Fin.val raw)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedArgumentReadback
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Saved operands across the six signed cell argument writers -/

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TypedTaskBuilder CellPacket.Supplement.Batch
open DiagonalTallyAllocation

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {Site : Type} (a : SignedTaskArena.Layout) (team offsets ctl live ports : ℕ)
set_option quotPrecheck false
local notation "head" => (pub 0).val
local notation "rows" => a.controlRows team head offsets ctl live ports
local notation "task" => a.tasks team head offsets ctl
local notation "fr" => FragmentRows.Layout.fromFrame head (readings m)

private theorem outside_after_tasks {l : Layout} {raw : ℕ → ℕ} {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas raw w tasks) {i addr : ℕ} (hi : i<l.before raw l.cells)
    (high : l.bursts+l.burstStride*l.cells ≤ addr) : (tasks i).Outside w addr := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  obtain ⟨p,b⟩ := ar.widths i hi
  have hc := (global_spec l raw hi).1
  have srEnd := Nat.mul_le_mul_left l.scratchStride hc
  have brEnd := Nat.mul_le_mul_left l.burstStride hc
  rw [Nat.mul_succ] at srEnd brEnd
  have cs := ar.calls
  have bs := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  exact ⟨Or.inr (by omega),Or.inr (by omega),by omega,by omega⟩

/-- The actual sparse argument return keeps both the earlier packet/ID
words and the later operand ledger. The two fixed frame writes and the
short sorted-descriptor patches are excluded at their true addresses. -/
theorem arguments_saved_word {u v k : ℕ} (res : Returns SignedPrep.arguments pub mac s m)
    (place : a.SparsePlacement head ctl) (fit : (fr).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (nc : (fr).host.count=a.cube.cables) (nr : readings m (head+9)≤a.cube.maxRows)
    (cc : readings m (head+11)=a.cube.cells) (space : a.endAddress w u v k<2^w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm res
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old placed geom extra src →
    ∀ addr, addr≠ctl+29 → addr≠head+90 → (addr<(rows).sorted ∨ (rows).sorted+(rows).padded≤addr) →
      (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨ a.after.start≤addr) → res.val.2.2 addr=m addr := by
  intro parts old src data addr ctl29 frame90 sorted region
  let t := (rows).toLayout
  have taskBefore := a.task_bounds team head offsets ctl
  change a.before.merged ≤ t.calls ∧ a.before.merged ≤ t.tasks ∧
    t.bursts+t.burstStride*t.cells=a.after.start ∧ t.frame=head at taskBefore
  have taskRoom : t.Arenas old w src.tasks := data.taskArena
  have sc := taskRoom.calls
  have tbl := taskRoom.table
  have bs := taskRoom.scratch
  have merged : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  have cm : (rows).merged+t.cells ≤ t.calls := data.callsHigh.2
  have frag : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples
      FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have floor : a.fragments.limit=a.before.start := rfl
  have merged₀ : (rows).merged=a.before.merged := rfl
  have control₀ : (rows).control=ctl := rfl
  have low₀ : a.fragments.start≤t.calls := by omega
  have ptr₀ : t.frame=head := rfl
  obtain ⟨callLo,tableLo,burstEnd,_⟩ := taskBefore
  have quiet : t.scratch ≤ t.bursts := (Nat.le_add_right ..).trans bs
  have burstUpper : t.bursts ≤ a.after.start := (Nat.le_add_right ..).trans burstEnd.le
  have endCall := sc.trans (quiet.trans burstUpper)
  have endTable := tbl.trans (quiet.trans burstUpper)
  have endFrag := floor.le.trans (merged.trans (callLo.trans ((Nat.le_add_right ..).trans endCall)))
  have ctrl : (fr).control=ctl := pointer
  have emit := FragmentRows.emission_of_return pub mac s m a fit pointer controls place.beforeControl
    (place.beforeBank.trans ((a.sparse_order place.cells).1.trans (a.sparse_order place.cells).2.1))
    nc nr cc space parts.1.property
  obtain ⟨e,_,emission⟩ := emit
  have orig : old addr=readings m addr := by
    change readings parts.1.val.2.2 addr=_
    rw [←emission]
    exact e.original addr (by change addr≠(fr).control+29; rw [ctrl]; exact ctl29) (region.imp_right fun high => high.elim And.left (fun h => endFrag.trans h))
  obtain ⟨es,z,mt,run,_,image⟩ := program_run pub mac parts.1.val.2.1 parts.1.val.2.2 t rfl data.fields data.room
  have actual : readings parts.2.1.val.2.2=t.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) run).2.2]
    exact image
  let patch : SignedTaskArena.SparsePatch Site rows old :=
    ⟨parts.2.1.val.2.2,placed,geom,extra,data.room,actual,data.span⟩
  have no : ¬t.outputAt addr := by
    rintro (h|⟨c,hc,eqn⟩|eqn)
    · rcases region with low|mid|hi <;> omega
    · change addr=t.calls+3*c at eqn
      rcases region with low|mid|hi <;> omega
    · exact frame90 (ptr₀ ▸ eqn)
  have outsideMerge : addr<(rows).merged ∨ (rows).merged+t.cells≤addr := by
    rcases region with lo|mid|hi <;> omega
  have saved := patch.original addr sorted outsideMerge no
  have comp : readings src.compressed addr=old addr := by
    rw [src.image]
    rw [SparseExterior.written_preserve _ _ _ (i:=0) (Nat.zero_le _) addr]
    · change readings (written _ _ _) addr=_
      rw [data.merge,data.count]
      exact saved
    · intro i _ hi
      rw [data.layout] at hi ⊢
      apply SparseExterior.inputRegion_outside a (rows).frame (rows).control src.count src.owned data.globals data.widths hi
      change addr<a.fragments.external ∨ _ ∨ (a.tasks 0 0 0 0).tasks+7*src.count≤addr
      have countMax : src.count≤t.cells := data.count.trans_le (t.before_le old t.cells)
      change addr<a.fragments.external ∨ (a.fragments.limit≤addr ∧ addr<t.tasks) ∨ t.tasks+7*src.count≤addr
      rcases region with h|h|h <;> omega
  have final := congrArg (fun z : Returns SignedPrep.arguments pub mac s m => z.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply res)
  change parts.2.2.val.2.2=res.val.2.2 at final
  rw [←final,src.return_memory parts.2.2]
  apply Fin.ext
  rw [TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) addr]
  · exact comp.trans orig
  · intro i _ hi
    rw [data.count] at hi
    rcases region with lo|mid|high
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact outside_after_tasks taskRoom hi (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPreparedOperands
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Report operands and raw lookup words on one complete signed preparation -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks


variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team head offsets ctl live ports

/-- These are exactly the three dynamic inputs of the final operand scan,
on the memory reached by the entire argument writer of the native team. -/
theorem prepared_operands_on_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placed geom extra src) :
    let rows := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    CubePacket.WordPrepared X a.id pub V.arguments.val.2.2 ∧
      supplied V.arguments.val.2.2 (cellEnd rows q) q.descriptors (cellOperands rows q) ∧
      (V.arguments.val.2.2 (head+35)).val=(cellOperands rows q).length := by
  intro rows
  obtain ⟨src,produced⟩ := production
  have keep := ScheduleClock.arguments_saved_word a team offsets ctl live ports V.arguments place fit pointer controls
    nc nr cc space placed geom extra src produced
  have readyDeck := wordPrepared_on_reports a owner team demand A V H deck packet (ctlLo.trans (by omega))
    openPlace openReady seed alloc seed.framePointer.symm start count stride
  have actual : ReportAllocation a.before a.after banks l rows q := alloc.tape _ _
  have lo : a.cube.header.packetBase≤a.cube.cellBank := by
    have base := a.cube.group_order.1
    have sp := a.cube.separated
    have b : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    have p : a.cube.header.packetBase ≤ a.cube.packetEnd := Nat.le_add_right ..
    have q : a.cube.packetEnd ≤ a.cube.singleBank := by unfold CubeArena.Layout.singleBank; omega
    omega
  have past : a.cube.stop<a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  have before := a.literal_bounds.2
  have cb := a.literal_bounds.1
  have cd : a.cube.cellBank≤a.cube.stop := cb ▸ Nat.le_add_right ..
  have frame := seed.framePointer
  have hz : a.cube.stop ≠ l.frame+35 := by have h := alloc.frameBefore; omega
  have zd := alloc.read_before_tasks seed mac _ V.reports a.cube.stop hz (.inr (by rw [start,count,stride,cb]; omega))
  have passed : (V.controls.val.2.2 l.zeroAddr).val=0 := by rw [zero,←zd]; exact readyDeck.zero
  obtain ⟨os,num⟩ := receivedOperands alloc seed mac _ V.reports start count stride zero passed wpos dim width source
  constructor
  · apply CubePacket.WordPrepared.transfer X readyDeck
    intro addr read
    rcases gadgetLookup_readAt a pub owner team demand A packet read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      exact keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
    · exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
    · change a.cube.stop ≤ addr ∧ addr<a.fragments.start at h
      exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  constructor
  · apply supplied_unchanged V.reports.val.2.2 _ _ _ (cellOperands rows q) os
    intro addr read
    obtain ⟨lower,region⟩ := actual.signedOperand_region addr read start count stride zero
    exact keep addr (by omega) (by omega) (.inr (by omega)) region
  · exact (congrArg Fin.val (keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega)))).trans num

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedVisitFinish
section
/-! # Actual finish receipts and clocks after the full supported pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.Evaluator.ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team : Fin a.cube.teams) (offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team.val demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team.val head offsets ctl live ports

/-- From the original owned packet and actually returned pin/route/report/task
instructions, construct the receipt and uniform finish charge at each subsequent
private-call return. Guesses from the report tape may be arbitrary. -/
theorem finish_on_supported_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placedSide : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placedSide geom extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : l.parameters=a.p.parameters ∧ l.gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<l.gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2) :
    let reports := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    ∃ rows : Fin a.cube.teams → Fin a.dim → ℕ,
    ∃ receipt : FinishInput team rows subt pub mac call.val.2.1 call.val.2.2 fields.tallyWords,
      receipt.post=a.after ∧
      (∀ i<a.after.start, i≠head+35 → receipt.selected i=call.val.2.2 i) ∧
      ∀ pubWords powers units, reports.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords →
        teamWeighted reports ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s*units)+
          512*(a.cube.teams+1)*(a.dim+1)*(w+1) ∧
        ∀ P L, pubWords≤P → powers≤L → units≤2*L →
          Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P L
            (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width)
            (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
            pub mac call.val.2.1 call.val.2.2 z) := by
  intro reports
  have generated := prepared_operands_on_visits a team.val offsets ctl live ports owner demand A V seed alloc deck H
    openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi place fit
    pointer controls nc nr cc space placedSide geom extra production
  obtain ⟨ready,words,written⟩ := generated
  have unchanged := CellDispatch.memory_after_owned_calls call.property
  have actual : ReportAllocation a.before a.after banks l reports q := alloc.tape _ _
  have result := localPacketFinish a startup fields pub owner team demand A reports q actual mac call.val.2.1 call.val.2.2
    start count stride zero seed.framePointer.symm layout.1 headEq layout.2 (unchanged.symm ▸ initial)
    (unchanged.symm ▸ ready) (unchanged.symm ▸ words) (by rw [unchanged,←seed.framePointer]; exact written)
    vertices digits ids header position space teamFit subtWidth wpos z
  obtain ⟨receipt,post,_,_,keep,_,cost⟩ := result
  refine ⟨_,receipt,post,keep,?_⟩
  intro pubWords powers units fieldsFit useFit liveUnits verticesFit
  have bound := cost pubWords powers units fieldsFit useFit liveUnits verticesFit
  exact ⟨bound,fun _ _ words slots paid =>
    ⟨⟨_,_,receipt,post,keep,pubWords,powers,units,words,slots,paid,bound⟩⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P124
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFrozenScheduledRange
section


/-! # Address and sorting widths of the immutable writer on selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Cover Cover.AddressCircuit Epoch Crossing Shortening Shortening.StaticRows Shortening.PublicDenseReceipt
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fixed address-width multiplier for interval, histogram, and site-local writer passes. -/
noncomputable def writerWidth :=
  140 + Nat.clog 2 (bins S) + 90*Fintype.card (Cube D)*66 + Nat.clog 2 (e.count+1)

/-- The immutable writer's lookup keys, cut and count pass widths, and actual
successor rectangle sorting width all fit the same fixed multiple of the public word. -/
theorem writer_ranges {r n start t : ℕ} {i : Fin S.rounds} {den cut : ℕ}
    (ready : Ranges S r n start t i den cut) (hn : 1≤n) (hr : 1≤r) :
    let lev := stageLevel S start t (i.val+1)
    let M := S.fanIn*(before S start t i).edges
    let A := seedCount S start t i
    let w := 60*logWidth r n
    let L := writerWidth S*logWidth r n
    let next := before S start t (i.val+1)
    1≤L ∧ w≤L ∧ Nat.clog 2 (A+M)+operandBits D (S.source.pattern i).bins.Bin lev+w+1 ≤ L ∧
      w+Nat.clog 2 (e.count+1)+1 ≤ L ∧ Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ L := by
  intro lev M A w L next
  let l := logWidth r n
  have hl : 1≤l := by
    rw [show l=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  let T := 2^w
  obtain ⟨_,_,_,_,rows,seeds,sites,edges,_,_,logs⟩ := ready.words
  change M ≤ T at rows
  change A ≤ T at seeds
  change next.sites ≤ T at sites
  change next.edges ≤ T at edges
  have sort : Nat.clog 2 (A+M) ≤ w+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; change A+M ≤ T*2; omega)
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have high : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ w+6 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change 12*(next.sites+next.edges+1) ≤ T*64
    omega
  let vol := CoverScale.sites (Cube D) lev
  change Nat.clog 2 (T+vol+2)+1 ≤ 63*l at logs
  have v := Nat.clog_mono_right 2 (show vol ≤ T+vol+2 by omega)
  have depth := PublicPopulation.depth_le_clog_tiles (Cube D) (lev+1)
  change lev+1 ≤ Nat.clog 2 vol+2 at depth
  have dl : lev+2 ≤ 66*l := by omega
  let B := Nat.clog 2 (bins S)
  let q := Fintype.card (Cube D)
  have bin : Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin) ≤ B :=
    Nat.clog_mono_right 2 (Finset.le_sup (f := fun j => Fintype.card (S.source.pattern j).bins.Bin) (Finset.mem_univ i))
  have key : operandBits D (S.source.pattern i).bins.Bin lev ≤ (B+90*q*66)*l := by
    change Nat.clog 2 (Fintype.card (S.source.pattern i).bins.Bin)+q*(30*((lev+1)+1)*3) ≤ _
    nlinarith only [bin,Nat.le_mul_of_pos_right B hl,Nat.mul_le_mul_left (90*q) dl]
  have total : (140+B+90*q*66+Nat.clog 2 (e.count+1))*l = L := rfl
  have term := Nat.le_mul_of_pos_right (Nat.clog 2 (e.count+1)) hl
  have word : w=60*l := rfl
  rw [←total]
  constructor
  · nlinarith only [hl]
  constructor
  · nlinarith only [word]
  constructor
  · nlinarith only [sort,key,word,hl]
  constructor
  · nlinarith only [word,hl,term]
  · nlinarith only [high,word,hl]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0117
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalDecodedOwnerTables
section
/-! # The controller's returned owner table on every recovered positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

open CellDispatch

/-- Transfer each complete owner table read from the physical route's final argument RAM
to the exact supported returned prefix used by the private compiler. This preserves the count,
global numbering and every owned or unowned control row, including empty rows. -/
theorem PreparedHistoryDecoder.supported_owner_tables
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (C : Hist → ℕ) (owner : (q : Hist) → Route q → Fin (C q) → Fin (R+1))
    (baseWord : (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) →
      Fin (R+1) → ℕ)
    (sourceRows : ∀ i q v claim (rows : Report i q v) u,
      let source := (routed i q claim).symm ⟨v,rows⟩
      OwnerTable (pub u) (source.2.2 u).val.2.2 ⟨u.val,baseWord ⟨i,q,v,claim,rows⟩ u,C q⟩
        (PositiveTeam.ownerWord (owner q v))) :
    let team := supportedTeam id B limit burst room next
    let prep := (decoder.supported limit burst room next Route Report routed).val
    ∀ (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) u,
      let z := prep.symm f
      OwnerTable (team z.1 u).pub ((team z.1 u).postMemory (z.2 u)) ⟨u.val,baseWord f u,C f.2.1⟩
        (PositiveTeam.ownerWord (owner f.2.1 f.2.2.1)) := by
  intro team prep f u
  obtain ⟨i,q,v,claim,rows⟩ := f
  let z := prep.symm ⟨i,q,v,claim,rows⟩
  have cut := (decoder.supported limit burst room next Route Report routed).property i q v claim rows
  have finalMemory := congrArg Prod.snd (congrArg Prod.snd ((cut.2 u).1))
  change OwnerTable (pub u) (z.2 u).2.val.2.2 _ _
  rw [finalMemory]
  exact sourceRows i q v claim rows u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalObservedFrameBuilders
section
/-! # Retaining the actual scanner observation of each selected builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments TeamContraction

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {b : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}

/-- The actual all-team scanner runs in the builder's inverse on this routed
assignment, starting at its own installed dictionary. -/
noncomputable def DeliveredBuilder.ownedAt (B : DeliveredBuilder ar owners decl raw id pub mac b m)
    (q : Matching ar owners decl raw) : TeamRows.Returns (Fin (R+1)) ar w :=
  ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2) (B.owned.symm q)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The selected scanner inverse has the returned delivery, pin substitutions
and observations on the very same hardware banks as the external route replay. -/
def PreparationFrame.ObservedBuilders (B : F.Builders fixed id owners) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
      ∀ q : Matching ar owners decl raw.val, let endRows := (B raw).ownedAt q
        OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
          ObservedOwned ar decl F.group endRows owners raw.val q.val

private theorem transport_builder {raw raw' : Symbols ar.header.d → List Bool}
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w} (S : SourceReports ar owners)
    (handoff : TeamRows.Returns (Fin (R+1)) ar w → Prop) (group : Fin ar.header.d → Fin (R+1))
    (words : raw=raw') (pubs : p=p') (macros : mac₀=mac₁) (regs : b=b') (outputs : m=m')
    (B : DeliveredBuilder ar owners decl raw id p mac₀ b m) (agree : B.matchesSource S)
    (attained : ∀ q : Matching ar owners decl raw, handoff (B.ownedAt q) ∧
      ObservedOwned ar decl group (B.ownedAt q) owners raw q.val) :
    ∃ B' : DeliveredBuilder ar owners decl raw' id p' mac₁ b' m', B'.matchesSource S ∧
      ∀ q : Matching ar owners decl raw', handoff (B'.ownedAt q) ∧
        ObservedOwned ar decl group (B'.ownedAt q) owners raw' q.val := by
  subst raw'; subst p'; subst mac₁; subst b'; subst m'
  exact ⟨B,agree,attained⟩

set_option maxHeartbeats 1100000 in
/-- Choose the builder, mathematical row agreement and full observed owned
receipt together at each raw exterior. Reindexing the genuine return to
the replay preserves all three. -/
theorem PreparationFrame.observedBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2),
          B.matchesSource S ∧ ∀ q : Matching ar owners decl (f.receivedRows F.rows F.group),
            OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count (B.ownedAt q) ∧
            ObservedOwned ar decl F.group (B.ownedAt q) owners (f.receivedRows F.rows F.group) q.val) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template count B := by
  classical
  let Candidate (raw : SharedWords ar decl) := DeliveredBuilder ar owners decl raw.val id
    (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
    (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2)
  have which (raw : SharedWords ar decl) : ∃ B : Candidate raw, B.matchesSource S ∧
      let z := F.replay fixed raw
      ∃ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
        ∀ q : Matching ar owners decl raw.val, OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count
          (B.ownedAt q) ∧ ObservedOwned ar decl F.group (B.ownedAt q) owners raw.val q.val := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    obtain ⟨B,source,seen⟩ := installAt raw H f ft fr writer actual pinned read
    obtain ⟨B',src,records⟩ := transport_builder id owners S
      (OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count) F.group read
      (funext fun u => (actual u).1) (funext fun u => (actual u).2.1)
      (funext fun u => congrArg Prod.fst (actual u).2.2) (funext fun u => congrArg Prod.snd (actual u).2.2) B source seen
    exact ⟨B',src,H,f,ft,fr,writer,actual,pinned,read,records⟩
  choose B source records using which
  exact ⟨B,⟨fun raw => (source raw).1,fun raw => (source raw).2⟩,records⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrameReportBuilders
section
/-! # Signed report builders on the selected physical preparation frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} (fixed : Block (R+1))
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L task.cube decl header pin pub mac reg mem)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (amount : Data → ℕ) (template : Frame) (frame dataCount : ℕ)

local notation "ar" => task.cube
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "total" => dataCount+task.cube.header.d.choose 2

/-- Physical controls and reports on every owned scan reached from the selected
frame. No return of the later cell evaluator appears among its inputs. -/
abbrev PreparationFrame.AfterOwned (S : SourceReports ar own) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∀ (q : Matching ar own decl (f.receivedRows F.rows F.group)) (endRows : TeamRows.Returns (Fin (R+1)) ar w),
          OwnedHandoff f F.rows (F.source z.1) ar decl F.group template task.id total endRows →
          ObservedOwned ar decl F.group endRows own (f.receivedRows F.rows F.group) q.val →
          ∃ program : Fin (R+1) → OpenSuffix.Inputs,
            OpenSuffix.ControlFamily program endRows.pub endRows.macros endRows.finalRegs endRows.output (S.pins q.val) ∧
            (S.pins q.val → ∀ u, ∃ v : LocalReportData (endRows.pub u) (endRows.macros u) (endRows.finalRegs u)
              (endRows.output u), SameReportCells v.cells (S.cells q.val u))

set_option maxHeartbeats 1400000 in
/-- The returned writers on every physical exterior determine their own signed
dictionary, owner scans and row choices. Only the four reached controls, the
local report setup and its actual sparse argument continuation are needed
after observing the owned scans. -/
theorem PreparationFrame.signedReportBuilders (S : SourceReports ar own)
    (rows : F.rows=(ar).sharedRows frame decl.1.val dataCount)
    (table : F.tab=(ar).table frame total) (common : ∀ x u,readings (pub x u) 0=frame)
    (space : task.after.packed≤2^w) (values : CubeConstants.valueBound task.id<2^w)
    (room : (ar).ReplayRoom w frame)
    (words : ∀ x u, SharedCubeWords task decl F.group u.val (readings (pub x u)) (F.source x u) dataCount)
    (scheduled : F.group=declaredTeam ar decl label recv amount R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : F.AfterOwned task fixed label recv amount template dataCount S) :
    ∃ B : F.Builders fixed task.id own, F.SourceAgreement fixed S B ∧
      F.ObservedBuilders fixed task.id own template total B := by
  apply F.observedBuildersOnReturned fixed task.id own template total S
  intro raw z H f ht hr writer actual pins received
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=frame := (actual u).1 ▸ common z.1 u
  have wordsAt (u : Fin (R+1)) : SharedCubeWords task decl F.group u.val (readings (H u).pub) (F.source z.1 u) dataCount :=
    (actual u).1 ▸ words z.1 u
  have continuation := afterOwned raw H f ht hr writer actual pins received
  rw [rows] at writer continuation ⊢
  exact writer.signedReportBuilder task decl label recv amount F.group template frame dataCount S commonAt
    (ht.trans table) space values (fun u => (commonAt u).symm ▸ room) wordsAt scheduled least copies continuation

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedPinnedFrames
section
/-! # Selecting one physical signed implementation for each admitted cube broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
/-- The native pin return and its public/macro inputs on a variable wire
allocation. The admitted wire reads the same public header as the decoder. -/
noncomputable abbrev pinnedBroadcastFrame (c : RawBroadcast ar) (wire : WireLayout (R+1) r link)
    (same : wire.header=L.header) :=
  let back := (HeaderExterior.changeLayout L wire same (p(c)).bits).symm
  let key := fun x : HeaderExterior wire (p(c)).bits => (headers).symm ⟨p(c),back x⟩
  let pins := fun x u => (U (key x) u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth (key x) u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm rawPin u))
  PreparationFrame G wire ar (decodedBroadcast ar c) (p(c)).bits live (fun x u => (U (key x) u).pub)
    (fun x u => CompactMachine.install gen n (U (key x) u).routines) (fun x u => (pins x u).val.2.1)
    (fun x u => (pins x u).val.2.2)

local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

/-- The wires, complete writer frames and observed builders of the very same
physical implementation, indexed by the parsed cube bits. -/
structure AdmittedPinnedFrames where
  /-- Header and relay lengths for this physical broadcast. -/
  wire : RawBroadcast ar → WireLayout (R+1) r link
  /-- All relay layouts use the original header length. -/
  extent : ∀ c, (wire c).header=L.header
  /-- The actual native preparation on each admitted declaration. -/
  frame : ∀ (c : CheckedBroadcast ar), allowed c.val → PF(c.val,wire c.val,extent c.val)
  /-- The installed per-exterior owner and report programs of that preparation. -/
  builder : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).Builders fixed id owners
  /-- Source rows and endpoint tests of the selected builder. -/
  source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).SourceAgreement fixed S (builder c a)
  /-- The selected inverse retains its actual routing and ownership scans. -/
  observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
    (frame c a).ObservedBuilders fixed id owners template entries (builder c a)

set_option maxHeartbeats 900000 in
/-- Choose each admitted frame together with its observed scanner inverse.
A malformed or over-capacity declaration only needs a wire with the parser's
header extent, since a prepared execution at those bits is impossible. -/
theorem admittedPinnedFrames_nonempty
    (real : ∀ c : CheckedBroadcast ar, allowed c.val →
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B) :
    Nonempty (AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      LocalRow.declarationInRange c → allowed c →
      ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B := by
    by_cases h : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen⟩ := real ⟨c,h.1⟩ h.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen⟩⟩
    · exact ⟨L,rfl,fun range admitted => (h ⟨range,admitted⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩⟩

set_option maxHeartbeats 1200000 in
/-- Select all eligible broadcasts together with any additional physical
readback of their actual frame and builder. The frame used by the weighted
inverse remains the one used for the native return and its terminating
clock at every raw word. -/
theorem admittedPinnedFrames_with
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      ∀ (ok : LocalRow.declarationInRange c) (a : allowed c), ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧ Q ⟨c,ok⟩ a wire same F B := by
    by_cases e : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen,held⟩ := real ⟨c,e.1⟩ e.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen,held⟩⟩
    · exact ⟨L,rfl,fun ok a => (e ⟨ok,a⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen held using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩,held⟩

local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 750000 in
/-- The actual joint prepared inputs at the fixed raw pin, profile and claim
are in bijection with the padded routed assignments and their private reports.
The scanner receipts of this very equivalence are retained by the candidate. -/
noncomputable def AdmittedPinnedFrames.preparations
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (Σ c : RawBroadcast ar, runs(c)) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v},
      S.actual q.val :=
  routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin
    profile claim candidates.wire candidates.extent allowed checked honest candidates.frame candidates.builder candidates.source

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The report observations of the selected admitted writer frames -/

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

set_option maxHeartbeats 500000
set_option maxRecDepth 7000

/-- The source reports are the ones read by the chosen writer frame, on
its own preparation inverse. This statement ranges over every source
proposal, including those later rejected by private computation. -/
def PreparationFrame.ReportCutsOn (agree : F.SourceAgreement fixed S B) : Prop :=
  ∀ (q : {v : Declared ar owners decl // S.pins v.val}) (r : S.actual q.val.val) (u : Fin (R+1)),
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,r⟩
    let visit := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cursor description, Nonempty (ReportArgumentCut visit.reports (r u) cursor description)

/-- Observing the original physical source inverse supplies the cut for
every team, uniformly in the proposed report tape. -/
theorem PreparationFrame.reportCutsOn (agree : F.SourceAgreement fixed S B) :
    F.ReportCutsOn fixed S B agree := by
  intro q r u
  exact ⟨_,_,F.sourceEquiv_report_cut fixed S B agree q r u⟩

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

/-- Select the implementation, its extra writer properties, and the actual
unscreened report cuts simultaneously. Source observations use precisely
the builder and agreement proofs retained by the chosen frame. -/
theorem admittedPinnedFrames_with_report_cuts
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) ∧
        (chosen.frame c a).ReportCutsOn fixed S (chosen.builder c a) (chosen.source c a) := by
  obtain ⟨chosen,held⟩ := admittedPinnedFrames_with G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries Q real
  exact ⟨chosen,fun c a => ⟨held c a,(chosen.frame c a).reportCutsOn fixed S (chosen.builder c a) (chosen.source c a)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedBundleRows
section
/-! # The bundle inputs of each actual row of a prepared native report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM


variable {l : ReportLayout} {w description : ℕ}

/-- The report cursor advances through exactly the earlier rows of this local scan. -/
def previousReportCursor (cs : List (ReportCell l)) (q : ReportCursor) (i : ℕ) : ReportCursor :=
  (cs.take i).foldl (fun previous cell => cell.after previous) q

/-- The numeric memory immediately before a row is the ordered image of the
preceding compiled cell writes. -/
def previousReportMemory (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  cellImages (cs.take i) q m

private theorem cellInput_get (cs : List (ReportCell l)) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ)
    (inputs : cellInputs w description cs q base m) (i : Fin cs.length) :
    (cs.get i).Input (previousReportCursor cs q i.val) w (base+6*i.val) description (previousReportMemory cs q m i.val) := by
  induction cs generalizing q base m with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,previousReportCursor,previousReportMemory,List.take_zero,
        List.foldl_nil,cellImages,List.get_cons_zero] using inputs.1
    · have after := ih (c.after q) (base+6) (c.image q m) inputs.2 j
      simpa only [Fin.val_succ,previousReportCursor,previousReportMemory,List.take_succ_cons,List.foldl_cons,cellImages,
        List.get_cons_succ',Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 (6*j.val)] using after

/-- Extract the actual native private-bundle scanner inputs at any compact
row, with the same count image and six-word bundle pointer as the compiler. -/
theorem PreparedReportInput.bundleAt {pub : Arg → Word w} {mem : Memory w} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub mem cs q description) (i : Fin cs.length) :
    let c := cs.get i
    let prev := previousReportCursor cs q i.val
    bundleInputs w l description c.bundles (c.localStart prev) (l.bundleTable+6*c.first)
      ((c.countFrame prev).image .count (previousReportMemory cs q (readings mem) i.val)) :=
  (cellInput_get cs q l.headers (readings mem) (OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock.originalInputs seed) i).1.bundles

open RoutingISA.TypedTaskBuilder

/-- The source reports visited by the actual local owner scan, indexed using
the global cell determined by the running count. -/
noncomputable def visitedReportRows (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :=
  List.ofFn fun i : Fin (rows.before raw rows.cells) => atCell (globalCell rows.toLayout raw i.val)

/-- This compact list is exactly the increasing restriction of all global
cells to the processor's local owner word. -/
theorem visitedReportRows_scan (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :
    visitedReportRows rows raw atCell =
      ((List.range rows.cells).filter fun c => decide (rows.owner raw c=rows.team)).map atCell := by
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl]
  simp only [visitedReportRows,List.map_ofFn,Function.comp_def]

/-- Each physically owned global cell occurs at the index given by the owner
prefix counter, even when a different team proposed different owners. -/
theorem visitedReportRows_owned (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    ∃ j : Fin cs.length, j.val=rows.before raw c ∧ cs.get j=atCell c := by
  have member : c ∈ ((List.range rows.cells).filter fun x => decide (rows.owner raw x=rows.team)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr realCell,by simp only [owned,decide_true]⟩
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl,List.mem_ofFn] at member
  obtain ⟨i,address⟩ := member
  have previous := (global_spec rows.toLayout raw i.isLt).2.2
  change globalCell rows.toLayout raw i.val=c at address
  rw [address] at previous
  let cs := visitedReportRows rows raw atCell
  let j : Fin cs.length := ⟨i.val,by simpa only [cs,visitedReportRows,List.length_ofFn] using i.isLt⟩
  have selected : cs.get j = atCell c := by
    simpa only [cs,j,visitedReportRows,List.get_eq_getElem,List.getElem_ofFn] using congrArg atCell address
  exact ⟨j,previous.symm,selected⟩

/-- A prepared scanner yields the compiler's actual bundle inputs at the
local prefix length of each owned global ordinal. -/
theorem PreparedReportInput.ownedBundleAt {pub : Arg → Word w} {mem : Memory w} {q : ReportCursor}
    (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (seed : PreparedReportInput pub mem (visitedReportRows rows raw atCell) q description)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    let previous := previousReportCursor cs q (rows.before raw c)
    let r := atCell c
    bundleInputs w l description r.bundles (r.localStart previous) (l.bundleTable+6*r.first)
      ((r.countFrame previous).image .count (previousReportMemory cs q (readings mem) (rows.before raw c))) := by
  let cs := visitedReportRows rows raw atCell
  obtain ⟨j,previous,selected⟩ := visitedReportRows_owned rows raw atCell c realCell owned
  have native := seed.bundleAt j
  change bundleInputs w l description (cs.get j).bundles ((cs.get j).localStart (previousReportCursor cs q j.val))
    (l.bundleTable+6*(cs.get j).first) (((cs.get j).countFrame (previousReportCursor cs q j.val)).image .count
      (previousReportMemory cs q (readings mem) j.val)) at native
  rw [selected,previous] at native
  exact native

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalVisitedReportWidths
section
/-! # Recovering each returned sparse tail width on the local report owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TypedTaskBuilder DiagonalTallyAllocation

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- The real signed report return published the unfilled row's tail width at
its original global number for every choice of its count and use bits. -/
theorem returned_report_width (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    readings ret.val.2.2 (l.tailWidths+cs[i].number)=cs[i].tailWidth := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let j : Fin chosen.val.length := ⟨i.val,i.isLt.trans_eq chosen.length.symm⟩
  have actual := returned_report_binding alloc seed ret j
  have same := chosen.row_eq i
  have ordinal := congrArg ReportCell.number same
  have number : chosen.val[j].number=cs[i].number := ordinal
  have width : chosen.val[j].tailWidth=cs[i].tailWidth :=
    (congrArg ReportCell.tailWidth same).trans (ReportCell.withTape_tailWidth ..)
  exact (congrArg (fun k => readings ret.val.2.2 (l.tailWidths+k)) number.symm).trans (actual.width.trans width)

/-- The word indexed by an owned global number on the actual report return
holds the width of the selected source row. -/
theorem returned_owned_width (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (numbers : ∀ c, (atCell c).number=c) (csEq : cs=visitedReportRows layout raw atCell)
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (c : ℕ) (realCell : c<layout.cells)
    (owned : layout.owner raw c=layout.team) :
    readings ret.val.2.2 (l.tailWidths+c)=(atCell c).tailWidth := by
  subst cs
  obtain ⟨i,_,selected⟩ := visitedReportRows_owned layout raw atCell c realCell owned
  have width := returned_report_width alloc seed ret i
  change readings ret.val.2.2 (l.tailWidths+((visitedReportRows layout raw atCell).get i).number)=
    ((visitedReportRows layout raw atCell).get i).tailWidth at width
  rwa [selected,numbers] at width

/-- The actual native report return determines its chronological count and use
stream, padded with false only beyond the last requested digit. -/
noncomputable def PreparedReportInput.returnedTape (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (k : ℕ) : Bool :=
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let tape := (reportAssignmentEquiv cs).symm chosen
  if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false

/-- Offset of the first chosen bit of the indicated global cell on this
one native team, following every preceding local row in chronological order. -/
def returnedTapePosition (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (source : List (ReportCell l)) (c : ℕ) : ℕ :=
  ((source.take (layout.before raw c)).map ReportCell.tailWidth).sum

/-- Stable compact enumeration of the proposed global source cells reconstructs
the exact returned assignment, including all digits of rejected private reports. -/
theorem PreparedReportInput.returnedVisitedRows (layout : CellControlRows.Layout) (raw : ℕ → ℕ)
    (atCell : ℕ → ReportCell l) (order : cs=visitedReportRows layout raw atCell)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) :
    visitedReportRows layout raw (fun c => (atCell c).withTape (seed.returnedTape ret)
      (returnedTapePosition layout raw cs c)) = ((assignedReportReturnEquiv seed mac s).symm ret).val := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  have length : cs.length = layout.before raw layout.cells := by
    rw [order,visitedReportRows,List.length_ofFn]
  apply List.ext_getElem
  · simpa only [visitedReportRows,List.length_ofFn] using length.symm.trans chosen.length.symm
  · intro i hi hi'
    have inRange : i<cs.length := hi'.trans_eq chosen.length
    let j : Fin cs.length := ⟨i,inRange⟩
    have native := chosen.row_eq j
    change chosen.val[i]=cs[i].withTape (seed.returnedTape ret) ((cs.take i).map ReportCell.tailWidth).sum at native
    have range : i<layout.before raw layout.cells := j.isLt.trans_eq length
    have cell : cs[i]=atCell (globalCell layout.toLayout raw i) := by
      calc
        cs[i] = (visitedReportRows layout raw atCell)[i]'(order ▸ inRange) := getElem_congr_coll order
        _ = _ := by simp only [visitedReportRows,List.getElem_ofFn]
    have pos := (global_spec layout.toLayout raw range).2.2
    simp only [visitedReportRows,List.getElem_ofFn]
    rw [native,cell]
    exact congrArg ((atCell _).withTape _) (congrArg (fun k => ((cs.take k).map ReportCell.tailWidth).sum) pos)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedSparseReportClock
section
/-! # Transport the actually returned report source to the native post-scan roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Recover an original native roster on the very same fields used in the
report charge, and identify its compact array with the private report return. -/
theorem SparseReportSources.LocalReadback.returnedRoster {arena : SignedTaskArena.Layout}
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (submitted : ℕ → SparseExterior.Owned) {L : ReportLayout} (atCell : ℕ → ReportCell L)
    {cs : List (ReportCell L)} {q : ReportCursor} {buf : Memory w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
    (rawSeed : PreparedReportInput pub buf cs q description) (ret : Returns prepareCellReports pub mac reg buf)
    (ordered : cs=visitedReportRows l mem atCell)
    (roster : ProducedRoster arena l mem p geom extra src)
    (seed : PreparedReportInput pub buf (S.reportRows (team:=team)) q description) :
    let selected := fun c : ℕ => (atCell c).withTape (rawSeed.returnedTape ret) (returnedTapePosition l mem cs c)
    S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        (((List.range l.cells).filter (fun c => decide (l.owner mem c=l.team))).map selected) →
      ProducedRoster arena l mem S.places S.geometry S.extra src ∧
      PreparedReportInput pub buf (S.reportRows (team:=team)) q description ∧
      S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        ((assignedReportReturnEquiv rawSeed mac reg).symm ret).val := by
  intro selected source
  have actual := (visitedReportRows_scan l mem selected).symm.trans (rawSeed.returnedVisitedRows l mem atCell ordered ret)
  refine ⟨?_,seed,?_⟩
  · rw [source.placedEq,source.geometryEq,source.extraEq]
    exact roster
  · rw [←actual]
    exact source

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCompletedReader
section
/-! # Native team and reader readback on the accepted report candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.UncheckedCandidate

open VPVNP.BurstRAM TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube DiagonalTallyCellReports

variable {axes box lanes selectors symbols teams n w reserve groups cap dim digits : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {fields : PositiveFields reserve axes groups cap teams dim digits}
    (X : UncheckedCandidate id gen n w teams dim digits) (H : X.Completion fields)
    (reports : NativeReports X.assigned) (raw : Fin (teams*dim*digits) → Bool)
    (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (u : Fin teams)
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "S₀" => X.team canonical raw u
local notation3 (prettyPrint := false) "p₀" => (X.candidate canonical raw).1 u

/-- The operand ledger and shared low-address placement for a guarded
source at one team. The projected ledger is the one constructed from its
real selected rows, including choices whose later matrix entry vanishes. -/
structure Completion.Protected (X : UncheckedCandidate id gen n w teams dim digits)
    (H : X.Completion fields) (raw : Fin (teams*dim*digits) → Bool) (u : Fin teams)
    (l : SignedTaskArena.Layout) (A : StartupArena) : Prop where
  post : (H.input raw u).post = l.after
  retained : ∀ j<l.after.start, j≠((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val+35 →
    (H.input raw u).selected j=((X.candidate (canonicalReports X.assigned H.core) raw).1 u).2.val.2.2 j
  frame : ((X.team (canonicalReports X.assigned H.core) raw u).pub 0).val = A.frame
  placement : A.next ≤ l.cube.header.header

/-- The branch selector retained the actual numbered team on any passing
candidate. The local call directory is read on this very execution. -/
theorem Completion.teamAt (l : SignedTaskArena.Layout) (A : StartupArena)
    (kept : H.Protected X raw u l A) :
    (((X.team reports raw u).finish ((X.candidate reports raw).1 u) (ok.2 u)).val.2.2
      ((X.team reports raw u).pub 0).val).val=u.val := by
  have eq := (((X.completed H).pass_iff reports raw).mp ok).1
  subst reports
  exact (S₀).teamOfFinishReceipt p₀ (ok.2 u) l A (H.input raw u) kept.post kept.retained kept.frame
    kept.placement ((X.joined canonical raw (X.candidate canonical raw).1).teamAt u)

end RoutingISA.Evaluator.UncheckedCandidate

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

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
local notation "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

/-- Physical chart inputs on the single selected lead-team execution. These
are local address and memory observations before subtotal verification. -/
structure ChosenReader.LeadPacketAt
    (S : PositiveTeam id gen n w) (p : S.Prefix) (row col : Fin bits → Bool) where
  /-- The complete extension of the installed reference packet. -/
  extension : Fin 81 → Word w
  /-- Address of the reference pin array. -/
  star : ℕ
  /-- The shared exterior words of the positive branch. -/
  exterior : Exterior T sites link → Bool
  /-- The actual destination and sources of the shared-header copy. -/
  frame : BroadcastFrame
  /-- Offset of the copied entry stripe in each literal. -/
  offset : ℕ
  /-- Number of advice bits available to the public copy. -/
  copied : ℕ
  /-- The full chronological header carried by the boot. -/
  header : List Bool
  boot : let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState (W.processorFields 0 col exterior A.ibase A.hbase star) frame ⟨offset,copied,A.dense⟩
      packet S.pub header S.bank S.memory
  tape : (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row
  operand : S.pub 20=word w (l.entry w (Fintype.card query) (Fintype.card guess) reader.gates)
  stride : (W.pinLayout 0 A.ibase A.hbase star).stride<2^w
  extent : sites*(W.program.length+time)<2^w
  pins : bits ≤ sites*(W.program.length+time)
  loops : Pins.LoopFits w (W.pinLayout 0 A.ibase A.hbase star)
  separated : Pins.Separated (W.pinLayout 0 A.ibase A.hbase star)
  indexRoom : bits ≤ A.count
  packetRoom : (6+3*reader.gates+Fintype.card query)*w ≤ A.copied
  endRoom : l.endAddress w (Fintype.card query) (Fintype.card guess) reader.gates < 2^w
  kept : ReaderKept A (6+3*reader.gates+Fintype.card query) bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2

variable {reserve groups cap digits B : ℕ}
  {fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits}
  (X : UncheckedCandidate id gen n w (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : X.Completion fields)
  (reports : NativeReports X.assigned)
  (raw : Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool)
  (ok : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
local notation3 (prettyPrint := false) "canonical" => canonicalReports X.assigned H.core
local notation3 (prettyPrint := false) "lead" => X.team canonical raw 0
local notation3 (prettyPrint := false) "chosen" => (X.candidate canonical raw).1 0

/-- On a physically accepted candidate the guarded source uniquely fixes
the report bits and shared substotals. The native reader at its actual
finishing memory therefore sees the decoded path's original total powers
and scalar multiplicities. -/
noncomputable def readerAtCompletedCandidate
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (row col : Fin bits → Bool) (tally : Tally (Fin (T+1)) (Fin par) J B)
    (protectedWords : H.Protected X raw 0 l A) (input : reader.LeadPacketAt l A W lead chosen row col)
    (columns : ∀ c, (∑ i,H.rows i c)=∑ i,DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) :
    ReaderImage reader (X.team reports raw 0).pub
      ((X.team reports raw 0).finish ((X.candidate reports raw).1 0) (ok.2 0)).val.2.2 row col
      tally.exponents (fun x => ∑ a : Fin (T+1),tally.counts a x) := by
  obtain ⟨eq,claim⟩ := ((X.completed H).pass_iff reports raw).mp ok
  subst reports
  let start := l.entry w (Fintype.card query) (Fintype.card guess) reader.gates
  let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits input.extension
  have len : packet.entry.length=6+3*reader.gates+Fintype.card query := payload_length ..
  exact readerImageOfReceipt reader lead chosen (ok.2 0) l A pdim gdim teamCount (fields.withSubtotals raw)
    H.rows (H.input raw 0) protectedWords.post protectedWords.retained input.extension W input.star input.exterior row col
    input.frame input.offset input.copied input.header tally input.boot input.tape input.operand protectedWords.frame
    input.stride input.extent input.pins input.loops input.separated protectedWords.placement input.indexRoom
    (len ▸ input.packetRoom) input.endRoom (len ▸ input.kept) claim H.rowFit H.sumFit columns

/-- Physical inputs belonging to the exact canonical inverse of the report
check. Each local ledger retains the low fields of the same selected
processor; the lead packet carries its own true pin choice and advice. -/
structure ChosenReader.CompletedPacket (X : UncheckedCandidate id gen n w (T+1)
    (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : X.Completion fields) (row col : Fin bits → Bool) where
  /-- The local post-call task allocation used by each returning team. -/
  layout : Fin (T+1) → SignedTaskArena.Layout
  /-- The length allocation holding each team’s startup operands and pins. -/
  arena : Fin (T+1) → StartupArena
  protectedWords : ∀ t, H.Protected X (PositiveFields.canonicalSubtotals digits H.rows) t (layout t) (arena t)
  parameters : (layout 0).p.parameters=par
  gadgets : Fintype.card J=(layout 0).p.report.gadgets
  teams : (layout 0).cube.teams=T+1
  /-- The live pin and field-reader copy on the canonical lead execution. -/
  leadPacket : let reports := canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals digits H.rows
    reader.LeadPacketAt (layout 0) (arena 0) W (X.team reports claim 0)
      ((X.candidate reports claim).1 0) row col

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalAssignedNativeCompletion
section
/-! # Actual assigned rows in the signed native finish -/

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
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance completionBatchFinite {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j

variable {cn cd cb ch cK cs : ℕ} {Pin : Type}
    (packet : ∀ q, PacketPlacement (Port (EnrichedOuter.fan S) (Fin copies × Unit) T)
      cn cd cb ch cK (network p fit position free count M bottom installed q))
    (cubePos : TableEntry cn cb ch cK cs → Gadget)
    (bank : Pin → Ports (fun _ : FreeBlock R (tileCount axes gridDepth) =>
      inputBlockWidth r (k+1) axes gridDepth))

open TeamScales Branch ResidueBox ResidueIndex BorderVNP.Cube.Physical Epoch.Round
attribute [local instance] portFintype


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open TeamContraction.JointHeader DiagonalTallyCellReports

variable {F₀ : Type*} [Field F₀] (cube : FixedCube F₀)
    {extra E₀ d Q A B j : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{u} scales (E₀+1) d Q A B j)
    (room : ReaderTallyInputsAt cube b (k+1))
    (batchEq : r = stretch b.ρ (k+1)) (candidateEq : s = stretch b.σ (k+1))
    (teamsEq : R = b.physical.teamsPred (k+1)) (cubeEq : cn = cube.pred)
    (alphabetEq : cd = BorderVNP.Cube.alphabet scales.α (k+1))
    (fields : Epoch.Round.RecordData bottom.val.pack.layout) {B₀ : ℕ}
    (cover : (CoverScale.sites (Epoch.Cube D) start : ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+B₀ ≤ TeamScales.width (k+1) (1/2:ℝ)) (seedCap : PhysicalEpochs.SiteCap bottom.val.route fields true B₀)
    (time : T ≤ epochs scales.τ (k+1))
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (i : Pin)
    (u : assignedPath p fit W position free count M bottom installed y hy pos hg packet cubePos bank i)
    (occupied : ℝ) (occupied_le : occupied ≤ ((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ))
    (packed : (packet u.1).blocks = blocksFor occupied (cube.h*cube.b) (cd^(cn+1)))
    {U : ℕ} (scalar : Gadget ≃ Fin U)
    {reserve groups capacity : ℕ} {id : TableEntry cn cb ch cK cs → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen (k+1) (b.physical.word (k+1)) (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))
    (header : PositiveFields reserve cn groups capacity (R+1) (parameterCount (2*(k+1)) k s+U)
      (b.physical.tally (k+1)))

local notation3 (prettyPrint := false) "sourceRows" => nativeRow p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank ord scalar i u

variable
    (passing : ∀ t c, c ∈ X.assigned t → c.Passing (b.physical.word (k+1)) (k+1))
    (finish : ∀ raw t, let reports := canonicalReports X.assigned passing
      let S₀ := X.team reports raw t
      let a₀ := (X.candidate reports raw).1 t
      let mac := install gen (k+1) S₀.routines
      PositiveFields.FinishInput t (nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u) (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords)

include room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time occupied_le packed passing finish

/-- Complete the physical report and subtotal tests on an actual term of (11.2).
The row at each team counts the occurrences it received on this term. Both the
row and its all-team sum fit the machine word on the selected schedule. -/
noncomputable def nativeCompletion :
    X.Completion header := by
  have bounds := native_reader_bounds p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied occupied_le packed scalar 0
  have same : b.physical.tally (k+1) = b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  refine ⟨passing,sourceRows,finish,same.le,bounds.2.1,?_⟩
  exact same ▸ bounds.2.2.1

local notation3 (prettyPrint := false) "completedPath" => nativeCompletion p fit W position free count M bottom installed
  y hy pos hg packet cubePos bank cube scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small
  seedCap time ord i u occupied occupied_le packed scalar X header passing finish

/-- The all-team input of the residue-reader ledger equals the selected
original term's column at every numbered parameter and scalar position. -/
theorem nativeCompletion_totals (c : Fin (parameterCount (2*(k+1)) k s+U)) :
    (∑ t,(completedPath).rows t c) =
      ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c :=
  sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c

open TeamContraction.ProcessorSlots

omit finish in
/-- Select each true native operand receipt once. The very same dependent
return completes the guarded source and certifies the low-memory protection
that the reader later needs. The selected rows are precisely those of the
original numbered history. -/
theorem exists_nativeProtectedCompletion
    (layout : Fin (R+1) → SignedTaskArena.Layout) (arena : Fin (R+1) → StartupArena)
    (physical : ∀ raw t, let rr := canonicalReports X.assigned passing
      let S₀ := X.team rr raw t
      let a₀ := (X.candidate rr raw).1 t
      let mac := install gen (k+1) S₀.routines
      ∃ receipt : PositiveFields.FinishInput t sourceRows (b.physical.tally (k+1)) S₀.pub mac
        (cellBank S₀.pub mac a₀.2.val.2.1 a₀.2.val.2.2) a₀.2.val.2.2 (header.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(S₀.pub 0).val+35 →
        receipt.selected j=a₀.2.val.2.2 j) ∧ (S₀.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header) :
    ∃ H : X.Completion header, H.rows=sourceRows ∧
      (∀ raw t, H.Protected X raw t (layout t) (arena t)) ∧
      ∀ c, (∑ t,H.rows t c) = ∑ t,DiagonalTallyRAM.tallyRow ((assigned p fit W position free count M bottom installed
        y hy pos hg packet cubePos bank ord i u).numberScalars scalar) t c := by
  choose finish evidence using physical
  let H := nativeCompletion p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
    scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u
    occupied occupied_le packed scalar X header passing finish
  refine ⟨H,rfl,?_,?_⟩
  · intro raw t
    obtain ⟨base,kept,frame,place⟩ := evidence raw t
    exact ⟨base,kept,frame,place⟩
  · exact nativeCompletion_totals p fit W position free count M bottom installed y hy pos hg packet cubePos bank cube
      scales b room batchEq candidateEq teamsEq cubeEq alphabetEq fields cover small seedCap time ord i u occupied
      occupied_le packed scalar X header passing finish

variable (reports : NativeReports X.assigned) (raw : Fin ((R+1)*(parameterCount (2*(k+1)) k s+U)*b.physical.tally (k+1)) → Bool)

/-- Across all report guesses and all shared words the native checks recover
the current owner counts of this particular original assignment. -/
theorem nativeCompletion_fields :
    positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw) ↔
      reports = canonicalReports X.assigned passing ∧ raw = PositiveFields.canonicalSubtotals (b.physical.tally (k+1)) sourceRows :=
  (X.completed completedPath).pass_iff reports raw

/-- The actual chosen returning suffix on any passing proposal writes the
integer sum from the original numbered term at its physical output address. -/
theorem nativeCompletion_word (pass : positivePass (X.team reports raw) (X.joined reports raw) (X.candidate reports raw))
    (t : Fin (R+1)) (c : Fin (parameterCount (2*(k+1)) k s+U)) (j : ℕ) (hj : j<b.physical.word (k+1)) :
    let a := (X.candidate reports raw).1 t
    let out := ((X.team reports raw t).finish a (pass.2 t)).val.2.2
    out ((finish raw t).outputBase (header.withSubtotals raw)+(c.val*b.physical.word (k+1)+j)) =
      DiagonalResidueRAM.word (b.physical.word (k+1))
        (((∑ v, DiagonalTallyRAM.tallyRow (nativeTally p fit W position free count M bottom installed y hy pos hg
          packet cubePos bank ord scalar i u) v c).testBit j).toNat) := by
  have read := RoutingISA.Evaluator.UncheckedCandidate.Completion.finish_output X completedPath reports raw pass t c j hj
  exact read.trans (congrArg (fun z : ℕ => DiagonalResidueRAM.word (b.physical.word (k+1)) ((z.testBit j).toNat))
    (sum_nativeRow p fit W position free count M bottom installed y hy pos hg packet cubePos bank ord scalar i u c))

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGuardedReportTransport
section
/-! # Report passing and native finish receipts indexed by the received rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CompactMachine CellMacro.Generator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open BorderVNP.Cube
open scoped Classical BigOperators

/-- The common layout and typed cell lists identify every pre-call passing
proof with the corresponding proof for the assigned row. -/
theorem passing_of_same_rows {T n w : ℕ} {a b : Fin T → ReportLayout}
    {xs : ∀ t,List (AssignedCell (a t))} {ys : ∀ t,List (AssignedCell (b t))}
    (sameLayout : a=b) (sameRows : HEq xs ys)
    (pass : ∀ t c, c∈ys t → c.Passing w n) : ∀ t c, c∈xs t → c.Passing w n := by
  subst b
  obtain rfl := eq_of_heq sameRows
  exact pass

/-- The concrete prepared candidate installed these typed rows and their
report layout. Both identities are definitional on the genuine prepared
source, including the layout of each receiving team. -/
def UncheckedCandidate.UsesRows {axes box lanes selectors symbols n w teams dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) {chart : Fin teams → ReportLayout}
    (cells : ∀ u, List (AssignedCell (chart u))) : Prop :=
  X.layout=chart ∧ HEq X.assigned cells

/-- The actual selected-operand return for every subtotal proposal on one
given original assignment, including the preserved low memory and the
placement of the processor's startup arena. -/
def UncheckedCandidate.ReturnedFinish {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena) : Prop :=
  ∀ (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) raw t, let rr := canonicalReports X.assigned pass
    let team := X.team rr raw t
    let a := (X.candidate rr raw).1 t
    let mac := install gen n team.routines
    ∃ receipt : PositiveFields.FinishInput t rows width team.pub mac (cellBank team.pub mac a.2.val.2.1 a.2.val.2.2)
      a.2.val.2.2 (p.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(team.pub 0).val+35 →
        receipt.selected j=a.2.val.2.2 j) ∧ (team.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header


/-- Choose each actual selected-operand return once and retain its protected
low words together with the checked numerical row it reported. -/
theorem UncheckedCandidate.completeReturned {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena)
    (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) (received : X.ReturnedFinish p rows layout arena)
    (room : width ≤ w) (rowBounds : ∀ t c, rows t c < 2^width) (sumBounds : ∀ c, ∑ t,rows t c < 2^w) :
    ∃ H : X.Completion p, H.rows=rows ∧ ∀ raw t,H.Protected X raw t (layout t) (arena t) := by
  choose start evidence using received pass
  let H : X.Completion p := ⟨pass,rows,start,room,rowBounds,sumBounds⟩
  refine ⟨H,rfl,?_⟩
  intro raw t
  obtain ⟨post,retained,frame,place⟩ := evidence raw t
  exact ⟨post,retained,frame,place⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0128
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointPhysicalPost
section
/-! # The all-team clock from a physical receipt on each returning owned finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open DiagonalTallyCellReports SignedTaskArena

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "pin(" a "," u ")" => (U u).pins (a u).1

variable (used : Fin (R+1) → ℕ) (l : Fin (R+1) → SignedTaskArena.Layout) (A : Fin (R+1) → StartupArena)
    (batch X P L fixed K F H d subt read : ℕ)
local notation3 (prettyPrint := false) "cost" => uniformWindows batch (R+1) X P L K fixed F H

/-- Combine each real local finish, including those obtained from inconsistent
shared subtotals, into the uniform window. On the lead team the claimed bits
are passed to the staged reader. On all other teams the original team number
is retained and the reader's ordinary guard returns immediately. -/
theorem JointClock.ofPhysicalPost
    (before : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
      used u+traceCost pin(a,u).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ (cost).core+(cost).before)
    (arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
      traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ (cost).argumentsCalls)
    (post : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
        Nonempty (PhysicalPost (d:=d) (width:=subt) u (l u) P L F H (U u).pub mac(u) q.val.2.1 q.val.2.2 z))
    (frame : ∀ u, ((U u).pub 0).val=(A u).frame)
    (placement : ∀ u,(A u).next ≤ (l u).cube.header.header)
    (number : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2, (q.val.2.2 ((U u).pub 0).val).val=u.val)
    (rectangle : 512*((R+1)+1)*(d+1)*(w+1)+(7+read) ≤ batch)
    (lead : ∀ (a : JointPrefix id U), let p := (a (0 : Fin (R+1))).2
      ∀ q : Returns callOwnedCells (U 0).pub mac(0) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U 0).pub mac(0) q.val.2.1 q.val.2.2,
      PhysicalPost (d:=d) (width:=subt) (0 : Fin (R+1)) (l 0) P L F H (U 0).pub mac(0) q.val.2.1 q.val.2.2 z →
      ∀ v : Returns leadEntry (U 0).pub mac(0) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ 7+read) :
    JointClock id U used cost := by
  refine ⟨before,arguments,?_,?_⟩
  · intro a u p q z
    obtain ⟨b⟩ := post a u q z
    exact uniform_finish_of_packet b.measured b.occupied b.slots b.localUnits (by omega)
  · intro a u p q z v
    obtain ⟨b⟩ := post a u q z
    change traceCost v.val.1 ≤ batch
    by_cases same : u=0
    · subst u
      exact (lead a q z b v).trans (by omega)
    · have off : u.val≠0 := fun h => same (Fin.ext (by simpa only [Fin.val_zero] using h))
      exact (b.receipt.nonleadTicks (l u) (A u) b.location b.retained (frame u) (placement u) (number a u q)
        off z v).trans (by omega)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
section
/-! # Full native clock on the original returned source tuples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The measured front and constructor on one genuine native prefix, together
with the preserved reader and actual physical receipts for every returning call
and its suffix. All registers, traces and memories come from the same visit. -/
def ChargedVisit {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (used : Fin (R+1) → ℕ)
    (cost : PhaseCharges) (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let v := visits id U p
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  used u+traceCost ((U u).pins p.1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      cost.core+cost.before ∧
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤cost.argumentsCalls ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option maxHeartbeats 1100000 in
include decoder in
/-- The issued source suffices for every supported native tuple: invert the
public routing and reporting returns, keeping the reached memory of every
team, then assemble the calibrated clock on the original tuple. No terminal
consistency is required of the issued reports. -/
theorem PreparedHistoryDecoder.clockFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f))
    (x : {e // PositiveExterior G args pin w e ∧ active e}) :
    let nodes := B ⟨x.val,x.property.1⟩
    let starts := fun i => (nodes i).start
    let used := fun i => (nodes i).used
    ((∀ (tuple : PinStart.JointPrefix id starts) u, let v := PinStart.visits id starts (tuple u)
        used u+traceCost ((starts u).pins (tuple u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let arg := PinStart.afterRoute id starts (tuple u)
        traceCost arg.val.1+privateDirectoryTicks (pub u) arg.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let path := tuple u
        let lib := install SparseExterior.driver n (starts u).routines
        ReaderKept A entryWords indexBits (nodes u).memory ((nodes u).pins path.1).val.2.2 path.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells (pub u) lib path.2.val.2.1 path.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) (pub u) lib call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=tallyDim) (width:=subt) u task P L₀ F H (pub u) lib
              call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock id starts used cost) →
    PinStart.JointClock id starts used cost := by
  intro nodes starts used close
  let original := decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source
  have observations (tuple : PinStart.JointPrefix id starts) :=
    original ⟨⟨x.val,x.property.1⟩,tuple⟩
  exact close (fun tuple u => (observations tuple u).1) (fun tuple u => (observations tuple u).2.1)
    (fun tuple u => (observations tuple u).2.2)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedPostProjection
section
/-! # The argument and post-call part of a charged native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The argument, input reader, and post executions of one original prefix,
with the same continuation register bank in each returned call. -/
def ChargedPost {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (budget : ℕ)
    (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤budget ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)


/-- Join the genuine front cost to the argument and post on this same return. -/
theorem ChargedPost.withFront {R n w a b h K s : ℕ} {id : Cube.TableEntry a b h K s → ℕ}
    {U : Fin (R+1) → PinStart SparseExterior.driver n w} {used : Fin (R+1) → ℕ}
    {cost : PhaseCharges} {task : SignedTaskArena.Layout} {A : StartupArena}
    {entryWords indexBits dim subt P L F H : ℕ} {run : JointPrefix id U} {u : Fin (R+1)}
    (post : ChargedPost id U cost.argumentsCalls task A entryWords indexBits dim subt P L F H run u)
    (front : used u+traceCost ((U u).pins (run u).1).val.1+
      traceCost (visits id U (run u)).profile.val.1+traceCost (visits id U (run u)).routing.val.1 ≤ cost.core+cost.before) :
    ChargedVisit id U used cost task A entryWords indexBits dim subt P L F H run u :=
  ⟨front,post⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootChargeDomains
section
/-! # Clocks and charged visits of one physical boot family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine BorderVNP.Cube

variable {R r time width link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r time width link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin width → Bool}
    (B : (x : {e // PositiveExterior G args pin w e}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {cn cb ch cK cs : ℕ} (id : TableEntry cn cb ch cK cs → ℕ)
    (cost : ScheduleClock.PhaseCharges)

/-- Every exterior with an attained tuple of positive prefixes obeys the
phase clock on this same family of booted original processors. -/
def SupportedBootClock : Prop :=
  ∀ x : {e // PositiveExterior G args pin w e ∧
      PinStart.preCallSupport (fun y u => (B y u).start) id e},
    let nodes := B ⟨x.val,x.property.1⟩
    PinStart.JointClock id (fun u => (nodes u).start) (fun u => (nodes u).used) cost

/-- The reader, argument and returning-call receipts at every team of each
actually attained prefix tuple. -/
def AllBootChargedVisits (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks : ℕ) : Prop :=
  ∀ (x : {e // PositiveExterior G args pin w e})
      (a : PinStart.JointPrefix id (fun v => (B x v).start)) (u : Fin (R+1)),
    PinStart.ChargedVisit id (fun v => (B x v).start) (fun v => (B x v).used)
      cost task A entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks a u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges
section
/-! # Measured native visits recovered on the original boot family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
include decoder in
/-- Inverting the actual finite preparation bijection transports every local
charge to the original bare prefix, preserving every team's reached memory. -/
theorem PreparedHistoryDecoder.chargedVisitsFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f)) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  intro x a u
  exact decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source ⟨x,a⟩ u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedPostCharges
section
/-! # Joining the front and post-call charges on issued returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The issued field fixes the exterior and the full team tuple for both clock bounds. -/
theorem routedBareTuple.chargedVisitsOfPost
    (early : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, let v := PinStart.visits id U (z.2 u)
        (B z.1 u).used+traceCost ((U u).pins (z.2 u).1).val.1+
          traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ cost.core+cost.before)
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A entryWords indexBits tallyDim subt P L₀ F H z.2 u) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
        cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u := by
  intro f z u
  exact (post f u).withFront (early f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
section
/-! # The three measured families on the same issued route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

set_option cleanup.letToHave false

variable (B id cost routed)

/-- The real public boot, pin, profile and routing traces at every field
and team of one issued family. -/
def AllIssuedFront : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, let v := PinStart.visits id U (z.2 u)
      (B z.1 u).used + traceCost ((U u).pins (z.2 u).1).val.1 +
        traceCost v.profile.val.1 + traceCost v.routing.val.1 ≤ cost.core + cost.before

variable (task A entryWords indexBits tallyDim subt P L₀ F H)

/-- The per-team private and terminal receipts on the same full original
tuple recovered from its issued field. -/
def AllIssuedPost : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    let U := fun v => (B z.1 v).start
    ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A
      entryWords indexBits tallyDim subt P L₀ F H z.2 u

/-- Every issued field carries the combined physical charge at each team
of its recovered start and original register bank. -/
def AllIssuedChargedVisits : Prop :=
  ∀ f : Issued, let z := routedBareTuple routed f
    ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
      cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u

variable {B id cost routed task A entryWords indexBits tallyDim subt P L₀ F H}

set_option maxHeartbeats 1400000 in
/-- Join the two charged families at the original routed fields, preserving
the entire phase clock and physical boot and reader inputs. -/
theorem AllIssuedPost.withFront
    (post : AllIssuedPost (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H))
    (front : AllIssuedFront (B:=B) (id:=id) (routed:=routed) (cost:=cost)) :
    AllIssuedChargedVisits (B:=B) (id:=id) (routed:=routed) (cost:=cost) (task:=task) (A:=A)
      (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
      (P:=P) (L₀:=L₀) (F:=F) (H:=H) := by
  unfold AllIssuedFront at front
  unfold AllIssuedPost at post
  unfold AllIssuedChargedVisits
  exact routedBareTuple.chargedVisitsOfPost (B:=B) (id:=id) (cost:=cost) (routed:=routed) front post

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalIssuedSupportedReader
section
/-! # Reader operands on every supported return from a measured source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Diagonal

section Sources

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The reader words observed on each reconstructed bare source survive on
every supported prefix of the same boot and continuation. -/
theorem PreparedHistoryDecoder.supportedReaderKept
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    (observed : ∀ f : Issued, let z := routedBareTuple routed f
      let b := B z.1 u
      ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 := by
  let predicate := fun y : Bare => let b := B y.1 u
    ReaderKept A entryWords indexBits b.memory (b.pins (y.2 u).1).val.2.2 (y.2 u).2.val.2.2
  exact decoder.issuedNative routed predicate observed ⟨⟨z.1.val,z.1.property.1⟩,z.2⟩

end Sources

section Charged

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The measured post of the clock protects the same reader on a supported
return. The decoder fixes the heterogeneous bare prefix types before its
routed source and the later continuation are instantiated. -/
theorem PreparedHistoryDecoder.supportedKeptOfChargedPost
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (task : SignedTaskArena.Layout) (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    {budget tallyDim subt publicCost localCost finishCost readCost : ℕ}
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      PinStart.ChargedPost id (fun v => (B z.1 v).start) budget task A entryWords indexBits
        tallyDim subt publicCost localCost finishCost readCost z.2 u)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 :=
  decoder.supportedReaderKept routed limit burst room next A entryWords indexBits u (fun f => (post f).2.1) z

end Charged

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRecoveredIssuedPost
section
/-! # The original boot charges from front and post on the registered route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
set_option cleanup.letToHave false in
set_option maxHeartbeats 1500000 in
include decoder in
/-- The original route inverse recovers all charges on every bare tuple
directly from the front and post families on that same issued field. -/
theorem PreparedHistoryDecoder.bareChargesOfPost
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (front : AllIssuedFront id B routed cost) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  have combined := post.withFront front
  unfold AllIssuedChargedVisits at combined
  exact decoder.chargedVisitsFromIssued routed task A cost entryWords indexBits tallyDim subt P L₀ F H combined

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalProfilePostBootCharge
section
/-! # The original boot clock from the observed profile and nominal post -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

set_option cleanup.letToHave false in
set_option maxHeartbeats 1700000 in
include decoder in
/-- On each original issued field, pay the front with its own observed
header and decoded history; transport that charge and the post back to the
same original bare tuple. -/
theorem PreparedHistoryDecoder.bareChargesFromMeasuredProfile
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (profile : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c = p.bits) → code h = p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)),
        frontCost(x,a,u) ≤ cost.core + cost.before) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  apply decoder.bareChargesOfPost routed task A cost entryWords indexBits tallyDim subt P L₀ F H post
  unfold AllIssuedFront
  intro f z starts u
  exact routedBareTuple.prefixEarly (B:=B) (cost:=cost) routed profile f u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedLeadPacket
section
/-! # Lead reader input at the actual joint-header boot and supported positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins ProcessorSlots

/-- Selecting the positive branch updates register ten. Every saved
register read by the broadcast frame and the full boot memory agree. -/
theorem BootHeaderState.branchRegister {w d : ℕ} {l : Pins.Layout} {F : ProcessorFields l} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {s : Bank w} {m : Memory w}
    (h : BootHeaderState F f A ref pub hdr s m) (flag : Word w) :
    BootHeaderState F f A ref pub hdr (Function.update s 10 flag) m := by
  refine ⟨h.input,h.frame,h.core,h.extension,h.entry,h.reference,h.header,?_⟩
  simpa [BroadcastFrame.Stable,readings,Function.update] using h.registers

end TeamContraction.JointHeader

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local notation "bits" => (pairedTableParameters (k+1) s+2)*psize
local notation "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local notation3 (prettyPrint := false) "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- Install the ordinary and packed operands first, then read the packet at
the actual positive program's memory. The selected row is the spelling of
this native prefix's own pin guesses. -/
noncomputable def ChosenReader.leadPacketOfBootedSource {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B next T p stored ceiling endRoom kept
  have bounds := reader.chosen_packet_pin_bounds physical P site fit values starts totals extension L 0 positiveHeader copies ceiling
  have boot := stored.branchRegister (B.memory (W.transferFrame 0 (args 0).header (args 0).dst).dst)
  have inputs := SignedTaskArena.joint_ordinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    (reader.siteOperandsWith physical P ordinary place fit L.header) dir (freeStartWith physical r 32 64 w n)
    pack bootStripe geom bootBits geomBits strings 0
  exact ⟨extension 0,star,ext,f,off,A.copied,header,boot,(B.outputs p.1).1,inputs.2.2.2.2.2,
    bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1,
    bounds.2.2.2.2.2.2,endRoom,kept⟩


/-- Transport the real lead packet across the decoded pin spelling of a
reconstructed physical prefix. Only the lead team chooses these bits, so
applying the joint pin wiring to its inverse yields exactly the requested row. -/
def ChosenReader.LeadPacketAt.decodedRow {x b h j z sites t wires length : ℕ} {Edge : Type}
    {id : TableEntry x b h j z → ℕ} {gen : Fragment IO} {team : PositiveTeam id gen n w} {phase : team.Prefix}
    {l : SignedTaskArena.Layout} {A : StartupArena} {W : Wiring R sites t bits link wires length Edge}
    {row src col : Fin bits → Bool} (data : reader.LeadPacketAt l A W team phase row col)
    (ib hb sb : Fin (R+1) → ℕ)
    (digits : List.ofFn row=List.ofFn ((W.jointGuess ib hb sb).symm src 0)) :
    reader.LeadPacketAt l A W team phase src col := by
  have lead : (W.jointGuess ib hb sb).symm src 0=src := (W.jointGuess ib hb sb).apply_symm_apply src
  exact (List.ofFn_injective digits |>.trans lead) ▸ data

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0129
section


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedEmit
section
/-! # The complete native record kernel for an inner shortening node

All pins, clipping and count circuits, shared endpoint fields, old record
rekeying and fresh row writers are fixed by the schedule and node before
the selected children or histogram are known.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)

local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "ports" => (header.nested k V i.val).parallel k (V i.val)

variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val) (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)

/-- Projection of the true old child geometry, before any histogram. -/
def geoPin (z : Fin k × geo i.val) : input := .inl (z.1,.inl (.inl z.2))

/-- The complete shared prepared context used by the record emitters. -/
noncomputable def sourceWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input ctx :=
  Shared.source (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next

/-- The merged old site rectangle is a literal initial interval of the current physical sites. -/
theorem rawFit {D m old seeds output w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (rect : output = siteCapacity e old seeds) (fit : output ≤ 2^w) : old ≤ 2^w :=
  (Nat.le_add_right old (seeds*Fintype.card (TemplateSite e))).trans (rect.symm.le.trans fit)

/-- The true old work width or complete staged extent at the flattened child row. -/
noncomputable def oldWord (extent : Bool) : Fin (k*V i.val) → Fin w → ctx :=
  fun row j =>
    let a := finProdFinEquiv.symm row
    Shared.input (.inl (a.1,.inl (.inr (a.2,extent,j))))

/-- The exposed selected populations and the checked histogram digits drive the one fixed pass. -/
noncomputable def operands := selectedPass e (O) (Shared.selected (X := input) (Z := ww (i.val+1)) (rows := k*E i.val) (w := w))
  (fun a u j => Shared.input (.inr (a,u,j))) hm

/-- Every old local record is routed from its genuine child tape and old physical owner key. -/
noncomputable def carry : Frame ctx (FrozenTape.Pins (Fin k × S.Rows) (Fin k × S.Payload) w) :=
  let fit := rawFit e (rect i) (fits i)
  carryFrame ((Nat.le_mul_of_pos_left _ hk).trans fit) fit (fun z => Shared.input (.inl (z.1,.inr z.2)))

/-- The old widths are masked by measured occupancy and the fixed ports use their true grouped headers. -/
noncomputable def oldFields : Fields (k*V i.val) (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx := OldFields.fields
  (mapColumns (Shared.operand (X := input) (Z := ww (i.val+1))) (O).col)
  (rawFit e (rect i) (fits i)) (ports).host (ports).width

/-- Select the actually returned geometry or the shared constant bit. -/
def resultPin : ((geo (i.val+1)) ⊕ Bool) → ctx := Sum.elim (Shared.widths ∘ Sum.inl) Shared.literal

/-- Successor incidence fields in the exact fixed site/cable rectangles. -/
noncomputable def newFields : Fields (siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (edgeCapacity e (k*E i.val) (Fintype.card (A i))) (Parallel.nestedCapacity k np (i.val+1)) 1 w 0 w ctx :=
  let pin := fun z : Shortening.PublicEndpoints.Inputs
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (V (i.val+1)) (E (i.val+1)) w w => (Sum.inr (Sum.inr z) : geo (i.val+1))
  @Ports.sharedResultFields (Parallel.nestedCapacity k np (i.val+1)) (V (i.val+1)) (E (i.val+1))
    (siteCapacity e (k*V i.val) (Fintype.card (A i))) (edgeCapacity e (k*E i.val) (Fintype.card (A i))) w
    (Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (path.asPath.depth last high (i.val+1)+1) ⊕ ↥(path.catalog (i.val+1)))
    (geo (i.val+1)) ctx ports (fits i) pin (rect i) (edgeRect i) (resultPin r i S)

/-- Actual output-present wire for each slot of the static sewn cable rectangle. -/
noncomputable def newOccupied (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) : ctx :=
  let row : Fin (E (i.val+1)) := Fin.cast (edgeRect i).symm a
  let pin : geo (i.val+1) := Sum.inl row
  let get : ((geo (i.val+1)) ⊕ Bool) → ctx := resultPin r i S
  get (Sum.inl pin)

/-- Static membership of a grouped exterior port in the occupied physical directory. -/
noncomputable def portUsed (u : Fin (Parallel.nestedCapacity k np (i.val+1))) :=
  decide (u ∈ Set.range (Parallel.nestedPorts k leaf (i.val+1)))

/-- Select the scheduled output coordinates using the native frame's existing finite enumeration. -/
noncomputable def keepPins {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old) : @Frame I New fi fn := @Frame.select I Old New fi fo fn f wire

/-- The four actual chronological record writers operating on one prepared assignment. -/
noncomputable def emit : Frame ctx (FrozenTape.Pins
    (ProgramSchemas.innerRound path last high k E np w i S).Rows (ProgramSchemas.innerRound path last high k E np w i S).Payload w) :=
  let raw := FrozenTape.Node.frame (D := D) (m := m) (s := k*V i.val) (old := k*E i.val) (n := Fintype.card (A i))
    (np := Parallel.nestedCapacity k np (i.val+1)) (C := 1) (C' := siteCapacity e (k*V i.val) (Fintype.card (A i)))
    (d := w) (d' := w) (k := 0) (k' := w) (w := w) («A» := A i) (σ := ctx)
    (R := Fin k × S.Rows) (B := Fin k × S.Payload) e (0,false) hm (r.directorySeed i).toEmbedding (carry r i S rect fits)
    (oldFields r i S header rect fits) (Views.literalFields (newFields r i S header rect edgeRect fits) Shared.literal)
    (operands r i S hm).cut (operands r i S hm).counts (oldWord r i S false) (oldWord r i S true)
    (Shared.selected ∘ (O).col.occupied) (portUsed (k := k) i leaf) (newOccupied r i S edgeRect)
  keepPins raw (fun z => z)


/-- Full checked inner step, including every saved public geometry/work bit, all frozen
record bits and the very same bank acceptance flag. -/
noncomputable def nodeWith (next : Frame
      ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
        Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit)) : Frame input
    ((ProgramSchemas.innerRound path last high k E np w i S).Output (geo (i.val+1)) (V (i.val+1)) w w ⊕ Unit) :=
  Shared.install (O) (geoPin (path := path) (last := last) (high := high) (V := V) (E := E) (w := w) (k := k) i S)
    next (emit r i S header leaf rect edgeRect fits hm)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedEmitReadback
section
/-! # Gate count and bit values under reindexing of the frozen node's output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open VPVNP.VerifierNetwork

variable {I Old New : Type} {fi : Fintype I} {fo : Fintype Old} [fn : Fintype New]
    (f : @Frame I Old fi fo) (wire : New → Old)

/-- Selecting the chronological format's output wires preserves the gate count. -/
@[simp] theorem keepPins_size : @Frame.size I New fi fn (keepPins f wire) = @Frame.size I Old fi fo f :=
  @Frame.select_size I Old New fi fo fn f wire

/-- The selected wire is the computed bit of the actual emitter, using its source enumeration. -/
theorem keepPins_eval (x : I → Bool) :
    @Frame.eval I New fi fn (keepPins f wire) x = (@Frame.eval I Old fi fo f x) ∘ wire :=
  funext (@Frame.select_eval I Old New fi fo fn f wire x)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNamedReady
section
/-! # The actual selected population rows at the common static seed and old-slot types -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.StaticRows DirectoryCircuit

variable {D m rows V seeds n' b w : ℕ} {K : Type*} [Field K] {P A σ : Type} {bits : P → ℕ}
    (e : PaidIdentity K D m) (pop : PublicPopulation.Pins (Fin rows) σ b w) (col : Columns σ rows D w)
    (code : A ↪ Fin (2^b)) (seed : A ≃ Fin seeds) (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (orient : p.layout.Edge → Bool)
    (sites : p.layout.Site ↪ Fin V) (slot : p.layout.Edge ↪ Fin rows) (x : σ → Bool)

/-- Changing only the type-level seed count keeps all actual measured fields,
including the pointer to the chosen dummy site at every vacant candidate. -/
theorem ready_reseed (h : seeds = n')
    (source : ∃ dummy, Ready e pop col code seed p bin orient sites slot dummy x) :
    ∃ dummy, Ready e pop col code (seed.trans (finCongr h)) p bin orient sites slot dummy x := by
  cases h
  exact source

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows Shortening.PublicDenseReceipt
open Epoch Epoch.Round Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m b k last high w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    {σ : Type} (select : (r.operands i).Pin → σ) (x : σ → Bool)

local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "source" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × path.StatePins last high V E w i.val => (c z.1).val.words z.2)

set_option backward.isDefEq.respectTransparency false in
/-- The retained selected rows are ready for the literal shared source, using
the same stage-wide seed ordering as the public work and tape circuits. -/
theorem frozen_ready (read : x ∘ select = (O).frame.eval words) :
    (st).perm = (O).perm ∧ ∃ dummy,
      Ready e (mapPins select (O).pop) (mapColumns select (O).col) (O).code (r.directorySeed i)
        source (st).bin (st).positive site slot dummy x := by
  have stage := r.operand_read i c
  refine ⟨stage.1,?_⟩
  have sizes : r.seedCount i = Fintype.card (Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
      (path.asPath.depth last high (i.val+1))) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (r.seedCode i)).symm
  have sr := ready_reseed e (O).pop (O).col (O).code (r.seedCode i) source (st).bin (st).positive
    site (parallelName fun j => (c j).val.names.cables) ((O).frame.eval words) sizes stage.2
  have ids : parallelName (fun j => (c j).val.names.cables) = slot :=
    DFunLike.ext _ _ fun z => Fin.ext ((r.installed i c).slots z).symm
  rw [ids,← read] at sr
  obtain ⟨dummy,ready⟩ := sr
  exact ⟨dummy,ready_map e select (O).pop (O).col (O).code (r.directorySeed i) source (st).bin (st).positive
    site slot dummy x ready⟩

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenFixedInstall
section
/-! # The fixed schedule's cable rectangle installs the attained private program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing.DirectoryCircuit Packing Packing.Inherited Packing.Inherited.FrozenTape
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (port : P ↪ Fin np)
    (names : ∀ i : Fin b, Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1)) → ℕ)
    (position : e.Entry → ℕ) (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    {R B : Type*} (S : Schema R B) {d : ℕ} (out : FrozenTape.Pins R B d → Bool)

local notation3 (prettyPrint := false) "A" => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout (st).slot
local notation3 (prettyPrint := false) "site" => siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "port₁" => Parallel.nestedPorts k port (i.val+1)
local notation3 (prettyPrint := false) "edge" => outputRows e (st).input (st).label (st).perm (st).orient (0,false) q oldID (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "physical" => r.resultCableRows i c q

set_option backward.isDefEq.respectTransparency false in
/-- The one physical kernel may use the fixed edge capacity throughout. Its site
and cable numbers still install the true saved private programs. -/
theorem fixed_installed_tape (sv : V (i.val+1) = siteCapacity e (k*V i.val) (Fintype.card A))
    (se : E (i.val+1) = edgeCapacity e (k*E i.val) (Fintype.card A))
    (img : S.Image out ((site).trans Fin.valEmbedding)
      (roundSites e (st).input (st).label (st).perm (st).orient (0,false) q (names i) position site physical port₁
        (fun z => (old z.1 z.2).program)
        (fun v => Layer.orderedCuts (st).input oldID port₁ v e (st).label (st).perm (names i) (st).orient (0,false) q physical))) :
    S.Image out ((r.program.advance i c q).val.names.sites.trans Fin.valEmbedding)
      (fun v => (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows port names) position i c q old v).program) := by
  apply r.installed_tape i c q port names position old S out sv se
  exact round_image_cast e (st).input (st).label (st).perm (st).orient (0,false) q site site physical edge
    oldID port₁ (names i) position (fun z => (old z.1 z.2).program) S out rfl
    (congrArg (fun z => edgeCapacity e z (Fintype.card A)) (r.installed i c).capacity.symm)
    (fun _ => rfl) (fun _ => rfl) img

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNodeSchedule
section
/-! # Immutable record writers on the selected physical history

Each writer is the same carry, clipped-band, histogram, birth and hook frame
used by the public history semantics. Its inputs are aliases for the selected
source operands, the histogram digits, the saved cable directory and the
child's immutable records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Local gate bound for the immutable writer at a particular scheduled node.
The carry uses its physical child and joined site addresses. The compiled
operand passes are shared by all counts, saved programs and valuations. -/
def NodeWork (hm : 0 < m) (start t : ℕ) (i : Fin S.rounds) (base L C p : ℕ) : Prop :=
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let w := 60*L
  ∀ (I A σ : Type) [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
    O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
    ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
    let pass := selectedPass e O selectPin guess hm
    ∀ (R B : Type) [Fintype R] [Fintype B], Fintype.card R ≤ priorSlots S start base t i →
      ∀ (oldRoom : shape.sites ≤ 2^w) (joinRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins R B w → σ) (seed : A ≃ Fin nSeeds)
        {cells cells' cellWidth cellWidth' : ℕ} (oldF : Fields old.sites old.edges np cells w cellWidth w σ)
        (newF : Fields (siteCapacity e old.sites nSeeds) (edgeCapacity e old.edges nSeeds) np cells' w cellWidth' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ)
        (ports : Fin np → Bool) (successor : Fin (edgeCapacity e old.edges nSeeds) → σ),
        (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
          oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤ rowWork C V L p old

/-- All immutable record writers satisfy the same rectangle estimate. The
constant and degree precede every input length, processor count and chosen
stage. Earlier row slots include both subdivision and all inner rounds. -/
theorem eventually_frozen_node_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ base : ℕ, base ≤ C₀*physicalRows (bottom (D := D) start) →
      ∀ t < epochs s.τ n, ∀ i : Fin S.rounds, NodeWork S hm start t i base (logWidth r n) C p := by
  let G := passCoefficient e hm
  let p := passDegree e hm
  obtain ⟨H,carry⟩ := eventually_carry_cost S s C₀
  let z := writerWidth S
  let bank := Node.nodeCoefficient e (0,false)
  let factor := sewFactor e (bins S)
  let C := H+2*((bins S+2)*G*z^p)+bank*factor*(z+1)^3
  let exp := max 4 p
  refine ⟨C,exp,?_⟩
  filter_upwards [carry,eventually_ranges S s (fun _ => 0) (fun _ => 0),eventually_ge_atTop 1] with n bound ranges hn
  intro r hr start base hb t ht i
  let shape := before S start t i
  let old := shape.parallel S.fanIn
  let V := CoverScale.sites (Cube D) start
  let nSeeds := seedCount S start t i
  let lev := stageLevel S start t (i.val+1)
  let np := portSlots S start t (i.val+1)
  let L := logWidth r n
  let w := 60*L
  intro I A σ _ _ _ O key selectPin guess pass R B _ _ cardR oldRoom joinRoom childPin seed cells cells' cw cw' oldF newF work extent occupied ports successor
  have rdy := (ranges r hr).2 t ht i
  obtain ⟨hZ,word,sort,terms,after⟩ := writer_ranges S rdy hn hr
  have seedCard : Fintype.card A = nSeeds := (Fintype.card_congr seed).trans (Fintype.card_fin _)
  have source : pass.cut.size+pass.counts.size ≤ (old.edges+nSeeds+1)*G*(z*L)^p := by
    rw [←seedCard]
    exact selectedPass_size e O selectPin guess hm hZ (by rw [key,seedCard]; exact sort) terms
  have carryCost := (carryFrame_size oldRoom joinRoom childPin).trans (bound r hr base hb t ht i _ cardR)
  have portsFit : np ≤ old.sites := by
    change S.fanIn^(i.val+1)*_ ≤ S.fanIn*shape.sites
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((ports_fit S start).2 t i)
  let next := old.sew e nSeeds
  have after' : Nat.clog 2 (12*(next.sites+next.edges+1)) ≤ z*L := by
    rw [before_next] at after
    exact after
  have raw := Node.frame_cubic e (0,false) hm seed.toEmbedding (carryFrame oldRoom joinRoom childPin)
    oldF newF pass.cut pass.counts work extent occupied ports successor portsFit ⟨word,word,word,after'⟩
  have hL : 1≤L := by
    rw [show L=Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact (by decide : 1≤Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr]))
  have seedSize := (ranges r hr).1 t i
  change nSeeds ≤ V*bins S at seedSize
  have rows : old.edges+nSeeds+1 ≤ (bins S+2)*old.volume V := by
    unfold Shape.volume
    nlinarith only [seedSize,Nat.zero_le ((bins S)*(old.sites+old.edges+1))]
  have sewn : next.sites+next.edges+1 ≤ factor*old.volume V :=
    (show next.sites+next.edges+1 ≤ next.volume V by unfold Shape.volume; omega).trans (Shape.sew_volume e old _ _ _ seedSize)
  have wl : z*L+1 ≤ (z+1)*L := by nlinarith only [hL]
  have scale (j : ℕ) (hj : j ≤ exp) := Nat.pow_le_pow_right hL hj
  have cuts := source.trans (Nat.mul_le_mul_right ((z*L)^p) (Nat.mul_le_mul_right G rows))
  have twice : 2*pass.cut.size+2*pass.counts.size ≤ 2*((bins S+2)*old.volume V*G*(z*L)^p) := by omega
  apply raw.trans
  change _ ≤ C*old.volume V*L^exp
  calc
    _ ≤ H*old.volume V*L^4 + 2*((bins S+2)*old.volume V*G*(z*L)^p) + bank*(factor*old.volume V)*((z+1)*L)^3 := by
      rw [Nat.add_assoc (carryFrame oldRoom joinRoom childPin).size]
      exact Nat.add_le_add (Nat.add_le_add carryCost twice) (Nat.mul_le_mul (Nat.mul_le_mul_left bank sewn) (Nat.pow_le_pow_left wl _))
    _ = H*old.volume V*L^4 + 2*((bins S+2)*G*z^p)*old.volume V*L^p + bank*factor*(z+1)^3*old.volume V*L^3 := by rw [mul_pow]; ring
    _ ≤ H*old.volume V*L^exp + 2*((bins S+2)*G*z^p)*old.volume V*L^exp + bank*factor*(z+1)^3*old.volume V*L^exp := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (scale 4 (le_max_left ..))) (Nat.mul_le_mul_left _ (scale p (le_max_right ..)))) (Nat.mul_le_mul_left _ (scale 3 (by dsimp only [exp]; omega)))
    _ = _ := by dsimp only [C]; ring

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTreeWork
section
/-! # Gate budget for the complete tree of immutable command writers

The old-source mask and the selected tape writer run beside the real
width-augmented successor. All previous records use the actual selected
format's row count. The total estimate charges every occurrence of these
frames in the rooted tree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Shortening.StaticRows
open Shortening.PublicDenseReceipt PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal TeamScales Filter CellAddressCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

omit [NeZero D] in
/-- The old presence mask, two literals, and the immutable writer fit one public
rectangle bound. Geometry and its width extension are charged separately by
the sizes of the two source frames appearing in this very circuit. -/
theorem Shared.install_rowWork {M V L C p : ℕ} (shape : Shape) (rows : M ≤ shape.edges) (hL : 1≤L)
    {Input MeasuredInput A Widths Tape : Type} [Fintype Input] [Fintype MeasuredInput] [Fintype Widths] [Fintype Tape]
    (O : Operands MeasuredInput A D M (60*L)) (fromGeo : MeasuredInput → Input) (next : Frame Input (Widths ⊕ Unit))
    (emit : Frame (Shared.Context Input O.Pin Widths M (60*L)) Tape) (bound : emit.size ≤ rowWork C V L p shape) :
    (Shared.install O fromGeo next emit).size ≤ O.frame.size+next.size+rowWork (C+186) V L (max 1 p) shape := by
  let v := shape.volume V
  have v₁ : 1 ≤ v := by unfold v Shape.volume; omega
  have e' : M ≤ v := rows.trans (by unfold v Shape.volume; omega)
  have unit : 1 ≤ v*L := Nat.mul_pos v₁ hL
  have mask : (M*(60*L)+2)*3 ≤ 186*v*L := by nlinarith only [unit,Nat.mul_le_mul_right L e']
  have h₁ : L ≤ L^(max 1 p) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p)
  have hp := Nat.pow_le_pow_right hL (le_max_right 1 p)
  have both : (M*(60*L)+2)*3 + emit.size ≤ rowWork (C+186) V L (max 1 p) shape :=
    (Nat.add_le_add mask bound).trans ((Nat.add_le_add (Nat.mul_le_mul_left (186*v) h₁)
      (Nat.mul_le_mul_left (C*v) hp)).trans_eq (by unfold rowWork; dsimp only [v]; ring))
  have total := Shared.install_size O fromGeo next emit
  omega

/-- Price the selected writer on any prior format that fits the scheduled
row slots, with the actual seed and port types carried through their
cardinality equalities. -/
theorem NodeWork.on_rows {hm : 0 < m} {start baseRows t L C p : ℕ} {i : Fin S.rounds}
    (prior : Format) (rows : Fintype.card prior.Rows ≤ priorSlots S start baseRows t i)
    (bound : NodeWork S hm start t i baseRows L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  intro old w lev I A σ _ _ _ O key selectPin guess pass s np seedSize numPorts
  subst s; subst np
  intro seed oldRoom newRoom childPin cells cells' cw cw' oldF newF work extent occupied ports successor
  exact bound I A σ O key selectPin guess prior.Rows prior.Payload
    rows
    oldRoom newRoom childPin seed oldF newF work extent occupied ports successor

/-- Apply the budget to the actual carried schema and true scheduled seed and
port cardinalities, allowing the address types to use their physical names. -/
theorem NodeWork.on_format {hm : 0 < m} {start t T L C p : ℕ} {i : Fin S.rounds}
    (base : Format) (deep : S.floor+1+S.drop*T ≤ start) (ht : t<T)
    (bound : NodeWork S hm start t i (Fintype.card base.Rows) L C p) :
    let old := (before S start t i).parallel S.fanIn
    let w := 60*L
    let prior := ProgramSchemas.stage S start w base t i
    let lev := stageLevel S start t (i.val+1)
    ∀ {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D old.edges w),
      O.keyBits = operandBits D (S.source.pattern i).bins.Bin lev →
      ∀ (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      let pass := selectedPass e O selectPin guess hm
      ∀ {s np : ℕ}, s = seedCount S start t i → np = portSlots S start t (i.val+1) →
        ∀ (seed : A ≃ Fin s) (oldRoom : (before S start t i).sites ≤ 2^w) (newRoom : old.sites ≤ 2^w)
        (childPin : Fin S.fanIn × Pins prior.Rows prior.Payload w → σ)
        {cells cells' cw cw' : ℕ} (oldF : Fields old.sites old.edges np cells w cw w σ)
        (newF : Fields (siteCapacity e old.sites s) (edgeCapacity e old.edges s) np cells' w cw' w σ)
        (work extent : Fin old.sites → Fin w → σ) (occupied : Fin old.edges → σ) (ports : Fin np → Bool)
        (successor : Fin (edgeCapacity e old.edges s) → σ),
          (Node.frame e (0,false) hm seed.toEmbedding (carryFrame oldRoom newRoom childPin)
            oldF newF pass.cut pass.counts work extent occupied ports successor).size ≤
            rowWork C (CoverScale.sites (Cube D) start) L p old := by
  exact NodeWork.on_rows S (ProgramSchemas.stage S start (60*L) base t i)
    (ProgramSchemas.stage_slots S start (60*L) base deep ht i i.isLt.le).le bound

/-- The sum of the actual per-node ceilings, including the old presence mask,
is strictly below the paper's public-work exponent. The same fixed constants
bound the physical node circuits for every reached level and base format. -/
theorem eventually_frozen_tree_work {a x : ℕ} (hm : 0 < m) (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C p : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let start := CoverScale.initialDepth (Cube D) r n
      let T := epochs s.τ n
      let V := CoverScale.sites (Cube D) start
      let L := logWidth r n
      (∀ base ≤ C₀*physicalRows (bottom (D := D) start), ∀ t < T, ∀ i : Fin S.rounds, NodeWork S hm start t i base L C p) ∧
      (treeWork S.fanIn S.rounds T (fun t i => rowWork (C+186) V L (max 1 p) ((before S start t i).parallel S.fanIn)):ℝ)
        < r*(n:ℝ)^(915/1000:ℝ) := by
  obtain ⟨C,p,localWork⟩ := eventually_frozen_node_work S hm s C₀
  obtain ⟨ω,hω,tree⟩ := eventually_treeWork S s (C+186) (max 1 p)
  refine ⟨C,p,ω,hω,?_⟩
  filter_upwards [localWork,tree,eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n local' total ranges
  intro r hr hrmax start T V L
  exact ⟨local' r hr,total r hr hrmax (ranges r hr).1 _ (fun _ _ => le_rfl)⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSelectedCarry
section
/-! # Uniform cost of the literal carried-tape circuit of a selected round -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- At every selected subround the actual finite schema's row count pays
for the literal fixed carry circuit used by the named saved-directory proof.
The one coefficient is chosen before the input, parallelism and base format. -/
theorem eventually_stage_carry {a x : ℕ} (s : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D := D) start) →
      S.floor+1+S.drop*(epochs s.τ n) ≤ start →
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds,
        let shape := before S start t j
        let fmt := stage S start w base t j
        ∀ {σ : Type*} [Fintype σ] (oldRoom : shape.sites ≤ 2^w) (newRoom : S.fanIn*shape.sites ≤ 2^w)
          (childPin : Fin S.fanIn × Pins fmt.Rows fmt.Payload w → σ),
          (carryFrame oldRoom newRoom childPin).size ≤ rowWork C V (logWidth r n) 4 (shape.parallel S.fanIn) := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S s C₀
  refine ⟨C,?_⟩
  filter_upwards [hC] with n budget
  intro r hr start V w base small deep t ht j shape fmt σ inst oldRoom newRoom childPin
  apply (carryFrame_size oldRoom newRoom childPin).trans
  apply budget r hr (Fintype.card base.Rows) small t ht j
  exact (stage_slots S start w base deep ht j j.isLt.le).le

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPrepCarryBudget
section
/-! # Rekeying every inherited record at the real subdivision boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Cover BorderVNP.Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Reserving additional physical sites only increases the cost of this concrete padded sort. -/
theorem lookupCost_mono_slots {a b : ℕ} (h : a≤b) (queries d w : ℕ) :
    lookupCost a queries d w ≤ lookupCost b queries d w := by
  let x := Nat.clog 2 (a+queries)
  let y := Nat.clog 2 (b+queries)
  have hxy : x≤y := Nat.clog_mono_right 2 (Nat.add_le_add_right h queries)
  unfold lookupCost
  change 2^x * _ ≤ 2^y * _
  gcongr

/-- For the actual old format at any outer level, all owner queries in the
input subdivision fit a fixed quartic logarithm per reserved source row.
The entire outer fan is included, even when the intermediate format has
accumulated many retired record slots. -/
theorem eventually_subdivision_carry {a x : ℕ} (scale : EpochScales S a x) (C₀ : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      let V := CoverScale.sites (Cube D) start
      let w := 60*logWidth r n
      ∀ base : Format, Fintype.card base.Rows ≤ C₀*physicalRows (bottom (D:=D) start) →
      S.floor+1+S.drop*(epochs scale.τ n) ≤ start →
      ∀ t < epochs scale.τ n,
        let shape := boundaryShape S start t
        let fmt := epoch S start w base t
        EnrichedOuter.fan S * lookupCost shape.sites (Fintype.card fmt.Rows) w w ≤ rowWork C V (logWidth r n) 4 shape := by
  obtain ⟨C,hC⟩ := eventually_carry_cost S scale C₀
  let F := S.fanIn * (2*interiors S+1)
  refine ⟨EnrichedOuter.fan S*C*F,?_⟩
  filter_upwards [hC] with n bound
  intro r hr start V w base small deep t ht shape fmt
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let sub := shape.subdivide (interiors S)
  let request := Fintype.card fmt.Rows
  have req : request ≤ priorSlots S start (Fintype.card base.Rows) t first.val := by
    change Fintype.card (epoch S start w base t).Rows ≤
      epochSlots S.fanIn S.rounds (subdividedSlots S start) (freshSlots S start) (Fintype.card base.Rows) t+subdividedSlots S start t
    rw [epoch_slots S start w base deep ht.le]
    exact Nat.le_add_right _ _
  have join := bound r hr (Fintype.card base.Rows) small t ht first request req
  change 1+S.fanIn*lookupCost sub.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) at join
  have monotone := lookupCost_mono_slots (Nat.le_add_right shape.sites (interiors S * shape.edges)) request w w
  have one : lookupCost shape.sites request w w ≤ rowWork C V (logWidth r n) 4 (sub.parallel S.fanIn) :=
    monotone.trans ((Nat.le_mul_of_pos_left _ S.positiveFanIn).trans ((Nat.le_add_left _ 1).trans join))
  have subvol : (sub.parallel S.fanIn).volume V ≤ F*shape.volume V :=
    ((sub.parallel_volume S.positiveFanIn V).trans (Nat.mul_le_mul_left _ (shape.subdivide_volume _ _))).trans_eq
      (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ EnrichedOuter.fan S*(C*((sub.parallel S.fanIn).volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ one
    _ ≤ EnrichedOuter.fan S*(C*(F*shape.volume V)*(logWidth r n)^4) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ subvol))
    _ = _ := by unfold rowWork; ring

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNativePreRead
section
/-! # The complete prepared history on the machine's original grouped port numbering

The outer port capacity is recursively flattened in the named run and written
as a power in the frozen schema. The resulting equality of capacities changes
the type of the public header while preserving its numerical coordinates and
the genuine private site programs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : FrozenTape.Format) (t : ℕ) (ht : t<T)

variable (p : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start))
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (fit : (before S start t 0).sites ≤ 2^w)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)

local notation3 "comp" => C.atLevel t ht
local notation3 "Fmt" => ProgramSchemas.epoch S start w base t
local notation3 "nextFmt" => ProgramSchemas.stage S start w base t 0

private theorem installed_port_cast {n n' : ℕ} (port : Port (fan S) P t ↪ Fin n) (hn : n=n') (i : Fin (fan S)) :
    (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows (port.trans (finCongr hn).toEmbedding) (seeds t)) c old i =
      (comp).epoch.installedPrivatePrograms ((comp).program.privateSiteRows port (seeds t)) c old i := by
  subst n'
  have same : (port.trans (finCongr (rfl : n=n)).toEmbedding) = port := DFunLike.ext _ _ fun _ => rfl
  rw [same]

/-- The complete prepared tape, on exactly the `Compiled.privateSiteRows` consumed by the
native history replay. All address guards follow from the actual child capacity and word fit. -/
theorem tapePre_native_image (i : Fin (fan S))
    (read : ∀ j, Boundary.WidthReads (c j).val (old j) (fun z => x (j,.inl z)))
    (previous : (Fmt).schema.Image (fun z => x (i,.inr z)) ((c i).val.rows.site.trans Fin.valEmbedding)
      (fun v => (old i v).program))
    (portOK : (p.outer S start t).Reads (c i).val.pack.layout (c i).val.rows.site (privatePorts S leaf t))
    (portWidth : (PortTable.mk _ leaf p).Widths bits w)
    {B : ℕ} (childCap : ∀ j, SiteCap (c j).val.route (Subdivision.publicProgramData (old j)) true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) :
    (nextFmt).schema.Image (fun z => (tapePre C base t ht (prepHeader (S := S) t p) fit).eval x (i,.inr z))
      ((((comp).epoch.run c).flat i).val.names.sites.trans Fin.valEmbedding)
      (fun v => ((comp).epoch.installedPrivatePrograms (C.privateSiteRows leaf seeds t ht) c old i v).program) := by
  let eqn := input_port_count (S := S) (start := start) t
  let port := privatePorts S leaf t
  let header := prepHeader (S := S) t p
  have portRead := castHeader_reads (c i).val.pack.layout (c i).val.rows.site port eqn (p.outer S start t) portOK
  have width := p.outer_widths leaf S start portWidth t
  have headFit (j) : header.width j < 2^w := width.fit (Fin.cast eqn.symm j)
  have cells := (comp).prep_room (C.privateSiteRows leaf seeds t ht) c old childCap leafFit i
  have both (v b) : value (fun j => x (i,.inl (.inr ((c i).val.rows.site v,b,j)))) =
      if b then (old i v).program.size else (old i v).program.work := by
    simpa only [assignedColumn,Frame.initial_eval] using ((read i).covers b).live v
  have image := tapePre_image C base t ht header fit c old x (port.trans (finCongr eqn).toEmbedding) (seeds t)
    i (fun j => (read j).geometry) both previous portRead headFit one cells.1 cells.2.1 cells.2.2
  rw [installed_port_cast C t ht seeds c old port eqn i] at image
  exact image

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedParseTapes
section
/-! # Actual padded original tapes on any batch meeting the parse volume

The private description bound follows directly from the given one-copy
verifier volume and the rounded initial cover. Thus it applies on a joint
schedule whose processor count has already been selected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew




/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedSeedParseCaps
section
/-! # Sewn cell thresholds and original-tape capacity at the prescribed batch length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

set_option maxHeartbeats 1500000 in
/-- All original metadata and every chosen terminal charge fit at the same
batch as the prewired verifier, using its true cover bounds and input volume. -/
theorem eventually_seed_actual_caps_of_parse {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧ 7*M ≤ TeamScales.width n (1/5) ∧
        dB ≤ literal α n/2 ∧ ∀ fan, fan^T*V*dB ≤ teams α τ fan n*r*(literal α n/2) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have pub := eventually_le_rounded_width (show α+2*α < 1/100 by linarith) (by norm_num)
    (by norm_num : (0:ℝ)<1) (5*seedPublicBase degree:ℝ)
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) (7*A:ℝ)
  have lit : 0<1-α/3 := by linarith
  have single := eventually_le_rounded_width (show β<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/2) 1
  have copies := eventually_le_rounded_width (show α/2<α by linarith) ha (by norm_num : (0:ℝ)<1) 1
  have half := eventually_le_rounded_width (show 9/10+β-α/2<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/4) 1
  have two := eventually_le_rounded_width (show 0<1-α/3 by linarith) lit (by norm_num : (0:ℝ)<1) 2
  filter_upwards [sizes,pub,mass,single,copies,half,two,eventually_ge_atTop 1] with n nsize np nm ns nb nh nt hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have tape : (dB:ℝ)≤(n:ℝ)^β := by linarith only [store,Nat.cast_nonneg (α:=ℝ) H]
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have htwoR : (2:ℝ)≤literal α n := by simpa only [literal,Real.rpow_zero,mul_one,one_mul] using nt
  have htwo : 2≤literal α n := by exact_mod_cast htwoR
  have hhalf : (literal α n:ℝ)/4 ≤ ((literal α n/2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show literal α n ≤ literal α n/2*4 by omega)
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 5*(n:ℝ)^α*((n:ℝ)^(2*α)*seedPublicBase degree) := by gcongr
      _ = (5*seedPublicBase degree:ℝ)*(n:ℝ)^(α+2*α) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := by simpa only [one_mul] using np
  · apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [M]
    push_cast
    calc
      _ ≤ 7*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = (7*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
      _ ≤ _ := by simpa only [one_mul] using nm
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have fit : (n:ℝ)^β ≤ (1/2:ℝ)*literal α n := by simpa only [literal,one_mul] using ns
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith only [tape,fit])
  · intro fan
    have ncopy : (n:ℝ)^(α/2) ≤ b := by simpa only [one_mul] using nb
    have ntail : (n:ℝ)^(9/10+β-α/2) ≤ ((literal α n/2:ℕ):ℝ) :=
      (show (n:ℝ)^(9/10+β-α/2) ≤ (literal α n:ℝ)/4 by unfold literal; linarith only [nh]).trans hhalf
    have bound : V*dB ≤ r*(b*(literal α n/2)) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      calc
        _ ≤ ((r:ℝ)*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^β := by gcongr
        _ = (r:ℝ)*((n:ℝ)^(α/2)*(n:ℝ)^(9/10+β-α/2)) := by
          rw [←Real.rpow_add hn0 (α/2) (9/10+β-α/2),show α/2+(9/10+β-α/2)=9/10+β by ring,Real.rpow_add hn0 (9/10) β]; ring
        _ ≤ _ := by gcongr
    simpa only [teams,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (fan^T) bound

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI
end
end
end
