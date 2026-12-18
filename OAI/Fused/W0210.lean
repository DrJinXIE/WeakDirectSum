module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0191
public import OAI.Fused.W0203
public import OAI.Grouped.G058
public import OAI.Fused.W0205
public import OAI.Fused.W0170
public import OAI.Fused.B0357
public import OAI.Grouped.G067
public import OAI.Fused.W0206
public import OAI.Grouped.G040

@[expose] public section
-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarNativeCalls
section
/-! # Actual private continuations at the selected calendar clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Lean Meta Elab

private meta def storeCalendarFunction (name : Name) (body : Expr) (doc : String) : Term.TermElabM Unit := do
  let value := ShareCommon.shareCommon body
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete calendar function"
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  unless doc.isEmpty do addDocStringCore name doc

private meta def storeCalendarProof (name : Name) (proof : Expr) (doc : String) : Term.TermElabM Unit := do
  let value := ShareCommon.shareCommon proof
  let type := ShareCommon.shareCommon (← inferType value)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete calendar proof"
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name doc

set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- Read the sparse-call arguments from the actual chosen boot. The last
-- two arguments of a BootedPinStart are its exterior and receiving team.
-- Those indices belong to the continuation's domain, not its parameters.
local elab "recordMeasuredCalls " boot:term ", " identity:term ", " bound:term ", "
    allowance:term ", " capacity:term ", " charge:term ", " payment:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let sites := mkConst ``SignedCalendarAt.frozenSites
    let value ← forallBoundedTelescope (← inferType sites) (some 49) fun xs _ => do
      let read := fun t => do
        let e ← Term.elabTerm t none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      let b ← read boot
      let chosen ← mkAppM ``Exists.choose #[mkProj ``And 1 b]
      let spec ← mkAppM ``Exists.choose_spec #[mkProj ``And 1 b]
      let scalar ← read identity
      let dim ← whnf (← inferType scalar)
      let some dim ← whnfUntil dim.bindingDomain! ``BorderVNP.Cube.TableEntry
        | throwError "missing table dimensions for the task"
      let limit ← read bound
      let burst ← read allowance
      let cap ← read capacity
      let charges ← read charge
      let fits ← read payment
      forallBoundedTelescope (← inferType chosen) (some 1) fun pins ty => do
        let pin := pins[0]!
        let B := mkApp chosen pin
        let (base,paid) ← forallBoundedTelescope ty (some 2) fun xu bt => do
          unless bt.isAppOfArity ``BootedPinStart 17 do throwError "unexpected boot type"
          let a := bt.getAppArgs
          let paid := mkProj ``And 0 (mkAppN (mkApp spec pin) xu)
          let base := a.extract 0 8 ++ dim.getAppArgs ++ #[a[8]!,scalar] ++ a.extract 10 15 ++ #[B]
          return (base, ← mkLambdaFVars xu paid)
        let input := mkAppN (mkConst ``BootedPinStart.NativeSources) base
        withLocalDeclD `source input fun source => do
          let pre := mkAppN (mkConst ``BootedPinStart.nativeCalls)
            (base ++ #[limit,burst,cap,source,paid,charges,fits])
          withLocalDeclD `measured (← inferType pre).bindingDomain! fun measured =>
            mkLambdaFVars (xs ++ #[pin,measured,source]) (mkApp pre measured)
    storeCalendarFunction `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenNativeCalls value
      "The calendar fixes a boot, time and private-burst limits. The measured clock and sparse calls determine every continuation and register read on a jointly returning prefix."

recordMeasuredCalls
  (cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)),
  (cal.frozenTask grid qpos position chart reader chargeFit).id,
  (cal.frozenSites grid qpos position chart reader chargeFit).limit.val,
  (cal.frozenSites grid qpos position chart reader chargeFit).burst.val,
  (show TeamScales.width (l+1) (1/2:ℝ) ≤
    (cal.frozenSites grid qpos position chart reader chargeFit).burst.val from le_rfl),
  (scales.chosenSignedWindows cube E (l+1) (stretch b.ρ (l+1))),
  cal.time

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarNativeNext
-- The source, pin, boot and measured limits are already part of NativeCalls.
-- Feed the very same operands to nativeNext and pair the selector with its type.
run_cmd Lean.Elab.Command.liftTermElabM do
  let calls ← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeCalls
  let value ← forallBoundedTelescope (← inferType calls) (some 49) fun xs args => do
    forallBoundedTelescope args (some 3) fun ys result => do
      unless result.isAppOfArity ``BootedPinStart.NativeCalls 25 do
        throwError "expected the three arguments to a measured native call"
      let applied := mkAppN calls (xs ++ ys)
      let live := mkAppN (mkConst ``BootedPinStart.nativeNext) (result.getAppArgs.push applied)
      let selector ← mkLambdaFVars ys live
      let requests ← inferType selector
      let domain ← inferType requests
      let family := mkLambda `Requests .default domain (.bvar 0)
      let both := mkApp4 (mkConst ``PSigma.mk [← getLevel domain, ← getLevel requests])
        domain family requests selector
      mkLambdaFVars xs both
  let name := `OAI.Computability.BorderVNP.Diagonal.measuredNativeSelector
  storeCalendarFunction name value
    "The measured selector returns the actual continuation for the sparse sources of this pin."
  let sel := mkConst name
  let projection ← forallBoundedTelescope (← inferType sel) (some 49) fun xs _ =>
    mkLambdaFVars xs (mkProj ``PSigma 1 (mkAppN sel xs))
  storeCalendarFunction `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenNativeNext projection
    "The physical NativeNext for the measured pin, its sparse sources, and its selected boot."

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarNativeNextSelection
section
/-! # Agreement of the measured calendar and its selected sparse calls

The calendar returns a continuation for the selected pin, measured clock
and sparse input. Its selection theorem specializes the native call
identity to the exact operands of that calendar, including the returned
call whose private inputs are charged at the selected clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction.ProcessorSlots

/-- Apply the native selection identity to the particular call made by the
calendar, retaining the calendar selector itself on the left side. -/
private meta def measuredSourceAgreement : Term.TermElabM (Expr × Expr) := do
  let cal ← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext
  let info ← getConstInfo ``SignedCalendarAt.frozenNativeNext
  lambdaTelescope info.value! fun calendar _ => do
    let selection := mkAppN cal calendar
    forallBoundedTelescope (← inferType selection) (some 3) fun measured _ => do
      unless measured.size == 3 do throwError "expected the pin, measured clock, and sparse source"
      let actual := mkAppN selection measured
      let some call ← whnfUntil actual ``BootedPinStart.nativeNext |
        throwError "the frozen selector does not select a native measured call"
      -- The native identity has the same parameters as this native call.
      let read := mkAppN (← mkConstWithLevelParams ``BootedPinStart.nativeNext_eq) call.getAppArgs
      let equal ← inferType read
      let some (carrier, _, chosen) := equal.eq? | throwError "the native selector did not return an equality"
      let target := mkApp3 equal.getAppFn carrier actual chosen
      let parameters := calendar ++ measured
      return (← mkForallFVars parameters target, ← mkLambdaFVars parameters read)

open Elab.Command in
run_cmd liftTermElabM do
  let (statement, proof) ← measuredSourceAgreement
  -- Naming the complete proposition keeps its exported signature compact.
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.MeasuredNativeNextSelection
  addDecl (.defnDecl {
    name := claim
    levelParams := []
    type := mkSort .zero
    value := statement
    hints := .abbrev
    safety := .safe })
  addDocStringCore claim "On each measured calendar pin the continuation is the family chosen by its sparse calls."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenNativeNext_selection
  addDecl (.thmDecl {name:=n, levelParams:=[], type:=mkConst claim, value:=proof})
  addDocStringCore n "The measured calendar continuation equals the original sparse continuation on every supported exterior and team."

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPublishedImage
section
/-! # The routing image and signed controls at the installed publication addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option autoImplicit false

open Lean Meta Elab
open Packing.RoutingOutputs
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- The destination is the only field of a path certificate affected by
-- replacing the size of the reserved table with the proved gate ceiling.
private theorem profileAtBase {w o guess clock origin dest : ℕ}
    {body : Code} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {reg : RoutingISA.Bank w} {mem : Memory w} {ok : Prop} {resident : (Fin guess → Bool) → Memory w → Prop}
    {words : Fin o → ℕ} (same : origin = dest)
    (paths : ProfilePaths body guess pub macros reg mem ok clock origin words resident) :
    ProfilePaths body guess pub macros reg mem ok clock dest words resident :=
  same ▸ paths

private theorem controlsAtBase {native task : SignedTaskArena.Layout}
    {origin dest entries ports : ℕ} {ram : ℕ → ℕ} (addr : origin = dest) (same : native = task)
    (read : ∀ i : Fin 37, ram (controlsBase dest native.cube.cables native.cube.cells entries ports + i.val)
        = task.controls i.val) :
    ∀ i : Fin 37, ram (controlsBase origin native.cube.cables native.cube.cells entries ports + i.val)
        = native.controls i.val := by
  subst origin task
  exact read

-- Use the exact destination in the prepared packet and change just the
-- gate-count argument. The calendar's placement certifies this equality.
private meta def publicationAddress (cal : Array Expr) (dest : Expr) : Term.TermElabM Expr := do
  unless dest.isAppOfArity ``Allocation.dest 5 do throwError "missing prepared packet destination"
  let placement := mkAppN (mkConst ``SignedCalendarAt.frozenIssuedPlacement) cal
  let size := mkProj ``And 0 (mkProj ``And 1 placement)
  let gates := mkAppN dest.getAppFn (dest.getAppArgs.set! 2 (.bvar 0))
  mkCongrArg (mkLambda `gates .default (mkConst ``Nat) gates) size

-- Keep the original surface of the ProfilePaths hypothesis, including
-- the actual table size. The control array uses the same deployed network
-- as the prepared packet, by frozenEarlyTask.
run_cmd Lean.Elab.Command.liftTermElabM do
  let prepared ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_prepared_packet
  let proof ← forallBoundedTelescope (← inferType prepared) (some 60) fun xs tail => do
    let cal := xs.extract 0 49
    let p := tail.bindingDomain!
    unless p.isAppOfArity ``ProfilePaths 13 do throwError "missing profile paths"
    let address ← publicationAddress cal p.getAppArgs[10]!
    let some (_, origin, _) := (← inferType address).eq? | throwError "expected address equality"
    let pathsTy := mkAppN p.getAppFn (p.getAppArgs.set! 10 origin)
    withLocalDeclD `paths pathsTy fun paths => do
      let read ← mkAppM ``profileAtBase #[address,paths]
      forallBoundedTelescope (tail.bindingBody!.instantiate1 read) (some 1) fun rs _ => do
        let stored := mkAppN prepared ((xs.push read) ++ rs)
        let same := mkAppN (mkConst ``SignedCalendarAt.frozenEarlyTask) cal
        let controls := mkProj ``And 0 (mkProj ``And 1 stored)
        let native ← mkAppM ``controlsAtBase #[address, same, controls]
        let pair := mkApp4 (mkConst ``And.intro) (← inferType stored) (← inferType native) stored native
        mkLambdaFVars ((xs.push paths) ++ rs) pair
  storeCalendarProof `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_publication_image proof
    "Each return carries the publication table and all 37 unreduced controls of the installed signed task at its actual physical output address."

open Packing.CellAddressCircuit

theorem imageAtBase {sites cables ports cells d k w nOld nLive : ℕ}
    {σ : Type*} [Fintype σ] {fields : Fields sites cables ports cells d k w σ}
    {old : Fin nOld → Fin sites} {live : Fin nLive → Fin ports} {branch : σ → Bool}
    {fromAddr toAddr : ℕ} {ram : ℕ → ℕ} (eqn : toAddr=fromAddr)
    (image : Image fields old live branch fromAddr ram) : Image fields old live branch toAddr ram :=
  eqn.symm ▸ image

-- FrozenPreparedImage starts with exactly the seed, witness, table,
-- and assignments needed by frozen_routing_image. The image supplies
-- the actual field dimensions, branch, origin, and memory.
private meta def originalPacketImages (packet : Expr) : Term.TermElabM (Expr × Expr) := do
  let some frozen ← whnfUntil (← inferType packet) ``SeedPlan.FrozenPreparedImage
    | throwError "expected a prepared calendar packet"
  let native := mkProj ``And 0 packet
  let some img ← whnfUntil (← inferType native) ``Image | throwError "missing native image"
  let f := frozen.getAppArgs
  let i := img.getAppArgs
  unless f.size == 83 && i.size == 17 do throwError "unexpected packet dimensions"
  let inputs := f.extract 0 40 ++ f.extract 65 68 ++ #[f[48]!,i[1]!] ++
    i.extract 3 7 ++ i.extract 9 12 ++ i.extract 14 17
  let named := mkAppN (mkConst ``SeedPlan.frozen_routing_image) (inputs.push native)
  return (native,named)

private meta def relocatePacketImage (image address : Expr) : Term.TermElabM Expr := do
  let some img ← whnfUntil (← inferType image) ``Image | throwError "expected a routing image"
  let some (_, origin, _) := (← inferType address).eq? | throwError "expected an address"
  let i := img.getAppArgs
  let params := i.extract 0 9 ++ #[origin,i[15]!] ++ i.extract 9 15 ++ #[i[16]!,image,address]
  return mkAppN (mkConst ``Image.atIssuedOrigin img.getAppFn.constLevels!) params

run_cmd Lean.Elab.Command.liftTermElabM do
  let pub ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_publication_image
  let value ← forallBoundedTelescope (← inferType pub) (some 62) fun xs _ => do
    let packet := mkProj ``And 0 (mkAppN pub xs)
    let (native,named) ← originalPacketImages packet
    let some im ← whnfUntil (← inferType native) ``Image | throwError "missing packet image"
    let address ← publicationAddress (xs.extract 0 49) im.getAppArgs[15]!
    let a ← relocatePacketImage native address
    let b ← relocatePacketImage named address
    let pair := mkApp4 (mkConst ``And.intro) (← inferType a) (← inferType b) a b
    let both := mkApp2 (mkConst ``PLift.up [.zero]) (← inferType pair) pair
    mkLambdaFVars xs both
  let name := `OAI.Computability.BorderVNP.Diagonal.originalRoutingImages
  storeCalendarFunction name value ""
  let images := mkConst name
  for (i,n,doc) in #[
    (0, `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_native_image,
      "The emitted slot and live-bit image lies at the actual reserved table destination in this return's RAM."),
    (1, `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_routing_image,
      "The writer reads those entries as the original verifier's site rows and live ports, numbered by team and tile.")] do
    let projection ← forallBoundedTelescope (← inferType images) (some 62) fun xs _ => do
      let pair := mkProj ``PLift 0 (mkAppN images xs)
      mkLambdaFVars xs (mkProj ``And i pair)
    storeCalendarProof n projection doc

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarArgumentRoutingImage
section
/-! # Numbering the original report rows at the installed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option autoImplicit false
def routingEvidence {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩

open Lean Meta Elab
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- Specialize the same named image to the installed directory's origin.
run_cmd Lean.Elab.Command.liftTermElabM do
  let source := mkConst ``SignedCalendarAt.frozenPacketImage
  let value ← forallBoundedTelescope (← inferType source) (some 52) fun xs _ => do
    withLocalDeclD `packet (mkAppN source xs) fun packet => do
      let (_,named) ← originalPacketImages packet
      let installed := mkAppN (mkConst ``SignedCalendarAt.frozenIssuedPlacement) (xs.extract 0 49)
      let address := mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 installed))
      let route ← relocatePacketImage named address
      let evidence := mkApp2 (mkConst ``routingEvidence) (← inferType route) route
      mkLambdaFVars (xs.push packet) evidence
  let name := `OAI.Computability.BorderVNP.Diagonal.argumentImage
  storeCalendarFunction name value ""
  let proj ← forallBoundedTelescope (← inferType (mkConst name)) (some 53) fun xs _ =>
    mkLambdaFVars xs (mkProj ``PSigma 1 (mkAppN (mkConst name) xs))
  storeCalendarProof `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.argumentRoutingImage proj
    "The native packet carries the verifier's original site numbers and grouped live ports at the installed destination."

open Lean Meta Elab Term in
/-- Recover the original routing image from the actual frozen packet and its
own field, history and RAM arguments. -/
elab (name := issuedArgumentImage) "issuedArgumentImage% " source:term:max : term => do
  let packet ← elabTerm source none
  let some info ← whnfUntil (← inferType packet) ``SignedCalendarAt.frozenPacketImage
    | throwError "expected the packet on the actual geometry return"
  return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.argumentRoutingImage) (info.getAppArgs.push packet)

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarWriterEntry
section
/-! # Entry to the actual calendar writer for a physically returned pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

open Lean Meta Elab
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- The installed layout, gate table and selected grid are already
-- parameters of the calendar's deployed sites. Read them directly from
-- the actual deployment and specialize only the geometric rectangle.
run_cmd Lean.Elab.Command.liftTermElabM do
  let sites := mkConst ``SignedCalendarAt.frozenSites
  let value ← forallBoundedTelescope (← inferType sites) (some 49) fun xs _ => do
    let some deployed ← whnfUntil (mkAppN sites xs) ``ChosenReader.deployedFrozenSites
      | throwError "the calendar does not select the expected deployment"
    let same := mkAppN (mkConst ``SignedCalendarAt.frozenEarlyTask) xs
    let some (_, geometry, task) := (← inferType same).eq? | throwError "missing task identity"
    unless deployed.getAppNumArgs == 50 do throwError "unexpected deployed writer layout"
    let args := deployed.getAppArgs.set! 48 task
    let writer := mkAppN (mkConst ``ChosenReader.deployedFrozenSites_returned_writer)
      (args ++ #[geometry,same])
    mkLambdaFVars xs (mkApp2 (mkConst ``PLift.up [.zero]) (← inferType writer) writer)
  storeCalendarFunction `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenReturnedWriter value
    "The returned writer is fixed by the charged table, hardware layout, and exact row dimensions of the retained history."

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
section
/-! # The signed planner arena at the installed field calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
-- Bind the notation parameters below, after the local symbols are defined.
set_option hygiene false
set_option quotPrecheck false
local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "trueTask" => cal.frozenTask grid qpos position chart reader chargeFit
set_option quotPrecheck true
set_option hygiene true

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- The exact selected layout used by the semantic signed route, with the
original installed scalar map and task parameters. -/
noncomputable def SignedCalendarAt.frozenPlannerTask : SignedTaskArena.Layout :=
  let V := CoverScale.sites (Epoch.Cube D) (d₁+1)
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
  let arenaBase := GeometryAdvice.Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁
      (located₁).outputs (w₁) (w₁)
  let arena := (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet scales.α (l+1))
      ((R₁+1)*exterior (ξ₁) (r₁) (l+1)) cells ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*V))
      (dir₁).candidates (R₁+1) (r₁) (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
  ⟨arena,cube.cubeID paid,(trueTask).p⟩

/-- The physical geometry publication has the same arena as the selected
signed planner, including its full row and cable rectangles. -/
theorem SignedCalendarAt.frozenPlannerTask_eq :
    (trueTask).withNetwork (Fintype.card (Epoch.Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
      ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*GridHosts.tileCount axes d₁) =
        cal.frozenPlannerTask grid qpos position chart reader chargeFit := by
  refine (cal.frozenEarlyTask grid qpos position chart reader chargeFit).trans ?_
  unfold SignedCalendarAt.frozenPlannerTask
  rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]

-- Retain the simplifier congruence theorem that used to be generated
-- while elaborating the packet-label equation.
run_cmd Lean.Elab.Command.liftTermElabM do
  let some _ ← Lean.Meta.mkCongrSimpForConst? ``SignedCalendarAt.frozenPlannerTask []
    | throwError "missing planner simplification theorem"
  pure ()

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedArgumentAddresses
section
/-! # The native argument addresses in the installed signed calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

-- Bind the notation parameters below, after the local symbols are defined.
set_option hygiene false
set_option quotPrecheck false
local notation "r₁" => stretch b.ρ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

local notation "T₁" => epochs scales.τ (l+1)
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "live₁" => (R₁+1)*tiles
set_option quotPrecheck true
set_option hygiene true

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- Project the installed network rectangle to its native addresses before
substituting the field calendar's physical layout. -/
theorem addresses_of_rectangle (task : SignedTaskArena.Layout) (cells cables : ℕ)
    (dir : Directory.Layout) (origin ports : ℕ) (portEq : ports=dir.teams*dir.sites)
    (shape : task.withNetwork cells cables=task) :
    let before := RoutingOutputs.bases origin cables cells dir.entries
    let after := RoutingOutputs.bases origin task.cube.cables task.cube.cells dir.entries
    before.ends=after.ends ∧
      RoutingOutputs.controlsBase origin cables cells dir.entries ports=
        RoutingOutputs.controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites) ∧
      before.livePairs=after.livePairs ∧ ports=dir.teams*dir.sites := by
  have cellEq : cells=task.cube.cells := congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) shape
  have cableEq : cables=task.cube.cables := congrArg (fun t : SignedTaskArena.Layout => t.cube.cables) shape
  subst cells cables ports
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The planner and the deployed writer read the same offsets table,
control array, live-pair table and port count. -/
theorem SignedCalendarAt.issuedArgumentAddresses :
    let task := selectedTask
    let dir := directory₁
    let before := RoutingOutputs.bases origin₁ cables₁ cells₁ dir.entries
    let after := RoutingOutputs.bases origin₁ task.cube.cables task.cube.cells dir.entries
    before.ends=after.ends ∧
      RoutingOutputs.controlsBase origin₁ cables₁ cells₁ dir.entries live₁=
        RoutingOutputs.controlsBase origin₁ task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites) ∧
      before.livePairs=after.livePairs ∧ live₁=dir.teams*dir.sites :=
  addresses_of_rectangle selectedTask cells₁ cables₁ directory₁ origin₁ live₁ rfl
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarWriterPacketLabel
section
/-! # Native writer labels of the selected history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

open Lean Meta Elab
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- Both displays of the greedy owner refer to the same directory. One
-- gives its packet label and the other the original mean-packed label.
-- We take these expressions directly. Only the certificate supplied to
-- the receiver is varied. Reflexivity checks the labels themselves.
run_cmd Lean.Elab.Command.liftTermElabM do
  let owner := mkConst ``SignedCalendarAt.frozenSites_meanOwner
  let (type,value) ← forallBoundedTelescope (← inferType owner) (some 51) fun xs goal => do
    let some eq ← whnfUntil goal ``Eq | throwError "expected mean-label ownership"
    let some (_,lhs,rhs) := eq.eq? | throwError "expected owner equality"
    let some core := lhs.find? (·.isAppOfArity ``SeedPlan.signedCoreDirectory 58)
      | throwError "no core directory found on this history"
    let saved := mkAppN (mkConst ``SeedPlan.signedCore_packetOwners) core.getAppArgs
    let some (_,_,packet) := (← inferType saved).eq? | throwError "missing original packet"
    let packed := packet.getAppArgs[11]!
    let mean := rhs.getAppArgs[11]!
    let recv := rhs.getAppArgs[12]!
    unless recv.isAppOfArity ``Packing.RoutingOutputs.NativeDemands.receiver 16 do
      throwError "missing the native receiver"
    withLocalDeclD `bounds (← inferType recv.appArg!) fun bounds => do
      let actual := mkApp recv.appFn! bounds
      let label := mean.replace fun e => if e == recv then some actual else none
      unless label.containsFVar bounds.fvarId! do throwError "the measured receiver is missing"
      let ty ← mkEq packed label
      let proof ← mkEqRefl packed
      return (← mkForallFVars (xs.push bounds) ty, ← mkLambdaFVars (xs.push bounds) proof)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenWriter_packetLabel
  addDecl (.thmDecl {name, levelParams := [], type, value})
  addDocStringCore name
    "The history's packet label equals the native writer's packed mean with the original receivers and exact row widths."

end Diagonal

end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerMeanOwner
section
/-! # The calendar's semantic team owner in the planner's coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube
def plannerOwnerEvidence {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩

open Lean Meta Elab
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

-- Reindex the existing greedy ownership equation without reintroducing
-- its team type, label, receiver, or width expressions by typeclass search.
run_cmd Lean.Elab.Command.liftTermElabM do
  let owner := mkConst ``SignedCalendarAt.frozenSites_meanOwner
  let value ← forallBoundedTelescope (← inferType owner) (some 51) fun xs prop => do
    let same := mkAppN (mkConst ``SignedCalendarAt.frozenPlannerTask_eq) (xs.extract 0 49)
    let some (_, physical,planner) := (← inferType same).eq? | throwError "missing planner equality"
    let some eq ← whnfUntil prop ``Eq | throwError "missing owner equation"
    let some (_, who, greedy) := eq.eq? | throwError "expected owner equality"
    let a := greedy.getAppArgs
    unless a.size == 14 do throwError "unexpected greedy owner"
    let witness ← mkAppM ``heq_of_eq #[mkAppN owner xs]
    let args := #[a[6]!,a[7]!,a[8]!,physical,planner,same,a[11]!,a[12]!,a[13]!,who,witness]
    let reindex := mkAppN (mkConst ``SignedTaskArena.Layout.greedyOwner_reindex [← getDecLevel a[6]!]) args
    mkLambdaFVars xs (mkApp2 (mkConst ``plannerOwnerEvidence) (← inferType reindex) reindex)
  let name := `OAI.Computability.BorderVNP.Diagonal.calendarPlannerMeanOwner
  storeCalendarFunction name value ""
  let proj ← forallBoundedTelescope (← inferType (mkConst name)) (some 51) fun xs _ =>
    mkLambdaFVars xs (mkProj ``PSigma 1 (mkAppN (mkConst name) xs))
  storeCalendarProof `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSites_plannerMeanOwner proj
    "The registered planner reindexes the labels and receivers of the signed seed. Its greedy team function is the original owner table."

end Diagonal

end BorderVNP
end Computability
end OAI
end
