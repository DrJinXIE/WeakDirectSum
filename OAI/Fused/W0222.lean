module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0211
public import OAI.Grouped.G070
public import OAI.Fused.W0181
public import OAI.Fused.W0203
public import OAI.Fused.W0210
public import OAI.Grouped.G058
public import OAI.Computability.BorderVNP.DiagonalSelectedPreparedSourceRequest
public import OAI.Fused.W0215
public import OAI.Fused.W0213
public import OAI.Fused.W0206
public import OAI.Fused.W0214
public import OAI.Fused.W0191

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarRoutedSourceExterior
section
/-! # The selected writer's original physical exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- The registered replay and the original all-team tuple appear as separate
indices of the proved native owner statement. Read both indices at the actual
field. The returned comparison reduces only the replay and bare-tuple projections. -/
private meta def originalSourceAgreement (statement : Bool) : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenOriginalOwnerStatement
    | throwError "expected the original native owner on the selected field"
  forallTelescope shape.value fun fields result => do
    let some event ← whnfUntil result ``PreparationFrame.ReturnedOwnershipAt
      | throwError "expected the actual returned native owner"
    let mut signature := (← getConstInfo ``PreparationFrame.ReturnedOwnershipAt).type
    let mut originInput := none
    let mut exteriorInput := none
    for input in event.getAppArgs do
      if signature.bindingName! == `origin then originInput := some input
      if signature.bindingName! == `exterior then exteriorInput := some input
      signature := signature.bindingBody!
    let some origin := originInput | throwError "the replay has no source"
    let some exterior := exteriorInput | throwError "the original tuple has no exterior"
    let value := mkProj ``Subtype 0 origin
    if statement then mkForallFVars fields (← mkEq value exterior)
    else mkLambdaFVars fields (← mkEqRefl value)

local elab "originalSourceType%" : term => originalSourceAgreement true

/-- Equality of the replay source and the physical exterior of the original
joint native prefix for each issued field. -/
abbrev SignedCalendarAt.OriginalSourceAgreement : Prop := originalSourceType%

/-- The actual source used by the registered writer is the exterior of the
bare tuple reconstructed at this very pin, history, subtotal and report. -/
theorem SignedCalendarAt.issuedSourceExteriorOfCandidates : SignedCalendarAt.OriginalSourceAgreement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalSourceAgreement false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPreparedAtNext
section
/-! # Decoded preparations of the actual signed calendar's native calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

/-- Pair each argument of the admitted route with its original binder. The
route is applied to two extra arguments, its selected frames and row checks. -/
private meta def actualArgs (c : Expr) : MetaM (Array (Name × Expr)) := do
  let some n := c.getAppFn.constName? | throwError "expected a calibration declaration"
  let mut t := (← getConstInfo n).type
  let mut xs := #[]
  for x in c.getAppArgs do
    if !t.isForall then break
    xs := xs.push (t.bindingName!,x)
    t := t.bindingBody!
  return xs

private meta def param (args : Array (Name × Expr)) (key : Name) : MetaM Expr := do
  let some a := args.toList.lookup key | throwError "missing {key}"
  return a

private meta def calApp (p : Expr) (n : Name) : MetaM Expr := do
  let some a ← whnfUntil p n | throwError "expected {n}"
  return a

private meta def cutoff (args : Array (Name × Expr)) (key : Name) : MetaM (Array Expr) := do
  let some ix := args.findIdx? (fun a => a.1 == key) | throwError "missing endpoint {key}"
  return (args.extract 0 (ix+1)).map Prod.snd

/-- Reuse the admitted routing data. The history decoder supplies the missing
header capacity. The next continuation and the route complete the application
of signedSupportedIssuedPrefixes. -/
private meta def buildIssuedPreparation : TermElabM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs _ => do
    let calWidth ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some ix := calWidth | throwError "missing matrices"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let cargs := xs.extract 0 ix
    let applied ← calApp (mkAppN route xs) ``signedAdmittedRouting
    let args ← actualArgs applied
    let get := param args
    let lam := mkLambdaFVars external
    let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
      ((xs.extract 0 (ix+1)).push (← get `readerPin))
    let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) cargs
    let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
    let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
    let room := mkApp (mkConst ``Nat.le_refl) burst
    let dt ← calApp (← inferType decoder) ``BootedPinStart.PreparedHistoryDecoder
    let cap ← param (← actualArgs dt) `cap
    let base ← cutoff args `clockWidth
    let mid ← #[`tallyWidth, `columns, `pub, `reg, `args, `readerPin, `layout, `fixed, `hw, `agreeWidth, `base, `hdr, `room, `enc, `B₀].mapM (fun k => liftM (get k))
    let stem := mkAppN (← mkConstWithLevelParams ``signedSupportedIssuedPrefixes)
      ((base.push cap) ++ mid ++ #[decoder,limit,burst,room])
    forallBoundedTelescope (← inferType stem) (some 1) fun next _ => do
      let routed ← lam (mkAppN route xs)
      -- Keep the public route-check binder rather than its unfolded presentation.
      let outer := original.extract 0 (original.size-1)
      let checks := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.FrozenRouteChecks) (outer ++ external)
      let ty ← mkForallFVars external checks
      let fn ← mkLambdaFVars (#[original.back!] ++ next) (mkAppN stem (next.push routed))
      mkLambdaFVars outer (fn.updateLambda! .default ty fn.bindingBody!)

local elab "issuedPreparationFast%" : term => buildIssuedPreparation

set_option cleanup.letToHave false in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- The native calls and the routed inverse use the same boot and exterior header. -/
noncomputable def SignedCalendarAt.frozenIssuedPreparationAtNext := issuedPreparationFast%

set_option maxRecDepth 14000
set_option maxHeartbeats 12000000
set_option cleanup.letToHave false

/-- The calendar, including the chosen reader and its cost certificate,
precedes the matrices in each of the following operations. -/
private meta def calendarLength (xs : Array Expr) : MetaM Nat := do
  let some ix ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    | throwError "missing matrices"
  return ix

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPreparedNativeNext
local elab "prepareNative%" : term => do
  let prep ← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedPreparationAtNext
  forallBoundedTelescope (← inferType prep) (some 53) fun xs _ => do
    let ix ← calendarLength xs
    let route := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs) xs
    forallBoundedTelescope (← inferType route) (some 3) fun point _ => do
      let input ← calApp (mkAppN route point) ``signedAdmittedRouting
      let pin ← param (← actualArgs input) `readerPin
      let select := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext)
        ((xs.extract 0 ix).push pin)
      forallBoundedTelescope (← inferType select) (some 2) fun _ ty => do
        let native ← calApp ty ``BootedPinStart.NativeNext
        withLocalDeclD `next native fun next =>
          mkLambdaFVars (xs.push next) (mkAppN prep (xs.push next))

/-- Supply the continuation at the actual native boot. -/
noncomputable def SignedCalendarAt.frozenPreparationOnNativeNext := prepareNative%

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPreparedRunAtCapacity
/-- Keep the inferred request type together with the request. -/
private meta def packedRequest (v : Expr) : MetaM Expr := do
  let ty ← inferType v
  let u ← getLevel ty
  let dom := mkSort u
  let family := mkLambda `A .default dom (mkBVar 0)
  return mkApp4 (mkConst ``Sigma.mk [.ofNat 2, .ofNat 1]) dom family ty v

local elab "preparedInverse%" : term => do
  let prep ← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext
  forallBoundedTelescope (← inferType prep) (some 54) fun xs _ => do
    let ix ← calendarLength xs
    let inputs := (xs.extract 0 ix) ++ #[xs[ix+1]!, xs.back!]
    let teams := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPrefixTeams) inputs
    let stable := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPrefixTeams_frame) inputs
    let .forallE _ teamDomain _ _ ← whnf (← inferType teams) | throwError "expected team inputs"
    let base := (xs.extract 0 (ix+1)) ++ #[teamDomain,teams]
    let code := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedNativeRawConstructor) base
    let facts := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalFactsOnTeams) base
    withLocalDeclD `capacity (mkConst ``Nat) fun capacity => do
      let runner := mkApp code capacity
      let cfg ← calApp (← inferType runner) ``PhysicalRunRequest
      let run := mkAppN (← mkConstWithLevelParams ``PhysicalRunRequest.withSourceFacts)
        (cfg.getAppArgs ++ #[runner, facts, stable])
      let before := mkProj ``Subtype 0 (mkAppN prep xs)
      let request := mkAppN (← mkConstWithLevelParams ``SourceBackedRuns.atPreparation)
        (cfg.getAppArgs ++ #[stable, run, before])
      mkLambdaFVars (xs.push capacity) (← packedRequest request)

/-- Attach the source facts to the prepared inverse at the requested capacity. -/
noncomputable def atOriginalPreparedInverse := preparedInverse%

private meta def unpackRequest (n : Name) : MetaM Expr := do
  let c ← mkConstWithLevelParams n
  forallTelescope (← inferType c) fun xs _ => do
    mkLambdaFVars xs (mkProj ``Sigma 1 (mkAppN c xs))

local elab "preparedRun%" : term => unpackRequest ``atOriginalPreparedInverse

/-- The prepared run uses the original header capacity. -/
noncomputable def SignedCalendarAt.frozenPreparedRunAtCapacity := preparedRun%

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalRunsAtNext
local elab "historyRunFast%" : term => do
  let run ← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparedRunAtCapacity
  forallBoundedTelescope (← inferType run) (some 54) fun xs _ => do
    let ix ← calendarLength xs
    let prep := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext) xs
    let native ← actualArgs (← calApp prep ``signedSupportedIssuedPrefixes)
    let cap ← param native `headerCap
    let area ← param (← actualArgs (← calApp (← param native `args) ``ChosenReader.deployedReferenceAddresses)) `area
    let ready := mkApp (mkAppN run xs) cap
    forallBoundedTelescope (← inferType ready) (some 6) fun ys _ => do
      let actual := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalHeader)
        ((xs.extract 0 (ix+1)) ++ (ys.extract 4 6))
      let withHeader := mkApp (mkAppN ready ys) actual
      let .forallE _ startFn _ _ ← whnf (← inferType withHeader) | throwError "missing startup"
      let .forallE _ arg _ _ ← whnf startFn | throwError "missing startup argument"
      let startup := mkLambda `u .default arg area
      let atSite := mkApp withHeader startup
      forallBoundedTelescope (← inferType atSite) (some 1) fun source _ => do
        let request ← mkLambdaFVars (ys ++ source) (mkAppN atSite source)
        mkLambdaFVars xs (← packedRequest request)

/-- The actual header and startup address specialize the prepared run. -/
noncomputable def runAtOriginalHistoryHeader := historyRunFast%

local elab "originalRun%" : term => unpackRequest ``runAtOriginalHistoryHeader

/-- The original source trace is taken on this same inverse. -/
noncomputable def SignedCalendarAt.frozenOriginalRunsAtPreparedNext := originalRun%

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarIssuedPreparation
local elab "chosenPrepFast%" : term => do
  let prep ← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext
  forallBoundedTelescope (← inferType prep) (some 53) fun xs rest => do
    let ix ← calendarLength xs
    let .forallE _ nextType _ _ ← whnf rest | throwError "missing next"
    let pin ← param (← actualArgs (← calApp nextType ``BootedPinStart.NativeNext)) `pin
    let select := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext)
      ((xs.extract 0 ix).push pin)
    forallBoundedTelescope (← inferType select) (some 2) fun inputs _ => do
      mkLambdaFVars (xs ++ inputs) (mkAppN prep (xs.push (mkAppN select inputs)))

/-- Use the selected continuation to prepare the measured calls. -/
noncomputable def SignedCalendarAt.frozenIssuedPreparationOfCandidates := chosenPrepFast%

end Diagonal
end BorderVNP
end Computability
end OAI
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarMeasuredPreparedColumn
section
/-! # The measured continuation and reached preparation of a calendar column

One junction of the physical execution fixes the native calls, the inverse
of the joint routed preparation, and the report directory address on every
team of the live column. -/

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
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs


open Lean Meta Elab Term

/-- Specialize the issued column at the actual preparation and the constant
base address. Obtain the calendar and all its instance arguments directly
from the checked route. -/
local elab "dispatchFast%" ok:term:max raw:term:max addr:term:max : term => do
  let checked ← elabTerm ok none
  let pin ← elabTerm raw none
  let address ← elabTerm addr none
  forallBoundedTelescope (← inferType checked) (some 3) fun _ result => do
    let args := (← calApp result ``SignedCalendarAt.FrozenRouteChecks).getAppArgs
    let xs := (args.extract 0 (args.size-3)).push checked
    let checkArgs := xs.extract 0 (xs.size-4)
    let select := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext) (checkArgs.push pin)
    forallBoundedTelescope (← inferType select) (some 2) fun inputs _ => do
      let chosen := mkAppN select inputs
      let prep := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedPreparationOfCandidates) (xs ++ inputs)
      let column := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedFrozenColumn)
        ((xs.extract 0 (xs.size-2)).push chosen)
      let step := mkApp column (mkProj ``Subtype 0 prep)
      let .forallE _ dom _ _ ← whnf (← inferType step) | throwError "missing address"
      forallBoundedTelescope dom (some 2) fun vars _ => do
        let location ← mkLambdaFVars vars address
        mkLambdaFVars inputs (mkApp step location)

set_option cleanup.letToHave false in
set_option maxHeartbeats 6000000 in
/-- The measured continuation accepts its true prepared fields and advances
to the allocated directory for the original team call. -/
noncomputable def measuredPreparedDispatch
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) : PSigma (fun Requests : Type _ => Requests) :=
  ⟨_, dispatchFast% valid (fullPin h) ((selectedTask).before.limit)⟩

/-- Use this column's original measured calls and reconstructed preparation
at its allocated address, before reading the owner table and issued reports. -/
noncomputable def SignedCalendarAt.measuredPreparedColumn
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) :=
  (measuredPreparedDispatch cal oper qpos position chart reader chargeFit values h valid).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarCandidateReader
section
/-! # The reader on every supported prefix of the attained native candidates -/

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
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

open Lean Meta Elab Term
open PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

/-- Instantiate the reader preservation lemma with the exact operands of
the issued prefixes. Leave the cost parameters universally quantified. -/
private meta def buildKeptFast (expr : Syntax) : TermElabM Expr := do
  let prep ← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext
  forallBoundedTelescope (← inferType prep) (some 54) fun xs _ => do
    let native ← calApp (mkAppN prep xs) ``signedSupportedIssuedPrefixes
    let args ← actualArgs native
    let placement ← actualArgs (← calApp (← param args `args) ``ChosenReader.deployedReferenceAddresses)
    let entry ← elabTerm expr (some (mkConst ``Nat))
    let kept := mkAppN (← mkConstWithLevelParams ``signedSupportedKeptOnIssued) native.getAppArgs
    let req := mkAppN kept #[← param placement `t, ← param placement `area, entry, ← param args `pins]
    let .forallE _ team _ _ ← whnf (← inferType req) | throwError "missing team"
    let z ← elabTerm (← `(0)) (some team)
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars (mkApp req z))

local elab "keptFast% " entry:term : term => do
  let proof ← buildKeptFast entry
  let claim ← inferType proof
  let p := mkSort .zero
  let id := mkLambda `P .default p (.bvar 0)
  return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[p,id,claim,proof]

set_option cleanup.letToHave false in
noncomputable def candidateReaderKept : PSigma (fun P : Prop => P) :=
  keptFast% (6+3*reader.gates+Fintype.card (Board.Physical (pairedTableParameters (l+1) (stretch b.σ (l+1)))
    (adv (adviceScale b.σ b.ρ (l+1))+6) (b.physical.word (l+1))
    (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)))

noncomputable abbrev SignedCalendarAt.CandidatePostReaderPreservation : Prop := candidateReaderKept.1

/-- The post-call measurement preserves the lead reader. -/
theorem SignedCalendarAt.frozenKeptOfCandidatePost : SignedCalendarAt.CandidatePostReaderPreservation :=
  candidateReaderKept.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarPlannerReportRankInputs
section
/-! # The six ranked report fields at the planner's installed control address -/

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

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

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

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "wr₁" => cal.seed.choose_spec.choose
local notation3 (prettyPrint := false) "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => cal.locatedEmitter grid position (initial₁) late
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local notation3 (prettyPrint := false) "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(dir₁).candidates
local notation3 (prettyPrint := false) "dest₁" => Allocation.dest fresh₁ cap₁ ceiling₁ (located₁).outputs w₁
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))

local notation3 (prettyPrint := false) "controlBase₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local notation3 (prettyPrint := false) "sortedBase₁" => descriptorBank (controlBase₁+37) (tpl₁).publicDepth


open CellPacketGeometry.History.Native

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "reported" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "origin" => Allocation.dest ((initial₁).next+7*(reported).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "ctl" => controlsBase origin (planner).cube.cables (planner).cube.cells
  (dir₁).entries ((dir₁).teams*(dir₁).sites)

/-- The selected argument readback and the emitted marker layout reach the
same control address on the original published report. -/
theorem SignedCalendarAt.frozenPlannerReportControl : ctl=controlBase₁ := by
  have goalOrigin := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  have cableCount : (planner).cube.cables=cables₁ := by
    rw [←cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit]
    rfl
  have cellCount : (planner).cube.cells=cells₁ := by
    rw [←cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit]
    rfl
  rw [goalOrigin,cableCount,cellCount]
  rfl

/-- Read the original sorted and padded spans, all stop markers, the native
inverse ranks and their order at the control address loaded by the planner. -/
theorem SignedCalendarAt.frozenPlannerReportRankInputs
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
    ∀ team frame offsets live ports,
      let rows := (planner).controlRows team frame offsets ctl live ports
      let sorted := descriptorBank (ctl+37) (tpl₁).publicDepth
      rows.sorted=sorted ∧ rows.padded=2^(tpl₁).chunkDepth ∧
        rows.stops=(planner).cube.cells+1+(Schema.coords (dir.referenceRows ptr).length).length ∧
        sorted+2*(2^(tpl₁).chunkDepth)≤(planner).cube.header.header ∧
        (∀ j : Fin (2^(tpl₁).chunkDepth), ram (sorted+(2^(tpl₁).chunkDepth+j.val))<2^(tpl₁).chunkDepth) ∧
        DescriptorRanks ((planner).cube.cells+1) rows.stops (tpl₁).chunkDepth rows.sorted ram := by
  have same : task₁=planner := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  rw [cal.frozenPlannerReportControl grid qpos position chart reader chargeFit,←same]
  exact cal.frozenIssuedRankInputs_of_markers grid qpos position chart reader chargeFit values history marked

end Diagonal

end BorderVNP
end Computability
end OAI
end
