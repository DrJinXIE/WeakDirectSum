module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0195
public import OAI.Fused.W0203
public import OAI.Fused.W0211
public import OAI.Fused.W0206
public import OAI.Fused.W0210
public import OAI.Fused.W0164
public import OAI.Fused.W0215
public import OAI.Fused.W0205
public import OAI.Fused.W0213
public import OAI.Fused.W0201
public import OAI.Grouped.G063
public import OAI.Compact.P136
public import OAI.Fused.W0209
public import OAI.Fused.W0214
public import OAI.Grouped.G066

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportObservation
section
/-! # The original report cut on the admitted calendar route

The checked calendar routing map fixes the history, private source and table
indices. We instantiate the admitted-frame cut with that map's literal
arguments. In particular each recovered report and each row-range check comes
from the same routed input. Keeping the shared arguments also avoids expanding
the entire frozen decoder at each application of the observer.
-/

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
    -- Read names only. Rebuilding each remaining binder type here is unnecessary.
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

/-- Both the startup frame and the physical output origin are constant on
the physical team index. -/
private meta def constantBody (fn : Expr) : MetaM Expr := do
  lambdaTelescope (← instantiateMVars fn) fun _ body => pure body

/-- Recover the numerical model from the existing admitted implementation.
The final input binders of the calendar route are the raw pin, history and
subtotal. The observed theorem also takes the route, proposal and team. -/
private meta def buildFrozenCut : TermElabM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs _ => do
    let calWidth ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some ix := calWidth | throwError "missing matrices"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let cargs := xs.extract 0 ix
    let applied ← calApp (mkAppN route xs) ``signedAdmittedRouting
    let args ← actualArgs applied
    let point := applied.getAppArgs
    -- These are the actual arguments of the returned admitted preparation.
    let frames := point[point.size-2]!
    let passed := point.back!
    let fArgs ← actualArgs (← calApp (← inferType frames) ``AdmittedPinnedFrames)
    let align := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_frames) cargs
    let frameBase ← constantBody (← inferType align).getAppArgs.back!
    let outputBase ← constantBody (← param args `origin)
    let get := param args
    let lam := mkLambdaFVars external
    let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
      ((xs.extract 0 (ix+1)).push (← get `readerPin))
    let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) cargs
    let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
    let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
    let room := mkApp (mkConst ``Nat.le_refl) burst
    -- The honest broadcast lemma takes the history just after its lower
    -- bound hypothesis. All remaining static arguments agree with the route.
    let mut hs := (← cutoff args `hp).push external[1]!
    let bound ← cutoff args `profileBits
    let hp ← cutoff args `hp
    hs := hs ++ bound.extract hp.size bound.size
    let honest := mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed_honest) (hs.push (← get `admitted))
    let mid ← #[`clockWidth,`tallyWidth,`pub,`reg,`args,`readerPin,`layout,`fixed,`hw,`agreeWidth,`base,`hdr,`room,`enc,`B₀].mapM (fun k => liftM (get k))
    -- Reuse the actual frames and their survived checks at every original
    -- pin, decoded history and subtotal before supplying the measured clock.
    let inputs := bound ++ #[frameBase,outputBase,← get `frame] ++ mid ++
      #[← lam (← param fArgs `allowed),← lam (← get `template),← lam (← get `entries),
        ← lam frames,← lam passed,← lam honest,decoder,limit,burst,room]
    let partialRead := mkAppN (← mkConstWithLevelParams ``signedAdmittedCutAtOriginalFrame) inputs
    forallBoundedTelescope (← inferType partialRead) (some 1) fun next _ => do
      let reader := mkAppN partialRead (next.push align)
      forallTelescope (← inferType reader) fun point' _ => do
        let read := mkAppN reader point'
        let ty ← inferType read
        let down := mkApp2 (mkConst ``PLift.down [Level.zero]) ty.getAppArgs.back! read
        mkLambdaFVars (original ++ next ++ point') down

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let proof := ShareCommon.shareCommon (← buildFrozenCut)
  if proof.hasMVar || proof.hasFVar || proof.hasSorry then throwError "incomplete original report witness"
  let type := ShareCommon.shareCommon (← inferType proof)
  -- Give the complete quantified statement a name. This keeps the theorem
  -- signature small while its proposition unfolds to the original cut.
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportObservation
  addDecl (forceExpose := true) (.defnDecl {
    name := claim
    levelParams := []
    type := mkSort .zero
    value := type
    hints := .abbrev
    safety := .safe })
  addDocStringCore claim "The original admitted route has a physical scanner cut at every calendar input, private report, subtotal and team."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenOriginalReportObservation
  addDecl (.thmDecl { name:=n, levelParams:=[], type:=mkConst claim, value:=proof })
  addDocStringCore n "The original team report scanner has a physical cursor, descriptor, and argument cut for each admitted calendar route and proposed source assignment."

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalChart
section
/-! # The original report chart on each deployed calendar team -/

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
set_option maxHeartbeats 3500000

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
local notation "tiles" => GridHosts.tileCount axes (d₁)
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
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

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

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open DiagonalTallyAllocation Packing.RoutingOutputs CellMacro.Generator

local notation3 (prettyPrint := false) "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local notation3 (prettyPrint := false) "nativeLayout" =>
  SeedPlan.signedNativeReportLayouts (S:=S) (R:=R₁) (r:=r₁) (link:=ℓ₁) (k:=l) (d:=d₁)
    (a:=extra₁) (T:=T₁) (header:=header) (cells:=Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    prog₁ cube scales.α ξ₁ (selectedTask).p arenaBase cap₁ frame₁ (fun _ => origin₁)
local notation3 (prettyPrint := false) "control₁" => controlsBase origin₁ (selectedTask).cube.cables
  (selectedTask).cube.cells (dir₁).entries ((R₁+1)*tiles)

/-- The report directory selected for each team's original data uses the
task that was actually installed on the calendar. In particular its
control address counts all the physical cables, cells and live ports. -/
theorem SignedCalendarAt.frozenOriginalReportLayout (u : Fin (R₁+1)) :
    (nativeLayout) u = reportLayout (selectedTask).before (selectedTask).after (frame₁ u) control₁
      (selectedTask).p.parameters (selectedTask).p.siteWidth (selectedTask).p.bodyCap (selectedTask).cube.stop := by
  let chartAt (t : SignedTaskArena.Layout) := reportLayout t.before t.after (frame₁ u)
    (controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((R₁+1)*tiles))
    t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
  have same := (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
  exact congrArg chartAt same

/-- On the original team's positive boot this is the actual scanner's report
chart with its saved public operand and physical control base. -/
theorem SignedCalendarAt.frozenOriginalReportLayout_on_boot (u : Fin (R₁+1)) :
    let T := selectedSites
    let P := (signedProgram (cube.cubeID paid)).program
    let G := wiringWith prog₁ P T pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ {gen : Fragment IO} {args : Fin (R₁+1) → UnitAddresses} {pin : Fin pins₁ → Bool}
      {ext : Exterior R₁ r₁ ℓ₁ → Bool} (B : BootedPinStart gen G T.publicWords T.registers args pin ext u),
      (nativeLayout) u = reportLayout (selectedTask).before (selectedTask).after (B.start.pub 0).val control₁
        (selectedTask).p.parameters (selectedTask).p.siteWidth (selectedTask).p.bodyCap (selectedTask).cube.stop := by
  intro T P G gen args pin ext B
  exact cal.frozenOriginalReportLayout grid qpos position chart reader chargeFit u

local notation3 (prettyPrint := false) "planner" =>
  cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The same native chart stated directly for the task that consumes the
original funded emission, with its planner control pointer. -/
theorem SignedCalendarAt.frozenOriginalPlannerLayout_on_boot (u : Fin (R₁+1)) :
    let T := selectedSites
    let P := (signedProgram (cube.cubeID paid)).program
    let G := wiringWith prog₁ P T pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ {gen : Fragment IO} {args : Fin (R₁+1) → UnitAddresses} {pin : Fin pins₁ → Bool}
      {ext : Exterior R₁ r₁ ℓ₁ → Bool} (B : BootedPinStart gen G T.publicWords T.registers args pin ext u),
      (nativeLayout) u = reportLayout (planner).before (planner).after (B.start.pub 0).val (controlsBase origin₁ (planner).cube.cables (planner).cube.cells (dir₁).entries ((R₁+1)*tiles))
        (planner).p.parameters (planner).p.siteWidth (planner).p.bodyCap (planner).cube.stop := by
  intro T P G gen args pin ext B
  let chartAt (t : SignedTaskArena.Layout) := reportLayout t.before t.after (B.start.pub 0).val
    (controlsBase origin₁ t.cube.cables t.cube.cells (dir₁).entries ((R₁+1)*tiles))
    t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
  have same := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  exact (cal.frozenOriginalReportLayout_on_boot grid qpos position chart reader chargeFit u B).trans
    (congrArg chartAt same)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarFundedSourceChart
section
/-! # The original funded report chart at the issued argument address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open Packing.RoutingOutputs

theorem controlOfNetwork (installed planner : Layout) (cells cables origin entries ports : ℕ)
    (same : installed.withNetwork cells cables=planner) :
    controlsBase origin planner.cube.cables planner.cube.cells entries ports =
      controlsBase origin cables cells entries ports := by
  subst planner
  rfl

theorem changeChartControl (pre : BeforeTasks) (post : AfterTasks)
    (frame control issued h H body zeroAddr : ℕ) (original : ReportLayout)
    (same : control=issued) (chart : original=reportLayout pre post frame control h H body zeroAddr) :
    original=reportLayout pre post frame issued h H body zeroAddr := by
  subst issued
  exact chart

private meta def applied (x : Expr) (head : Name) : MetaM Expr := do
  let some app ← whnfUntil x head | throwError "expected {head} in the funded chart"
  return app

/-- The existing boot theorem records the original chart and native control word.
Read its actual operands and transport only the cable and cell counts of that word. -/
private meta def chartAtIssuedControl : MetaM Expr := do
  let boot ← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalPlannerLayout_on_boot
  forallTelescopeReducing (← inferType boot) fun xs result => do
    let some cut ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `chargeFit)
      | throwError "expected the calibrated reader before the chosen team"
    let shape := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask_eq) (xs.extract 0 (cut+1))
    let geometry := (← applied (← inferType shape) ``Eq).getAppArgs
    let network := (← applied geometry[1]! ``Layout.withNetwork).getAppArgs
    let sides := (← applied result ``Eq).getAppArgs
    let chart := (← applied sides[2]! ``reportLayout).getAppArgs
    let pointer := (← applied chart[3]! ``controlsBase).getAppArgs
    let move := mkAppN (← mkConstWithLevelParams ``controlOfNetwork)
      #[network[0]!,geometry[2]!,network[1]!,network[2]!,pointer[0]!,pointer[3]!,pointer[4]!,shape]
    let target := mkAppN (mkConst ``controlsBase)
      #[pointer[0]!,network[2]!,network[1]!,pointer[3]!,pointer[4]!]
    let proof := mkAppN (← mkConstWithLevelParams ``changeChartControl)
      (chart.extract 0 4 ++ #[target] ++ chart.extract 4 chart.size ++ #[sides[1]!,move,mkAppN boot xs])
    mkLambdaFVars xs proof

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

-- Build the witness once, infer its proposition and check both declarations in the kernel.
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let proof := ShareCommon.shareCommon (← chartAtIssuedControl)
  if proof.hasMVar || proof.hasFVar || proof.hasSorry then throwError "incomplete issued chart witness"
  let ty := ShareCommon.shareCommon (← inferType proof)
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.FundedChartAtIssuedControl
  addDecl (forceExpose := true) (.defnDecl {
    name := claim, levelParams := [], type := mkSort .zero, value := ty,
    hints := .abbrev, safety := .safe })
  setReducibleAttribute claim
  addDocStringCore claim "The emitted report chart at all original calibration parameters and startup states."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenFundedLayoutAtIssuedControl
  addDecl (.thmDecl {name := n, levelParams := [], type := mkConst claim, value := proof})
  addDocStringCore n "At each actual team boot, the recorded report layout uses the issued control pointer for the published cable and cell counts of that same planner."

end Diagonal

end BorderVNP
end Computability
end OAI
end


