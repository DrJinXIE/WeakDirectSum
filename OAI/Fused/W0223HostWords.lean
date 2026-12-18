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

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarLookupHostWords
section
/-! # Word widths of the host on the selected frozen calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit.Fields

variable {s e p cells depth k w : ℕ} {σ : Type*}

/-- The bit width of an owner in this physical field. -/
abbrev ownerWidth (_ : Fields s e p cells depth k w σ) : ℕ := k

/-- The bit width of a cable, auxiliary, or port width in this physical field. -/
abbrev fieldWord (_ : Fields s e p cells depth k w σ) : ℕ := w

end Packing.CellAddressCircuit.Fields

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule TeamScales TeamContraction ProcessorSlots
open VPVNP FieldProcessor RoutingISA GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 8200
set_option maxHeartbeats 4000000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- The issued geometry's owner and field words fit the native machine. The
original directory and planner arena use the same word for every host index. -/
theorem SignedCalendarAt.frozenLookupHostWordBounds (values : _) (hist : _) :
    let field := (cal.frozenReportGeometry oper.grid qpos position chart reader chargeFit values hist).1
    let w := b.physical.word (l+1)
    let dir := cal.frozenDirectory
    let arena := (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube
    field.ownerWidth ≤ field.fieldWord ∧ field.fieldWord ≤ w ∧ b.physical.teamsPred (l+1)+1 ≤ 2^w ∧
      stretch b.ρ (l+1) ≤ 2^w ∧ dir.fields ≤ 2^w ∧ dir.literal < 2^w ∧
      arena.cells ≤ 2^w ∧ arena.cellStride ≤ 2^w := by
  intro field w dir arena
  have short := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
  have room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  have layout := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  obtain ⟨_, _, teams, processors, fields, literal, cells, stride, _, _⟩ := room
  exact ⟨short, le_rfl, teams, processors, fields, literal,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) layout) ▸ cells,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride) layout) ▸ stride⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOwnedHostWordsType
section
/-! # Source words on the original calendar's joint host memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

/-- Read the source operand of the installed mixed-memory theorem on its original route
and joint owner return. That operand is independent of the subsequently chosen report. -/
private meta def ownedHostWordView {α : Type} (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let lift ← mkConstWithLevelParams ``SignedCalendarAt.frozenLiftHostReport
  forallTelescopeReducing (← inferType lift) fun xs _ => do
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes
    let some owner := names.idxOf? `owned | throwError "the host lift must receive an original joint return"
    let some host := xs.back? | throwError "the host lift must receive original source words"
    let raw ← inferType host
    let some words ← whnfUntil raw ``ExternalSew.Fragments.SourceWords
      | throwError "expected the native fragment's source words"
    for x in xs.extract (owner+1) xs.size do
      if words.containsFVar x.fvarId! then
        throwError "the joint host reading cannot depend on a later report input"
    k (xs.extract 0 (owner+1)) words

local elab "ownedHostWords%" : term => do
  ownedHostWordView fun inputs words => mkLambdaFVars inputs words

/-- All fragment source bits are present on their original W-selected owners after the
joint host exchange, at the calendar's input, selector and actual owned return. -/
noncomputable abbrev SignedCalendarAt.OwnedHostWords := ownedHostWords%

private meta def ownedHostWordEquation : MetaM (Expr × Expr) := do
  ownedHostWordView fun inputs words => do
    let lhs := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords) inputs
    return (← mkForallFVars inputs (← mkEq lhs words), ← mkLambdaFVars inputs (← mkEqRefl words))

local elab "ownedHostEquation%" : term => do return (← ownedHostWordEquation).1

/-- The named joint reading uses the original physical state and the native slot coordinates. -/
abbrev SignedCalendarAt.OwnedHostWordIdentity : Prop := ownedHostEquation%

/-- Expand the joint reading to the exact native source operand of the installed report lift. -/
theorem SignedCalendarAt.ownedHostWords_eq : SignedCalendarAt.OwnedHostWordIdentity := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← ownedHostWordEquation).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalOwnedHostWords
section
/-! # The joint host reading on every original calendar field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots RoutingISA.Evaluator

private meta def operandMap (e : Expr) : MetaM (Std.HashMap Name Expr) := do
  let some name := e.getAppFn.constName? | throwError "expected a native routing declaration"
  let args := e.getAppArgs
  forallBoundedTelescope (← getConstInfo name).type (some args.size) fun formals _ => do
    let mut map : Std.HashMap Name Expr := {}
    for formal in formals, arg in args do
      map := map.insert (← formal.fvarId!.getDecl).userName.eraseMacroScopes arg
    return map

private meta def originalProjection (e : Expr) (field : Nat) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  let some name := ty.getAppFn.constName? | throwError "expected a native field tuple"
  return mkProj name field e

/-- Read the physical start and the entire prefix tuple from the already checked calendar
report family. Its report at one team determines the starting program at that team. -/
private meta def originalJointSource : MetaM Expr := do
  let .defnInfo registered ← getConstInfo ``SignedCalendarAt.OriginalBareReturnType
    | throwError "expected the original calendar report type"
  forallTelescope registered.value fun xs result => do
    let some bare ← whnfUntil result ``BootedPinStart.BareAssignmentReturns
      | throwError "expected the original field's report rows"
    let inputs ← operandMap bare
    let some lifted ← whnfUntil bare ``PLift | throwError "expected the chronological report family"
    let some valueAt ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "the original report family must specify its source matrices"
    forallBoundedTelescope lifted.appArg! (some 2) fun fu report => do
      let f := fu[0]!
      let u := fu[1]!
      let source := match report.consumeMData with
        | .letE _ _ val body _ => body.instantiate1 val
        | other => other
      let some tuple := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.routedBareTuple && e.containsFVar f.fvarId!)
        | throwError "the acquired report must visit the original routed tuple"
      let some start := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.start && e.containsFVar u.fvarId! && e.containsFVar f.fvarId!)
        | throwError "the acquired report must have the original team's native start"
      let starts ← mkLambdaFVars #[u] start
      let active ← originalProjection tuple 1
      let ctor := ``PinStart.ownedVisits
      let owned ← forallTelescope (← getConstInfo ctor).type fun binders _ => do
        let args ← binders.mapM fun x => do
          let k := (← x.fvarId!.getDecl).userName.eraseMacroScopes
          if k == `S then return starts
          if k == `p then return active
          let some a := inputs.get? k | throwError "missing native owner argument {k}"
          return a
        return mkAppN (← mkConstWithLevelParams ctor) args
      let pin ← originalProjection f 0
      let rest ← originalProjection f 1
      let history ← originalProjection rest 0
      let route ← originalProjection (← originalProjection (← originalProjection rest 1) 0) 0
      let fixedArgs := xs.extract 0 (valueAt+1)
      let words := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords)
        (fixedArgs ++ #[history,route,pin,owned])
      let family ← mkLambdaFVars xs (← mkForallFVars #[f] words)
      if family.hasFVar then throwError "the original joint source must be independent of the chosen report team"
      return family

local elab "originalJointSource%" : term => originalJointSource

/-- The original joint host state on each full field contains its W-selected source bits. -/
noncomputable abbrev SignedCalendarAt.OriginalOwnedHostWords := originalJointSource%

end Diagonal

end BorderVNP
end Computability
end OAI
end
