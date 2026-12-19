module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
public import OAI.Fused.W0232
public import OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation
public import OAI.Fused.W0057
public import OAI.Fused.W0181
public import OAI.Grouped.G073

import all OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedCalendarPaidEmissionTerm
section
/-! # The paid argument emitter on the selected report opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term FiniteEvaluator RoutingISA.Evaluator

private meta def argumentNames (declaration : Name) : MetaM (Array Name) := do
  let c ← getConstInfo declaration
  forallTelescope c.type fun xs _ => xs.mapM fun x => x.fvarId!.getUserName



private meta def emissionAtRecordedCalendar (lookup : Expr) : MetaM Expr := do
  let sel ← OAI.Computability.BorderVNP.Diagonal.storedLookupTerm lookup
  unless sel.isAppOf ``SignedCalendarAt.frozenLookupAt do throwError "expected the recorded calendar lookup"
  let xs := sel.getAppArgs
  let labels ← argumentNames ``SignedCalendarAt.frozenLookupAt
  let some opAt := labels.idxOf? `oper | throwError "missing the native operating calendar"
  let some vAt := labels.idxOf? `values | throwError "missing the original value table"
  let some hAt := labels.idxOf? `hist | throwError "missing its history"
  let oper := xs[opAt]!
  let grid ← mkProjection oper `grid
  let funding ← mkProjection oper `funding
  let statics := xs.extract 0 opAt ++ #[grid] ++ xs.extract (opAt+1) vAt
  return mkAppN (Lean.mkConst ``SignedCalendarAt.frozenMarkedReportEmission sel.getAppFn.constLevels!)
    (statics ++ #[funding,xs[vAt]!,xs[hAt]!])

private meta def routeAtRecordedCalendar (lookup row admitted : Expr) : MetaM Expr := do
  let emitter ← emissionAtRecordedCalendar lookup
  let .forallE _ target _ _ ← whnf (← inferType emitter)
    | throwError "expected the native emitter's route"
  let some route ← whnfUntil target ``Subtype | throwError "expected an admitted original route"
  return mkAppN (Lean.mkConst ``Subtype.mk route.getAppFn.constLevels!)
    (route.getAppArgs ++ #[row,admitted])

/-- Put the observed row in the original emitter's own route type, retaining
the admission proof supplied by the registered source. -/
elab "originalPaidRoute%" lookup:term:max row:term:max admitted:term:max : term => do
  routeAtRecordedCalendar (← elabTerm lookup none) (← elabTerm row none) (← elabTerm admitted none)

private meta def markedEmissionAtReturn (lookup route team advance report axis input marks ready place : Expr) : MetaM Expr := do
  let emitter ← emissionAtRecordedCalendar lookup
  let some returned ← whnfUntil (← inferType advance) ``Returns
    | throwError "expected the actual control return"
  let #[_,_,pub,mac,regs,ownedMem] := returned.getAppArgs
    | throwError "unexpected control machine parameters"
  let some entry ← whnfUntil (← inferType ready) ``OpenSuffix.Ready
    | throwError "expected the selected entry's ready control suffix"
  let #[stage,_,_,_] := entry.getAppArgs | throwError "unexpected native suffix arguments"
  let some issuance ← whnfUntil (← inferType marks) ``SignedCalendarAt.frozenIssuedMarkers
    | throwError "expected the original geometry RAM marker"
  let ram := issuance.getAppArgs.back!
  return mkAppN emitter #[route,team,pub,mac,regs,ownedMem,stage,advance,report,axis,input,
    ram,marks,ready,place]

/-- Specialize the paid emitter on the selected calendar, actual machine return
and native marker. Its remaining arguments start after the opening placement. -/
elab "paidAtSelectedReturn%" lookup:term:max route:term:max team:term:max advance:term:max
    report:term:max axis:term:max input:term:max marks:term:max ready:term:max place:term:max : term => do
  let arguments ← #[lookup,route,team,advance,report,axis,input,marks,ready,place].mapM fun t => elabTerm t none
  markedEmissionAtReturn arguments[0]! arguments[1]! arguments[2]! arguments[3]! arguments[4]!
    arguments[5]! arguments[6]! arguments[7]! arguments[8]! arguments[9]!

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSelectedHostPublication
section
/-! # Physical publication at every candidate admitted by an original calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction

private meta def inputPosition (fields : Array Expr) (key : Name) : MetaM Nat := do
  let some pos ← fields.findIdxM? (fun x => do return (← x.fvarId!.getUserName).eraseMacroScopes == key) |
    throwError "missing original calendar input {key}"
  return pos

private meta def atSelected (model value : Expr) (field : Name) : Expr :=
  mkAppN (Lean.mkConst field model.getAppFn.constLevels!) (model.getAppArgs.push value)

/-- Bind the submitted wire and equal declared header, its initial frame, and the
actual selected sites on that frame, preserving the implicit public arguments. -/
private meta def bindOriginalFrame (sites : Expr) (next : Expr → TermElabM Expr) : TermElabM Expr := do
  let rec bind (names : List Name) (family type : Expr) : TermElabM Expr := do
    match names with
    | [] => withLocalDeclD `s family fun selected => do
      mkLambdaFVars #[selected] (← next selected)
    | name :: rest =>
      let .forallE _ domain codomain _ ← whnf type | throwError "missing original wire, extent or initial frame"
      withLocalDecl name .implicit domain fun item => do
        let tail ← bind rest (mkApp family item) (codomain.instantiate1 item)
        mkLambdaFVars #[item] tail
  bind [`wire,`extent,`frame] sites (← inferType sites)

meta def calibratedPublication : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallTelescopeReducing (← inferType lookup) fun original _ => do
    let prototype := mkAppN lookup original
    let some model ← whnfUntil (← inferType prototype) ``PreparationFrame.SelectedLookupSites |
      throwError "expected the original calendar's registered lookup"
    let decl ← getConstInfo ``PreparationFrame.SelectedLookupSites
    let field := fun name => do
      forallTelescope decl.type fun ps _ => do
        return model.getAppArgs[← inputPosition ps name]!
    let some planner ← whnfUntil (← field `task) ``SignedCalendarAt.frozenPlannerTask |
      throwError "expected the original calibrated planner task"
    let data ← planner.getAppArgs.mapM exprToSyntax
    let plannerSyntax ← `(@SignedCalendarAt.frozenPlannerTask $data*)
    let oper := original[← inputPosition original `oper]!
    let routing ← exprToSyntax (← mkProjection oper `routing)
    let values ← exprToSyntax original[← inputPosition original `values]!
    let hist ← exprToSyntax original[← inputPosition original `hist]!
    let family := atSelected model prototype ``PreparationFrame.SelectedLookupSites.SitesAt
    let allSites ← bindOriginalFrame family fun selected => do
      let some actual ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites |
        throwError "expected the sites recorded on the declared original frame"
      let sites := atSelected actual selected ``PreparationFrame.SelectedLookupSites.returnedSite
      forallBoundedTelescope (← inferType sites) (some 2) fun here _ => do
        unless here.size==2 do throwError "expected the recorded exterior and team"
        let s ← exprToSyntax selected
        let x ← exprToSyntax here[0]!
        let u ← exprToSyntax here[1]!
        let recorded ← elabTerm (← `(nativeHostPublicationAt% $plannerSyntax $routing $values $hist $s $x $u)) none
        synthesizeSyntheticMVarsNoPostponing
        let physical ← instantiateMVars (mkProj ``And 1 recorded)
        if physical.hasMVar || physical.hasSorry then throwError "unresolved native publication data"
        mkLambdaFVars here physical
    return ← mkLambdaFVars original allSites

def publish_W0252p0 {P : Prop} (actual : P) : PSigma (fun p : Prop => p) := ⟨P,actual⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
-- Check the report as one dependent pair so shared evidence is checked once.
open Lean Meta Elab Term in
run_cmd Lean.Elab.Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ `originalCalendarPublication
  let ty ← elabType (← `(term| PSigma (fun p : Prop => p)))
  let native ← calibratedPublication
  let term := mkAppN (← mkConstWithLevelParams ``publish_W0252p0) #[← inferType native,native]
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars term
  if value.hasFVar || value.hasMVar || value.hasSorry then
    throwError "incomplete report"
  let (type, value) := ShareCommon.shareCommon' (← instantiateMVars ty, value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })

/-- At every registered selection of this actual numerical calendar, the original
header, packet memory and signed pin are published on its recorded physical state. -/
theorem SignedCalendarAt.frozenSelectedHostPublication : originalCalendarPublication.1 := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (mkProj ``PSigma 1 (← mkConstWithLevelParams ``originalCalendarPublication))
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end
