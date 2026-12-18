module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Fused.W0223Front
public import OAI.Fused.W0223Prefix
public import OAI.Fused.W0223Teams
public import OAI.Fused.W0223HostWords

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedRuns
section
namespace OAI.Computability.BorderVNP.Diagonal
open TeamContraction ProcessorSlots
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open Lean Meta Elab Term

/-- Retain the inferred proposition and its witness without duplicating
the applications at the source header and physical frame. -/
private meta def storeFrameCompletion (proof : Expr) : MetaM Expr := do
  let p := mkSort .zero
  let id := mkLambda `P .default p (.bvar 0)
  return mkAppN (Lean.mkConst ``PSigma.mk [.ofNat 1,.zero]) #[p,id,← inferType proof,proof]

private meta def declareFrameCompletion (name : Name) (family : Expr) : TermElabM Unit := do
  let value := ShareCommon.shareCommon (← instantiateMVars family)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete team completion"
  let ty := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered team completion"


/-- The public frame gives the continuation, team index and teams on this
exact source. Use both the teams and their frame certificate at that continuation. -/
private meta def joinTeams223 : TermElabM Expr := do
  let run ← mkConstWithLevelParams ``SignedCalendarAt.issuedOriginalPrefixRuns
  let frames ← mkConstWithLevelParams ``SignedCalendarAt.frozenPrefixTeams_frame
  let complete ← mkConstWithLevelParams ``SignedCalendarAt.frozenSubstantiatedOfTeams
  forallBoundedTelescope (← inferType run) (some 51) fun xs _ => do
    let frame := mkAppN frames ((xs.extract 0 49).push xs.back!)
    let some shape ← whnfUntil (← inferType frame) ``PositiveTeam.HasPublicFrame
      | throwError "expected the public frame on the chosen source"
    let args := shape.getAppArgs
    let proof ← withLocalDeclD `next args[10]! fun next => do
      let applied := mkAppN complete (xs.pop ++ #[args[11]!,mkApp args[12]! next,mkApp frame next])
      mkLambdaFVars #[next] applied
    mkLambdaFVars xs (← storeFrameCompletion proof)

run_cmd Lean.Elab.Command.liftTermElabM do
  declareFrameCompletion `OAI.Computability.BorderVNP.Diagonal.originalCalendarCompletions (← joinTeams223)

private meta def originalCalendarCompletionsView (statement : Bool) : Lean.MetaM Lean.Expr := do
  let fn ← Lean.mkConstWithLevelParams ``originalCalendarCompletions
  Lean.Meta.forallTelescope (← Lean.Meta.inferType fn) fun xs _ => do
    let item := Lean.mkAppN fn xs
    if statement then Lean.Meta.mkForallFVars xs (Lean.mkProj ``PSigma 0 item)
    else Lean.Meta.mkLambdaFVars xs (Lean.mkProj ``PSigma 1 item)

local elab "originalCalendarCompletionsView%" : term => originalCalendarCompletionsView true

/-- Guarded completion of the original teams on the selected calendar column. -/
theorem SignedCalendarAt.frozenSubstantiatedOfOriginalRuns : originalCalendarCompletionsView% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalCalendarCompletionsView false)
    Lean.Elab.Tactic.replaceMainGoal []

end OAI.Computability.BorderVNP.Diagonal
end

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalSourceCompletion
section
namespace OAI.Computability.BorderVNP.Diagonal
set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

open Lean Meta Elab Term

/-- The guarded validator and the original run use the same eight initial
operands. Their final arguments are the guard and the source, respectively. -/
private meta def joinSource223 : TermElabM Expr := do
  let run ← mkConstWithLevelParams ``SignedCalendarAt.issuedOriginalPrefixRuns
  let finish ← mkConstWithLevelParams ``SignedCalendarAt.frozenSubstantiatedOfOriginalRuns
  forallBoundedTelescope (← inferType run) (some 51) fun xs _ => do
    let ctx := (← getLCtx).setUserName xs.back!.fvarId! `h
    withLCtx ctx (← getLocalInstances) do
      let validate := mkAppN finish xs
      let proof ← forallBoundedTelescope (← inferType validate) (some 9) fun actual _ => do
        unless actual.size == 9 do throwError "missing the completion guard"
        let initial := mkAppN (mkAppN run xs) actual.pop
        let .forallE _ domain _ _ ← whnf (← inferType initial)
          | throwError "missing the original source"
        withLocalDeclD `source domain fun source => do
          let joined := mkApp (mkAppN validate actual) (mkApp initial source)
          mkLambdaFVars (actual.push source) joined
      mkLambdaFVars xs (← storeFrameCompletion proof)

run_cmd Lean.Elab.Command.liftTermElabM do
  declareFrameCompletion `OAI.Computability.BorderVNP.Diagonal.chosenSourceCompletion (← joinSource223)

private meta def chosenSourceCompletionView (statement : Bool) : Lean.MetaM Lean.Expr := do
  let fn ← Lean.mkConstWithLevelParams ``chosenSourceCompletion
  Lean.Meta.forallTelescope (← Lean.Meta.inferType fn) fun xs _ => do
    let item := Lean.mkAppN fn xs
    if statement then Lean.Meta.mkForallFVars xs (Lean.mkProj ``PSigma 0 item)
    else Lean.Meta.mkLambdaFVars xs (Lean.mkProj ``PSigma 1 item)

local elab "chosenSourceCompletionView%" : term => chosenSourceCompletionView true

/-- The original source on a single inverse has its protected terms on that very inverse. -/
theorem SignedCalendarAt.chosenOriginalSourceComplete : chosenSourceCompletionView% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← chosenSourceCompletionView false)
    Lean.Elab.Tactic.replaceMainGoal []

end OAI.Computability.BorderVNP.Diagonal
end


