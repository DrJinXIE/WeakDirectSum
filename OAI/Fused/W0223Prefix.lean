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

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalPrefixRuns
section
/-! # Original prefix runs on the actual booted frozen-calendar column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction.ProcessorSlots
set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

-- The producer already pairs the run with its type. Its projection is
-- issuedOriginalPrefixRunsOnTeams, so repacking it adds no data.
noncomputable def preparedRun := @sourceRequestsAtTeam

-- Generalize the certified public frame over an arbitrary next state
-- and any team family of the type accepted by preparedRun.
local elab "runAtCalendarTeam%" : term => do
  let c ← mkConstWithLevelParams ``preparedRun
  let f ← mkConstWithLevelParams ``SignedCalendarAt.frozenPrefixTeams_frame
  forallBoundedTelescope (← inferType c) (some 50) fun xs rest => do
    let frame := mkAppN f (xs.extract 0 49)
    forallBoundedTelescope (← inferType frame) (some 1) fun _ ty => do
      let some hp ← whnfUntil ty ``PositiveTeam.HasPublicFrame
        | throwError "expected the certified public frame"
      let cert := hp.getAppArgs
      withLocalDecl `Next .implicit (mkSort .one) fun nextTy =>
        forallBoundedTelescope rest (some 1) fun input rest => do
          let family := mkForall `_ .default nextTy rest.bindingDomain!
          withLocalDeclD `teams family fun teams => do
            let stableTy := mkAppN hp.getAppFn
              (cert.extract 0 10 ++ #[nextTy,input[0]!,teams,cert[13]!])
            withLocalDeclD `stable stableTy fun stable =>
              withLocalDeclD `next nextTy fun next => do
                let value := mkAppN c (xs ++ input ++ #[mkApp teams next, mkApp stable next])
                mkLambdaFVars (xs ++ #[nextTy,input[0]!,teams,stable,next]) (mkProj ``Sigma 1 value)

noncomputable def originalTeamRunRequest := runAtCalendarTeam%

-- Read both team domains from the public-frame certificate.
local elab "specializeOriginalPrefix%" : term => do
  let run ← mkConstWithLevelParams ``originalTeamRunRequest
  let frames ← mkConstWithLevelParams ``SignedCalendarAt.frozenPrefixTeams_frame
  forallBoundedTelescope (← inferType run) (some 50) fun xs _ => do
    let frame := mkAppN frames (xs.extract 0 49)
    forallBoundedTelescope (← inferType frame) (some 1) fun js ty => do
      let some hp ← whnfUntil ty ``PositiveTeam.HasPublicFrame
        | throwError "expected a public-frame certificate"
      let params := hp.getAppArgs
      let applied := mkAppN run (xs ++ params.extract 10 13 ++ #[mkAppN frame js])
      mkLambdaFVars (xs ++ js) applied

set_option cleanup.letToHave false in
/-- The local report runs use exactly the public words of the chosen frozen
boot. The private run, ordered ownership and original route are those of the
given prepared source on that boot. -/
noncomputable def SignedCalendarAt.issuedOriginalPrefixRuns := specializeOriginalPrefix%

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarOriginalCableCapacity
section
/-! # The capacity of the original calendar cables on the installed packet layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open Packing.RoutingOutputs RoutingISA
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

def capacityReceipt {P : Prop} (h : P) : PSigma fun q : Prop => q := ⟨P,h⟩


-- Substitute the grid of the execution in the original calendar's
-- capacity bound, retaining all other indices, including the history.
local elab "calendarCapacity%" : term => do
  let bound ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_meanPairCapacity
  forallBoundedTelescope (← inferType bound) (some 51) fun xs _ => do
    let some gridTy ← whnfUntil (← inferType xs[39]!) ``LocatedSignedGridAt
      | throwError "missing grid of the original calendar"
    let executionArgs := xs.extract 0 20 ++ #[xs[33]!,xs[34]!,xs[35]!,xs[21]!,xs[20]!,gridTy.getAppArgs.back!]
    let execTy := mkAppN (← mkConstWithLevelParams ``FrozenExecutionAt) executionArgs
    withLocalDeclD `oper execTy fun oper => do
      let grid := mkAppN (← mkConstWithLevelParams ``FrozenExecutionAt.grid) (executionArgs.push oper)
      let args := xs.set! 39 grid
      -- The free bits and cable enumeration predate the private gap.
      -- Reuse both but instantiate the general theorem at the planner gap.
      let claim ← whnf (← inferType (mkAppN bound args))
      let some ord := claim.find? (fun e => e.isAppOfArity ``NativeDemands.cableOrder 8)
        | throwError "missing calendar cable order"
      if ord.hasLooseBVars then throwError "the cable order depends on the pair"
      let some net ← whnfUntil ord.getAppArgs[5]! ``CellEntries.EnrichedTape.network
        | throwError "expected the enriched network of the calendar"
      let free := net.getAppArgs[32]!
      let task := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask) (args.extract 0 49)
      let gap := mkApp (mkConst ``SignedTaskArena.Parameters.privateGap) (mkApp (mkConst ``SignedTaskArena.Layout.p) task)
      let rule ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_meanPairCapacityForOrder
      let proof := mkAppN rule (args.extract 0 40 ++ #[xs[41]!,xs[42]!,xs[49]!,xs[50]!,free,gap,ord])
      let receipt := mkApp2 (mkConst ``capacityReceipt) (← inferType proof) proof
      mkLambdaFVars (xs.set! 39 oper) receipt

noncomputable def actualCableCapacity := calendarCapacity%

local elab "calendarCapacityProof%" : term => do
  let c ← mkConstWithLevelParams ``actualCableCapacity
  forallTelescope (← inferType c) fun xs _ => do
    mkLambdaFVars xs (mkProj ``PSigma 1 (mkAppN c xs))

/-- The sum of the crossing cable widths at each ordered pair of actual cell
labels fits the installed packet blocks. The network, field bits, row sizes,
private gap and cable numbering are those used by this calendar. -/
theorem SignedCalendarAt.originalArgumentPairBound : type_of% (calendarCapacityProof%) :=
  @(calendarCapacityProof%)

end Diagonal

end BorderVNP
end Computability
end OAI
end


