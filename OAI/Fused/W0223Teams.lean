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

-- SOURCE OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedTeams
section
/-! # Guarded completion for the issued teams at a fixed calendar frame -/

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







open CellMacro.Generator DiagonalTallyCellReports BorderVNP.Cube.Physical.NativeAssignments
attribute [local irreducible] CoreDirectory.preparedRoutedRows SeedPlan.SubstantiatedRequest

/-- Recover the particular candidate indexed by a proof about its issued rows. -/
abbrev candidateOfRows {na nb nl nsym ncode nin nword nt ndigit outWidth : ℕ}
    {id : BorderVNP.Cube.TableEntry na nb nl nsym ncode → ℕ} {gen : Fragment IO}
    {X : UncheckedCandidate id gen nin nword nt ndigit outWidth} {report : Fin nt → ReportLayout}
    {cells : ∀ u,List (AssignedCell (report u))} (_ : X.UsesRows cells) := X

/-- Replace the parameter component after identifying the concrete arena. -/
theorem withSourceParameters {arena : CubeArena.Layout}
    {id : BorderVNP.Cube.TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ}
    {installed : SignedTaskArena.Layout} {source stored : SignedTaskArena.Parameters}
    (layout : installed=⟨arena,id,stored⟩) (parameters : source=stored) :
    installed=⟨arena,id,source⟩ := by
  cases parameters
  exact layout


open Lean Meta Elab Term

/-- Retain the inferred proposition and its witness without duplicating
the applications at the source header and physical frame. -/
private meta def storeTeamClaim223 (proof : Expr) : MetaM Expr := do
  let p := mkSort .zero
  let id := mkLambda `P .default p (.bvar 0)
  return mkAppN (Lean.mkConst ``PSigma.mk [.ofNat 1,.zero]) #[p,id,← inferType proof,proof]

private meta def declareTeamClaim223 (name : Name) (family : Expr) : TermElabM Unit := do
  let value := ShareCommon.shareCommon (← instantiateMVars family)
  if value.hasFVar || value.hasMVar || value.hasSorry then throwError "incomplete team completion"
  let ty := ShareCommon.shareCommon (← inferType value)
  addDecl (forceExpose := true) (.defnDecl {
    name, levelParams := [], type := ty, value,
    hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe })
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered team completion"

/-- The fields are already part of the type of the verified site capacity. -/
local elab "readCertifiedFields% " x:ident : term => do
  let ty ← inferType (← getFVarFromUserName x.getId)
  let some cap ← whnfUntil ty ``PhysicalEpochs.SiteCap | throwError "expected the proved capacity"
  return cap.getAppArgs[cap.getAppNumArgs - 3]!

/-- Reuse the physical source parameters when applying the report layout:
the two facts are about the very same task, with the same first arguments. -/
local elab "sourceLayout223% " params:term:max r:term:max total:term:max depth:term:max ep:term:max
    cells:term:max level:term:max numbering:term:max : term => do
  let p ← elabTerm params none
  let rr ← elabTerm r none
  let R ← elabTerm total none
  let d ← elabTerm depth none
  let T ← elabTerm ep none
  let c ← elabTerm cells none
  let h ← elabTerm level none
  let num ← elabTerm numbering none
  let args := p.getAppArgs ++ #[rr,R,d,T,c,← mkEqRefl rr,h,← mkEqRefl T,← mkEqRefl R,num]
  let layout := mkAppN (← mkConstWithLevelParams ``JointSchedule.frozenSignedTask_reportLayout) args
  let some (_,installed223,reported223) := (← whnf (← inferType layout)).eq?
    | throwError "expected the signed report layout"
  let some (_,source223,stored223) := (← whnf (← inferType p)).eq?
    | throwError "expected the signed task parameters"
  let some report ← whnfUntil reported223 ``SignedTaskArena.Layout.mk
    | throwError "expected the report task"
  let a := report.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``withSourceParameters)
    #[a[0]!,a[1]!,installed223,source223,stored223,layout,p]

/-- Use the issuing procedure's actual table and typed team frame. -/
local elab "declareTeamCompletion223 " body:term : command => Lean.Elab.Command.liftTermElabM do
  let fn ← mkConstWithLevelParams ``SignedCalendarAt.issuedOriginalPrefixRunsOnTeams
  let ty ← inferType fn
  let mut rest := ty
  let mut num := 0
  while rest.isForall do
    num := num + 1
    if rest.bindingName! == `stable then break
    rest := rest.bindingBody!
  unless rest.bindingName! == `stable do throwError "missing the issued team frame"
  let value ← withLCtx {} {} <| forallBoundedTelescope ty (some num) fun xs _ => do
    let ctx := (← getLCtx).setUserName xs.back!.fvarId! `teamFrame
    let ctx := ctx.setBinderInfo xs[xs.size-3]!.fvarId! .default
    withLCtx ctx (← getLocalInstances) do
      let proof ← elabTerm body none
      synthesizeSyntheticMVarsNoPostponing
      mkLambdaFVars xs (← storeTeamClaim223 (← instantiateMVars proof))
  declareTeamClaim223 `OAI.Computability.BorderVNP.Diagonal.originalTeamsCompletions value

set_option cleanup.letToHave false in
declareTeamCompletion223
  let bounds := cal.frozenSpliceBounds grid
  let leaf := ((cal.seed.choose)).frozenLeaf (tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))) ((Fintype.equivFin (Fin (Fintype.card (Cube D)) → Deck ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+2))).symm) position (cal.frozenWitness) (ParseTable.signedLiteralCode (s:=(stretch b.σ (l+1))) ord) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Site)).toEmbedding) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Edge)).toEmbedding) ((Fintype.equivFin (Fin ((stretch b.ρ (l+1))) × Fin (publicWidth ((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))))))).toEmbedding) values (fun _ : Unit => false)
  let words := (((((cal.seed.choose)).execute (tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))) ((Fintype.equivFin (Fin (Fintype.card (Cube D)) → Deck ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+2))).symm) position Unit).choose)).eval (fun _ : Unit => false)
  have capBound := ((cal.seed.choose)).frozenLeaf_bankCap (tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))) ((Fintype.equivFin (Fin (Fintype.card (Cube D)) → Deck ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+2))).symm) position (cal.frozenWitness) (ParseTable.signedLiteralCode (s:=(stretch b.σ (l+1))) ord) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Site)).toEmbedding) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Edge)).toEmbedding) ((Fintype.equivFin (Fin ((stretch b.ρ (l+1))) × Fin (publicWidth ((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))))))).toEmbedding) values (fun _ : Unit => false)
  let fields := readCertifiedFields% capBound
  have cover : (CoverScale.sites (Cube D) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1):ℝ) ≤ (stretch b.ρ (l+1))*((l+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [grid.depth_eq]
    exact cal.length.cover.2.2.2.1
  let complete := fun (capacity : ℕ) => ((cal.seed.choose)).substantiatedRequestWithSourceFacts (D:=D) (m:=«m») (e:=paid) (S:=S)
    (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) («pin»:=(adv (adviceScale b.σ b.ρ (l+1)))+6) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (k:=l) (d:=(CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) (s:=(stretch b.σ (l+1)))
    (regs:=64) (rw:=(b.physical.word (l+1))) (ec:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1)
    (copies:=(TeamScales.width (l+1) scales.α)) (T:=(epochs scales.τ (l+1))) (header:=header) (order:=((Fintype.equivFin (Fin (Fintype.card (Cube D)) → Deck ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+2))).symm)) (digits:=(b.physical.word (l+1)))
    (gen:=SparseExterior.driver) (reserve:=(SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1))) (groups:=(BorderVNP.Cube.alphabet scales.α (l+1))) (capacity:=capacity)
    cube φ ord chart (cube.signedSiteProgram paid) ((cal.sites.choose)).fits (cal.frozenWitness) position ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Site)).toEmbedding) ((Fintype.equivFin ((((cal.frozenWitness)).routedFine position).Edge)).toEmbedding) ((Fintype.equivFin (Fin ((stretch b.ρ (l+1))) × Fin (publicWidth ((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6)))))))).toEmbedding) values words leaf.property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) t i) z).val) (((cal.frozenSites grid qpos position chart reader chargeFit)).enrichedFree (cube.signedSiteProgram paid) ((signedProgram (cube.cubeID paid)).program) (l+1) (Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1))) (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) grid.count bounds.2.1 scales.α ((scales.τ:ℝ)/5) bounds.1 ((cal.sites.choose)).literalSize bounds.2.2 (Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))+1)))
    ((cal.frozenTask grid qpos position chart reader chargeFit)).cube ((((cal.frozenTask grid qpos position chart reader chargeFit)).p)).sourceDirectories ((((cal.frozenTask grid qpos position chart reader chargeFit)).p)).report.bundles ((((cal.frozenTask grid qpos position chart reader chargeFit)).p)).report.marked
    (Nat.clog 2 ((stretch b.ρ (l+1))*(2*l+1)+1)) (b.physical.word (l+1)) ((((cal.frozenTask grid qpos position chart reader chargeFit)).p)).siteWidth ((((cal.frozenTask grid qpos position chart reader chargeFit)).p)).bodyCap
    scales b cal.tally rfl rfl rfl rfl rfl fields cover cal.seed.choose_spec.choose_spec.2.2.2.2 capBound le_rfl
  have digitsEq : (b.physical.word (l+1))=b.physical.tally (l+1) :=
    (b.sizes (Nat.succ_pos l)).2.2.1.trans (b.sizes (Nat.succ_pos l)).2.2.2.1.symm
  have layoutEq := sourceLayout223% (b.frozenSignedTask_sourceParameters cube l (stretch b.σ (l+1)) header ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)) ((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1))
      ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1)) ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).directories)
    ((stretch b.ρ (l+1))) ((b.physical.teamsPred (l+1))) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((epochs scales.τ (l+1))) (Fintype.card (Cube D → Deck (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))+1)))
    (grid.depth_eq.symm) ((Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)+1) (epochs scales.τ (l+1))+1))))
  have localScale := grid.issuedReportScale (by omega)
  let originalAt := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  let result := fun prep base ownerTable issued raw h v guard =>
      let received := originalAt prep base ownerTable issued raw h v teamFrame
      let assigned := candidateOfRows received.1
      let hdr := cal.frozenOriginalHeader grid qpos position chart reader chargeFit values h v
      complete _ assigned hdr (fun _ => (reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)) (Allocation.stop (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory ((b.physical.teamsPred (l+1))) ((stretch b.ρ (l+1))) (((tapeTemplate (R:=(b.physical.teamsPred (l+1))) (r:=(stretch b.ρ (l+1))) (link:=(TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (regs:=64) (w:=(b.physical.word (l+1))) (e:=(Wires.sortExponent (block (((scales.τ:ℝ)/5)) (l+1)))) (width:=(b.physical.word (l+1))+1) (k:=l) (a:=(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))))) ((cube.signedSiteProgram paid)) ((cal.sites.choose)).fits (((pairedTableParameters (l+1) ((stretch b.σ (l+1)))+2)*((adv (adviceScale b.σ b.ρ (l+1)))+6))))).program.length+(cutWidth (l+1)+(setupWidth ((b.physical.word (l+1))+1) (l+1)+(prefixCapacity ((stretch b.ρ (l+1))) 32 64 ((b.physical.word (l+1))) (l+1)+1+(FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1)))))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth ((stretch b.ρ (l+1))) (l+1) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)) ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1)) (b.physical.word (l+1))) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).frame (Allocation.dest (((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).next+7*((freeDirectory (b.physical.teamsPred (l+1)) (stretch b.ρ (l+1)) ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)).literal (TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1)) (GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1))) (GridHosts.inputBlockWidth (stretch b.ρ (l+1)) (l+1) (Fintype.card (Cube D)) (CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) ((fan S)^(epochs scales.τ (l+1))*(GridHosts.tileCount (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)))) (seedDescriptionWidth (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (header*logWidth ((stretch b.ρ (l+1))) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) ((stretch b.ρ (l+1))) (Fintype.card (Cube D)) ((CoverScale.initialDepth (Cube D) ((stretch b.ρ (l+1))) (l+1)-1)) (Fintype.card (Direction (Fintype.card (Cube D))))))))).candidates) (SeedPlan.profileReserve ((stretch b.ρ (l+1))) (l+1)) ((((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).raw.reserve (geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) ((stretch b.ρ (l+1))) (l+1)))).size ((cal.locatedGateTable grid qpos position ((reader.startupArenaWith (n:=l+1) (reg:=64) ((cube.signedSiteProgram paid)) ((FieldProcessor.freeWidth ((cube.signedSiteProgram paid)) scales.α 32 64 ((stretch b.ρ (l+1))) ((b.physical.word (l+1))) (l+1))) ((TeamScales.link (((scales.τ:ℝ)/5)) ((b.physical.teamsPred (l+1))+1) (l+1))) ((cal.frozenLayout chart reader chargeFit)).header)))).outputs (b.physical.word (l+1)))
        digitsEq hm (stretch_one ..) (grid.block_le.trans_eq grid.link_eq) (cube.scalarDictionary_positive paid)
        (fun z => cube.scalarNumber_le_last paid (.inl z)) (cost:=1) (breadth:=breadth) (exponent:=E+2)
        (steps:=sourcePower) (by rw [one_mul]; exact localScale)
        cal.privateCell cal.sourceDigits rfl raw h ⟨v,guard⟩ received (cal.frozenTask grid qpos position chart reader chargeFit) layoutEq
  result

private meta def originalTeamsCompletionsView (statement : Bool) : Lean.MetaM Lean.Expr := do
  let fn ← Lean.mkConstWithLevelParams ``originalTeamsCompletions
  Lean.Meta.forallTelescope (← Lean.Meta.inferType fn) fun xs _ => do
    let item := Lean.mkAppN fn xs
    if statement then Lean.Meta.mkForallFVars xs (Lean.mkProj ``PSigma 0 item)
    else Lean.Meta.mkLambdaFVars xs (Lean.mkProj ``PSigma 1 item)

local elab "originalTeamsCompletionsView%" : term => originalTeamsCompletionsView true

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfTeams : originalTeamsCompletionsView% := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalTeamsCompletionsView false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI
end


