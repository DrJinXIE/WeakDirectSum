module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G059
public import OAI.Grouped.G060
public import OAI.Fused.W0076
public import OAI.Grouped.G055
public import OAI.Fused.W0120
public import OAI.Grouped.G058
public import OAI.Compact.P129
public import OAI.Grouped.G001
public import OAI.Grouped.G053
public import OAI.Grouped.G047
public import OAI.Fused.B0358
public import OAI.Grouped.G043
public import OAI.Grouped.G056
public import OAI.Compact.P103
public import OAI.Grouped.G035
public import OAI.Grouped.G051
public import OAI.Fused.W0110
public import OAI.Grouped.G039

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0131
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
section
/-! # Actual ledger and lead-packet readback on the canonical inverse of the native fiber -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)

local notation "pdim" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

variable {time link inner length : ℕ} {Edge : Type}
    (W : Wiring R r time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
open scoped BigOperators Classical

/-- The canonical inverse inserts exactly the guarded source's private data.
Its forced report and claim words put the original numbered team and decoded
path tally in the returning native memory. -/
noncomputable def NativeColumnFiber.ofCompletedPackets (j : Idx)
    (packetAt : ∀ i z v (hv : guard i z v), reader.CompletedPacket W (rows i z v).candidate (complete i z v hv)
      i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j))
    (totals : ∀ i z v (hv : guard i z v) c,
      (∑ t,(complete i z v hv).rows t c) =
        ∑ t,DiagonalTallyRAM.tallyRow ((assigned i ⟨z,decode i z ⟨v,hv⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) t c) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  apply NativeColumnFiber.ofPrepared reader S J prep banks rows header guard sound complete decode assigned j
  · intro i z v hv u
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact UncheckedCandidate.Completion.teamAt X H rr claim pass u (input.layout u) (input.arena u) (input.protectedWords u)
  · intro i z v hv
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact readerAtCompletedCandidate reader (input.layout 0) (input.arena 0) W X H rr claim pass input.parameters
      input.gadgets input.teams i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term
      (input.protectedWords 0) input.leadPacket (totals i z v hv)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCanonicalSameRows
section
/-! # Reindexing the canonical reports of the addressed unchecked candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator
open DiagonalTallyCellReports

variable {T w n : ℕ} {l l' : Fin T → ReportLayout}
    {xs : ∀ u,List (AssignedCell (l u))} {ys : ∀ u,List (AssignedCell (l' u))}

/-- The actual roster equality identifies the unchecked candidate's finite
report vector with the physical vector of the received directory. -/
def reportsOfSameRows (layout : l=l') (cells : HEq xs ys) : NativeReports xs ≃ NativeReports ys := by
  subst l'
  obtain rfl := eq_of_heq cells
  exact Equiv.refl _

/-- In the original directory the dependent report transport acts as the
identity for any witnesses of its row and chart equalities. -/
theorem reportsOfSameRows_self (layout : l=l) (cells : HEq xs xs) (r : NativeReports xs) :
    reportsOfSameRows layout cells r=r := rfl

/-- Transporting the canonical report on a fixed roster gives the same
canonical report obtained from the corresponding per-cell passing guards. -/
theorem canonicalReports_sameRows (layout : l=l') (cells : HEq xs ys)
    (pass : ∀ u c,c ∈ xs u → c.Passing w n) :
    reportsOfSameRows layout cells (canonicalReports xs pass)=canonicalReports ys
      (passing_of_same_rows layout.symm cells.symm pass) := by
  subst l'
  obtain rfl := eq_of_heq cells
  rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoom
section
/-! # The complete selected signed-task address space on the joint diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- A single cutoff precedes the choice of the actual chart, its reader
board, every owned cell, and every terminal history. It fits the complete
signed allocation selected from the physical seed and public geometry.
The input ceiling on the preceding geometry is its allocated high-water
address, as supplied by the selected cover workspace theorem. -/
theorem JointSchedule.eventually_signed_physical_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (next profile program outputs codeWidth : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile program outputs codeWidth W
        base≤2*r*n →
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,parameters⟩ := parameters_polynomial cube.pred cube.b cube.h cube.copies cube.width
  refine ⟨C,power,?_⟩
  filter_upwards [b.eventually_signed_source_sizes cube,b.eventually_reader_physical_room (aux:=aux) (q:=q) f hf c k,
    eventually_signed_word cube.pred cube.b cube.h cube.copies cube.width C power E,eventually_ge_atTop 1]
    with n primitive readers word hn
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed dir next profile
    program outputs codeWidth base baseFits p arena id geo size ord common chart prime alg reader charge
    par expBits labels query guesses params task envelope
  have hr := stretch_one b.ρ n
  have data := primitive dir next profile program outputs codeWidth baseFits
  have board := (readers l eqn chart reader charge).1
  have markedRoom := mark_room_of_seed s hn hr seed
  have nz : n+1≤r*n+1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hr) 1
  obtain ⟨cubeFit,allFit⟩ := parameters n (r*n+1) p (Nat.succ_pos _) nz data.1 id geo bundles marked par
    expBits labels W (headerFactor*logWidth r n) body query guesses reader.gates data.2 markedRoom
    board.powerSlots board.parameters board.gadgets board.word board.queryBits board.choiceBits board.gates
  have fitted := word r hr p task W query guesses reader.gates cubeFit rfl allFit
  have wordSize : W=logWidth r n^(E+2) := (b.sizes hn).2.2.1
  exact ⟨cubeFit,allFit,fitted.trans_eq (congrArg (fun k : ℕ => 2^k) wordSize.symm)⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPhysicalRoomStartup
section
/-! # Fitting the signed arena from the actual startup fields and geometry packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena BorderVNP.Cube
open TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ}

/-- The real length-only startup, physical processor slots, and public
geometry packet bound give the signed allocation directly. The final
address bound and the common scalar ceiling precede every chart and
terminal execution. -/
theorem JointSchedule.eventually_signed_from_startup {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let W := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let bundles := (epochCopies S)^T*V
      let axes := Fintype.card (Epoch.Cube D)
      let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
      let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
      let lim := f (adviceScale b.σ b.ρ n)
      let pin := lim+6
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ (dir : Directory.Layout) (len copied slots profile program outputs codeWidth : ℕ),
        (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) → copied ≤ r → 0<slots → r*literal s.α n ≤ slots →
        slots ≤ r*n → dir.teams=R → dir.processors=r → dir.entries=bundles → dir.fields≤2 →
        dir.block=blockWidth slots V → dir.literal=literal s.α n → 1≤codeWidth →
        GeometryAdviceRate.packetWords program profile outputs codeWidth*W ≤ r*width n (95/100:ℝ) →
        let initial : StartupArena := ⟨R,r,literal s.α n,b.physical.link n,len,copied⟩
        let base := GeometryAdvice.Allocation.stop (initial.next+7*dir.candidates) profile program outputs codeWidth W
        let p := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := p.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ (id : TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ) (geometry : GeometryDirectories)
          {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
          {common : CommonField G aux q l size ord} (chart : AdvisedBranch common)
          [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
          (reader : ChosenReader chart R r W W W pin),
          reader.charge≤c*(lim+1)^k →
          let par := pairedTableParameters (l+1) size
          let expBits := Nat.clog 2 (r*(2*l+1)+1)
          let labels := Fintype.card (G.Entry ⊕ ι)
          let query := Fintype.card (Board.Physical par pin W (G.Entry ⊕ ι))
          let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
          let params := physicalParameters arena geometry n bundles marked par expBits labels W
            (headerFactor*logWidth r n) body
          let task : SignedTaskArena.Layout := ⟨arena,id,params⟩
          let envelope := C*(r*n+1)^power
          p.Le envelope ∧ task.ScalarRoom W query guesses reader.gates envelope ∧
            task.endAddress W query guesses reader.gates < 2^W := by
  obtain ⟨C,power,physical⟩ := b.eventually_signed_physical_room (aux:=aux) (q:=q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [physical,b.eventually_cube_startup_workspace cube] with n selected workspace
  intro l eqn r R W X symbols start V T cells cables bundles axes marked body lim pin seed
    dir len copied slots profile program outputs codeWidth lenFit copiedFit positive enough slotBound
    teams processors entries fields block literals widthFit packet initial base p arena id dirs size ord
    common chart prime alg reader charge
  have ready := workspace dir len copied slots profile program outputs codeWidth lenFit copiedFit positive
    enough slotBound teams processors entries fields block literals widthFit packet
  exact selected l eqn seed dir initial.next profile program outputs codeWidth ready.2.1 id dirs chart reader charge

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
section
/-! # The signed task on the frozen geometry and the chosen reader's actual banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- Allocate the exact label sorter and cells above the reserved public gate
table, and lay out the signed task using the fixed paid/cube scalar numbering.
Only the table ceiling and dimensions enter. All pin and history values may
be supplied after this layout has been computed. -/
noncomputable def JointSchedule.frozenSignedTask (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) : SignedTaskArena.Layout :=
  let r := stretch b.ρ n
  let R := b.physical.teamsPred n+1
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let T := epochs s.τ n
  let V := CoverScale.sites (Epoch.Cube D) start
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
  let cables := (boundary S start T).edges+4*(R*V)
  let bundles := (epochCopies S)^T*V
  let axes := Fintype.card (Epoch.Cube D)
  let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
  let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
  let base := Allocation.stop (initial.next+7*dir.candidates) profile ceiling outputs field w
  let traffic := R*exterior ((s.τ:ℝ)/5) r n
  let sizes := selectedSizes base (alphabet s.α n) traffic cells cables dir.candidates R r n profile
  let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
  let par := pairedTableParameters (l+1) size
  let expBits := Nat.clog 2 (r*(2*l+1)+1)
  let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  ⟨arena,cube.cubeID G,physicalParameters arena dirs n bundles marked par expBits scalars w
    (headerFactor*logWidth r n) body⟩

/-- The counts, opaque-record envelope and two sort banks installed in the
signed report stage are computed from this same frozen schedule. The list of
cube scalar indices keeps the paid and cube entries in disjoint positions. -/
theorem JointSchedule.frozenSignedTask_reports (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let r := stretch b.ρ n
    let R := b.physical.teamsPred n+1
    let W := b.physical.word n
    let start := CoverScale.initialDepth (Epoch.Cube D) r n
    let T := epochs s.τ n
    let V := CoverScale.sites (Epoch.Cube D) start
    let bundles := (epochCopies S)^T*V
    let axes := Fintype.card (Epoch.Cube D)
    let marked := DeckGrid.seedSiteCapacity n r axes (start-1)
    let body := BottomGridBank.bodyBudget (DeckGrid.seedBoxCapacity n r axes (start-1) (Fintype.card (DeckGrid.Direction axes)))
    let par := pairedTableParameters (l+1) size
    let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    task.id = cube.cubeID G ∧ task.p.parameters = par ∧ task.dim = par+scalars ∧
    task.p.report = reportBounds task.cube bundles marked par (Nat.clog 2 (r*(2*l+1)+1)) scalars W ∧
    task.p.report.uses = R*(par*Nat.clog 2 (r*(2*l+1)+1)) ∧ task.p.report.countWidth = W ∧
    task.p.siteWidth = headerFactor*logWidth r n ∧ task.p.bodyCap = body ∧
    task.p.sorted = dirs.sorted ∧ task.p.padded = dirs.padded ∧ task.p.stops = dirs.stops ∧
    task.p.bundlePayload = dirs.bundlePayload ∧ task.p.bundleInverse = dirs.bundleInverse :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {ι : Type} [Fintype ι] {aux : ι → F} {q l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField G aux q l size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin : ℕ} (reader : ChosenReader chart (R+1) r w w w pin)

local notation "queryWords" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size) pin w (G.Entry ⊕ ι))
local notation "guessWords" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

omit [NeZero D] in
/-- The physical reader packet has precisely the literal width, header, and
copy count used to reserve the frozen task. The scalar addresses placed
inside that packet play no role in its length. -/
theorem ChosenReader.frozenTask_startupArena {physical : UniversalMachine.Program} {pc n ec : ℕ} {α ξ : ℝ}
    (geo : FieldProcessor.Scale physical pc 64 32 α ξ r n R w ec) (link header : ℕ) :
    reader.startupArenaWith (n:=n) (reg:=64) physical (FieldProcessor.freeWidth physical α 32 64 r w n)
      link header = (⟨R+1,r,literal α n,link,header,reader.packetBitCount⟩ : StartupArena) := by
  unfold ChosenReader.startupArenaWith
  rw [geo.literalSize]

/-- The reader's valuation, six-word gate program, and serialized totals share
the actual task's memory. Its extended frame names this team and uses the full
hardware word for each subtotal in the common header. -/
noncomputable def ChosenReader.frozenTaskPlacement (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) : ReaderPlacement w :=
  task.readerPlacement initial queryWords guessWords reader.gates
    (rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap)
    team.val w old

omit [NeZero D] in
/-- Actual startup addresses and report-extension words before any geometry
overlay. The third signed-frame argument is the bit width of a subtotal. -/
theorem ChosenReader.frozenTaskPlacement_fields (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) :
    let place := reader.frozenTaskPlacement task initial team old
    place.valuation = task.valuation w ∧ place.entry = task.entry w queryWords guessWords reader.gates ∧
    place.totals = task.tallyBits ∧ place.row = initial.ibase ∧ place.column = initial.hbase ∧
    place.extension = task.extension
      (rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap)
      team.val w old := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩



omit [NeZero D] in
/-- The extended frame assigns words 33, 34, 36, 38, 39, 40 and 95 to the
dimension, local accumulator, raw claims, team count, team ordinal, subtotal
width and parameter count. -/
theorem ChosenReader.frozenTaskPlacement_reportWords (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) :
    let x := (reader.frozenTaskPlacement task initial team old).extension
    let raw := rawAddress initial task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    x 2 = TeamTapeInputEmit.word w task.dim ∧ x 3 = TeamTapeInputEmit.word w task.after.localBase ∧
    x 5 = TeamTapeInputEmit.word w raw ∧ x 7 = TeamTapeInputEmit.word w task.cube.teams ∧
    x 8 = TeamTapeInputEmit.word w team.val ∧ x 9 = TeamTapeInputEmit.word w w ∧
    x 64 = TeamTapeInputEmit.word w task.p.parameters := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [NeZero D] in
/-- The actual geometry and cube-header overlays preserve the signed count
and report operands in the final packet, including the physical team ordinal
and the width of its subtotal words. -/
theorem ChosenReader.frozenTaskPlacement_jointWords (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w) (fresh gates outputs field off stripe : ℕ) :
    let base := (reader.frozenTaskPlacement task initial team old).extension
    let a := task.cube.header
    let x := CubeHeaderInstall.jointFields base fresh a.profile gates outputs field off stripe
      a.d task.cube.n a.blocks task.cube.b task.cube.h task.cube.s
    let raw := rawAddress initial a.profile task.cube.n a.d a.cap
    x 2 = TeamTapeInputEmit.word w task.dim ∧ x 3 = TeamTapeInputEmit.word w task.after.localBase ∧
    x 5 = TeamTapeInputEmit.word w raw ∧ x 7 = TeamTapeInputEmit.word w task.cube.teams ∧
    x 8 = TeamTapeInputEmit.word w team.val ∧ x 9 = TeamTapeInputEmit.word w w ∧
    x 64 = TeamTapeInputEmit.word w task.p.parameters :=
  reader.frozenTaskPlacement_reportWords task initial team old

omit [NeZero D] in
/-- The physical addresses used by the signed reference packet are word
addresses of the admitted task, before any pin contents are known. -/
theorem ChosenReader.frozenTaskPlacement_fits (task : SignedTaskArena.Layout) (initial : StartupArena)
    (team : Fin (R+1)) (old : Fin 81 → Word w)
    (endFit : task.endAddress w queryWords guessWords reader.gates < 2^w) :
    let place := reader.frozenTaskPlacement task initial team old
    place.valuation < 2^w ∧ place.entry < 2^w ∧ place.totals < 2^w := by
  change task.valuation w < _ ∧ task.entry w queryWords guessWords reader.gates < _ ∧ task.tallyBits < _
  unfold SignedTaskArena.Layout.endAddress SignedTaskArena.Layout.entry DiagonalResidueRAM.gateBase
    SignedTaskArena.Layout.valuation at *
  omega

/-- A bound on the number of output fields suffices to reserve the signed
task after the length-only gate ceiling, even if later instructions refer
to addresses inside that task. No emitter or accepted history is involved. -/
theorem JointSchedule.eventually_frozen_ceiling_ticks (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let reserve := SeedPlan.profileReserve r n
      ∀ outputs field : ℕ, 1≤field → reserve+outputs*field ≤ geometryGateBudget U degree r n →
        GeometryAdviceRate.ticks (geometryGateCeiling U degree r n) reserve outputs field (b.physical.word n)+
          GeometryAdviceRate.packetWords (geometryGateCeiling U degree r n) reserve outputs field*b.physical.word n ≤
          r*width n (95/100:ℝ) := by
  filter_upwards [b.eventually_numeric_geometry_charge degree power (2*((U:ℝ)+8)) (by positivity)] with n clock
  intro r reserve outputs field fieldPos fit
  let g := geometryGateBudget U degree r n
  let mass := ((U:ℝ)+8)*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree
  have floor : (g:ℝ) ≤ mass := Nat.floor_le (by positivity)
  have small : (g+reserve+outputs*field:ℕ) ≤ g+g := by omega
  have counted : ((g+reserve+outputs*field:ℕ):ℝ) ≤ (2*((U:ℝ)+8))*r*(n:ℝ)^(92/100:ℝ)*(logWidth r n:ℝ)^degree := by
    calc
      _ ≤ (g:ℝ)+g := by exact_mod_cast small
      _ ≤ mass+mass := add_le_add floor floor
      _ = _ := by dsimp only [mass]; ring
  exact (clock fieldPos (show geometryGateCeiling U degree r n≤4*g by rfl) counted).2

/-- The serialized packet of the reserved gate table fits at the same lengths. -/
theorem JointSchedule.eventually_frozen_ceiling_packet (U degree : ℕ) (power : degree+(E+2) ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let reserve := SeedPlan.profileReserve r n
      ∀ outputs field : ℕ, 1≤field → reserve+outputs*field ≤ geometryGateBudget U degree r n →
        GeometryAdviceRate.packetWords (geometryGateCeiling U degree r n) reserve outputs field*b.physical.word n ≤
          r*width n (95/100:ℝ) := by
  filter_upwards [b.eventually_frozen_ceiling_ticks cube U degree power] with n room
  intro r reserve outputs field pos fit
  exact (Nat.le_add_left _ _).trans (room outputs field pos fit)

/-- The selected positive header fits this fixed task. Its aligned raw claims
end at the first input pin. Every tally digit and reader address is below the
native cutoff, with the threshold uniform over all admitted readers. -/
theorem JointSchedule.eventually_frozen_signed_task (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∃ C power : ℕ, ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc ceiling outputs field : ℕ) (dirs : GeometryDirectories), 1≤field →
          GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) →
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          let raw := rawAddress initial reserve cube.pred symbols cap
          task.ScalarRoom W query guesses reader.gates (C*(r*n+1)^power) ∧
            task.endAddress W query guesses reader.gates < 2^W ∧
            initial.next ≤ task.cube.header.header ∧ raw+(R+1)*(par+scalars)*W = initial.ibase ∧
            initial.frame+30 < 2^W ∧ initial.ibase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.hbase+(par+2)*(lim+6) ≤ task.tallyBits ∧
            initial.dense+(6+3*reader.gates+query)*W ≤ task.tallyBits := by
  obtain ⟨C,power,room⟩ := b.eventually_signed_from_startup (aux := φ ∘ cube.table) (q := q) cube f hf c k headerFactor
  refine ⟨C,power,?_⟩
  filter_upwards [room,b.eventually_common_route_header (aux := φ ∘ cube.table) (q := q) cube f hf c k,
    b.physical.eventually_nativePackets (G := G) (aux := φ ∘ cube.table) (q := q) f hf c k 1,
    eventually_ge_atTop 1] with n before header packets hn
  intro l eqn r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _ reader cost
    par scalars len initial query guesses desc ceiling outputs field dirs fieldPos packetLimit dir task raw
  let sample := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := packets chart reader cost 0 0 0 0 0 (fun _ => 0)
  change 1*(sample.bits.length+_+_+1+_) < r at budget
  let dummy : ReaderPlacement W := ⟨0,0,0,0,0,0,0,0,fun _ => 0⟩
  have counted : sample.bits.length = reader.packetBitCount := reader.packetAt_length dummy
  have copied : reader.packetBitCount ≤ r := by omega
  have hr := stretch_one b.ρ n
  have α : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litLe : lit ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 1-(s.α:ℝ)/3 ≤ 1 by linarith))
  have litPos : 1 ≤ lit := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ))
      (show 0 ≤ 1-(s.α:ℝ)/3 by linarith [s.alpha_small]))
  have charged := before l eqn seed dir len reader.packetBitCount (r*n) reserve ceiling outputs field
    (header.2 chart reader cost).2.1 copied (Nat.mul_pos hr hn) (Nat.mul_le_mul_left r litLe) le_rfl
    rfl rfl rfl (le_refl 2) rfl rfl fieldPos packetLimit (cube.cubeID G) dirs chart reader cost
  have valid : task.endAddress W query guesses reader.gates < 2^W := charged.2.2
  have layout : initial.next ≤ task.cube.header.header := by
    change initial.next ≤ Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field W
    unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp
    omega
  have countedWidth : reader.packetBitCount = W*(6+3*reader.gates+query+81)+(par+2)*(lim+6) := rfl
  have pins : (par+2)*(lim+6) ≤ initial.count := by
    change _ ≤ r*lit
    exact ((Nat.le_add_left _ _).trans (countedWidth ▸ copied)).trans (Nat.le_mul_of_pos_right _ litPos)
  have entryBits : (6+3*reader.gates+query)*W ≤ initial.copied := by
    change _ ≤ reader.packetBitCount
    rw [countedWidth,Nat.mul_comm (6+3*reader.gates+query)]
    exact (Nat.mul_le_mul_left W (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  have addr := (rawAddress_room task initial (reserve:=reserve) (axes:=cube.pred) (groups:=symbols)
    (cap:=cap) (width:=W) rfl).2.1
  exact ⟨charged.2.1,valid,layout,addr,task.reader_room initial layout pins entryBits valid⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedScalarNumbers
section
/-! # Exact scalar numbers in the selected signed task's physical report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule TeamScales
open TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.SignedTaskArena _root_.OAI.Computability.BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} (G : PaidIdentity F D m)
    (cube : FixedCube K)
local notation "entries" => TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (G.Entry ⊕ entries)

/-- Even when the paid-entry dictionary is empty, the chosen cube has a real
selector and a zero wire label in each basis, hence a real scalar coordinate. -/
theorem FixedCube.scalarDictionary_positive : 0 < gadgets := by
  let selector : Selector cube.pred cube.copies cube.h := (⟨0,cube.copies_pos⟩,fun _ => default)
  let vertex : Vertex (cube.pred+1) := default
  let scalar : entries := ⟨selector,vertex,⟨fun _ _ => 0,fun _ _ => 0⟩,⟨fun _ _ => 0,fun _ _ => 0⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨Sum.inr scalar⟩

/-- The two injections into this shared paid/cube scalar directory use the
same numbering as the emitted task, including its highest legal coordinate. -/
theorem FixedCube.scalarNumber_le_last (z : G.Entry ⊕ entries) : cube.scalarNumber G z ≤ gadgets-1 :=
  Nat.le_pred_of_lt ((Fintype.equivFin _ z).isLt)

variable [NeZero D] {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- The actual frozen task, for every candidate and all packet allocations, has
a fixed positive report-gadget arity. Its largest legal identifier has constant
bit width on the joint schedule (polynomial logarithmic exponent zero). -/
theorem JointSchedule.frozenSignedTask_scalarNumbers (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (n l size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    let breadth := (gadgets-1).size+1
    task.p.report.gadgets=gadgets ∧ 0 < task.p.report.gadgets ∧
      (∀ z : G.Entry, cube.scalarNumber G (.inl z) ≤ task.p.report.gadgets-1) ∧
      (∀ i : entries, cube.cubeID G i ≤ task.p.report.gadgets-1) ∧
      (task.p.report.gadgets-1).size+1 ≤ breadth*(logWidth (stretch b.ρ n) n+1)^0 := by
  exact ⟨rfl,cube.scalarDictionary_positive G,fun z => cube.scalarNumber_le_last G (.inl z),
    fun i => cube.scalarNumber_le_last G (.inr i),by simp only [pow_zero,Nat.mul_one]; rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedFrozenTask
section
/-! # The scheduled and deployed signed evaluator have the same task layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {paid : PaidIdentity F D m}
    {schedule : SiteSchedule paid} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {scales : EpochScales schedule (cube.pred+1) extra} (b : JointSchedule.{0} scales (E+1) dlog Q A B j)

/-- At the selected batch size, depth and epoch count, the length-only task
is the physical layout above the reserved geometry table. Its marked sites
and description size come from the actual initial seed. Its two scalar blocks
are the paid entries followed by the cube entries. -/
theorem JointSchedule.frozenSignedTask_eq_selected {k r R rw d T cells : ℕ} {α ξ : ℝ}
    (size headerFactor : ℕ) (initial : StartupArena) (dir : Directory.Layout)
    (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (batch : r = stretch b.ρ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (wordSize : rw = b.physical.word (k+1)) (depthEq : d+1 = CoverScale.initialDepth (Epoch.Cube D) r (k+1))
    (time : T = epochs scales.τ (k+1)) (alpha : α = (scales.α : ℝ)) (rate : ξ = (scales.τ : ℝ)/5)
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth schedule (d+1) T+1)) ≃ Fin cells) :
    b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs =
      let V := CoverScale.sites (Epoch.Cube D) (d+1)
      let axes := Fintype.card (Epoch.Cube D)
      let arenaBase := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field rw
      let cubeArena := (CubeArena.selectedSizes arenaBase (_root_.OAI.Computability.BorderVNP.Cube.alphabet α (k+1))
          ((R+1)*exterior ξ r (k+1)) cells ((boundary schedule (d+1) T).edges+4*((R+1)*V))
          dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
      let parameters := physicalParameters cubeArena dirs (k+1) ((EnrichedOuter.fan schedule)^T*V)
          (DeckGrid.seedSiteCapacity (k+1) r axes d) (pairedTableParameters (k+1) size) (Nat.clog 2 (r*(2*k+1)+1))
          (Fintype.card (paid.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)) rw
          (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget
            (DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))))
      SignedTaskArena.Layout.mk cubeArena (cube.cubeID paid) parameters := by
  have count : CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth schedule (d+1) T) = cells := by
    simpa only [CoverScale.sites,Fintype.card_fin] using Fintype.card_congr number
  subst r R rw T α ξ cells
  dsimp only [JointSchedule.frozenSignedTask]
  rw [←depthEq]
  rfl

/-- The gap before the opaque private descriptions has the same quadratic
length on the scheduled signed task as on the deployed one. -/
theorem JointSchedule.frozenSignedTask_privateGap (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    (b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs).p.privateGap = n^2 := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSourceParameters
section
/-! # Scalar and directory parameters of the original selected source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- The five geometry directories that were serialized into the physical
signed-task parameters. -/
def Parameters.sourceDirectories (p : Parameters) : GeometryDirectories :=
  ⟨p.sorted,p.padded,p.stops,p.bundlePayload,p.bundleInverse⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- Recovering the directory and counts from the deployed layout yields
the very physical parameters used by the canonical report source. -/
theorem JointSchedule.frozenSignedTask_sourceParameters (l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let sa := b.frozenSignedTask cube (l+1) l size headerFactor initial dir profile ceiling outputs field dirs
    physicalParameters sa.cube sa.p.sourceDirectories (l+1) sa.p.report.bundles sa.p.report.marked
      (pairedTableParameters (l+1) size) (Nat.clog 2 (stretch b.ρ (l+1)*(2*l+1)+1))
      (Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.word (l+1)) sa.p.siteWidth sa.p.bodyCap = sa.p := rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenReportArena
section
/-! # Identifying the issued signed report arena with the frozen task's cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Cover Crossing Epoch PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Packing RoutingISA TeamScales _root_.OAI.Computability.BorderVNP.Cube GeometryAdvice TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m} {S : SiteSchedule G}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The finite numbering of the attained geometry and the frozen physical
lengths define the same routed packet, vertex and receiving-cell banks. -/
theorem JointSchedule.frozenSignedTask_reportCube (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    (b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs).cube =
      (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

/-- The complete signed task also agrees. Both forms use the very same
finite scalar numbering and length-only report reservation. -/
theorem JointSchedule.frozenSignedTask_reportLayout (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    let frozen := b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs
    let reported := (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
    frozen=⟨reported,cube.cubeID G,frozen.p⟩ := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedDeployment
section
/-! # One installed signed site table for all exterior assignments and pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

/-- Word zero of the previous extended header carries the exterior traffic limit
that each team's integral scheduling guard actually tests. -/
def signedBudgetWords (w X : ℕ) (j : Fin 81) : Word w :=
  if j=0 then TeamTapeInputEmit.word w X else 0

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

/-- Install the actual original verifier, reserved gate table and seven-word demand stream.
The task's own scalar, valuation and result banks determine every reader address.
One copy of this site table serves every pin and every public profile at this length. -/
noncomputable def ChosenReader.deployedFrozenSites : SiteData R r 64 32 rw a :=
  reader.frozenSignedData physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap

/-- A different per-history route layout with the same fixed broadcast length gives
the same deployed site table, ordinary operands, reference positions and program. -/
theorem ChosenReader.deployedFrozenSites_header (later : Routing.WireLayout (R+1) r link) (same : L.header=later.header) :
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget =
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor later t task exteriorBudget := by
  unfold ChosenReader.deployedFrozenSites
  cases L
  cases later
  cases same
  rfl

/-- With all three real overlays the transmitted extended frame is the signed
routing publisher's own full array, including the descriptor, count and cube fields. -/
theorem ChosenReader.deployedFrozenSites_fields (u : Fin (R+1)) :
    let off := (A₀).literal/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell =
      signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
        fresh reserve (Table.size t) o field off ell := by
  intro off ell raw
  exact signed_geometry_packet task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
    fresh reserve (Table.size t) o field off ell

/-- The scheduling guard reads the chosen limit through both the signed and
routing overlays. The processor can represent the entire exterior budget. -/
theorem signedBudgetWords_routed {w : ℕ} (task : SignedTaskArena.Layout) (directory : Directory.Layout)
    (raw team subtotal src cables cells X : ℕ) (fit : X<2^w) :
    (routingExtension (task.extension raw team subtotal (signedBudgetWords w X)) directory src cables cells 0).val = X := by
  change X % 2^w % 2^w = X
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenBootMeter
section
/-! # The signed processor's actual startup cost before selecting any site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical

variable {Q Γ : Type} [Fintype Q] {μ g r n R w ec pins : ℕ} {α ξ : ℝ}
    {eval : Code} {lib : Fin 8 → Macro Q Γ μ g} {mark : Fin 8 → Γ}
local notation "prog" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine prog lib mark
local notation "width₀" => freeWidth physical α 32 64 r w n
local notation "ell" => link ξ (R+1) n
variable {geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1)
    64 32 α ξ r n R w ec} {header copied : ℕ} {pack : Fin (R+1) → ReferencePacket w pins}

/-- The timed initialization bound also applies after replacing the literal
advice, since neither physical frame size counts the contents of its bits. -/
theorem AllocatedPacketReady.installedTicks (ready : AllocatedPacketReady eval lib mark geo header copied pack)
    (site : SiteData R r 64 32 w width₀) (u : Fin (R+1)) :
    let ad := (programArena physical R r w n width₀ ell header copied).unitAddresses
      (adviceOffsetWith physical r 32 64 w n) (pack u)
    let wire := wiringWith physical prog site pins ell n ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n := by
  intro ad wire
  let patched := wiringWith physical prog (site.withPacket pack) pins ell n ec geo.fits
  have cost : packetUnitBudget ad.advice.count w (patched.transferFrame u ad.header ad.dst)
      (patched.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n :=
    (ready site (fun _ _ => 0) u).2
  have len : patched.program.length=wire.program.length := rfl
  simpa only [Wiring.transferFrame,Wiring.pinLayout,len] using cost

end TeamContraction.ProcessorSlots

namespace Diagonal

open Crossing Branch PackedHistoryCircuit.Normalized VPVNP BurstRAM
open TeamContraction TeamContraction.ProcessorSlots TeamSite TeamScales Filter
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open FieldProcessor (Scale freeWidth)
open scoped Classical

section Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q k size : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin ec : ℕ} {α ξ : ℝ} (cube : FixedCube K)
    (reader : ChosenReader chart (R+1) r w w w pin)

local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram G
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID G)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID G)).program
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)
local notation3 (prettyPrint := false) "a" => freeWidth physical α 32 64 r w (k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) size+2)*pin

variable (geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
    64 32 α ξ r (k+1) R w ec) (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a ell L.header
local notation3 (prettyPrint := false) "base" => adviceOffsetWith physical r 32 64 w (k+1)

/-- The measured gather, common-header copy and native pin startup on each
site at this length. The operand placement and literal table may vary
after the absolute simulation cutoff has been chosen. -/
def ChosenReader.FrozenBootMeter : Prop :=
  ∀ (valuation entry total : Fin (R+1) → ℕ) (ext : Fin (R+1) → Fin 81 → Word w)
    (site : SiteData R r 64 32 w a) (u : Fin (R+1)),
    let packet := reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (total u) (ext u))
    let ad := (arena).unitAddresses base packet
    let wire := wiringWith physical P site pins ell (k+1) ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r (k+1)

end Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- The deadline is met simultaneously for the installed signed program on
the stretched sequence. The choice of scale precedes every field chart,
charged reader, site literal and operand bank. -/
theorem JointSchedule.eventually_frozen_boot_meter (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c power : ℕ) :
    ∀ᶠ k : ℕ in atTop, let n := k+1
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let ec := Wires.sortExponent (block ξ n)
      let T := f (adviceScale b.σ b.ρ n)
      ∃ geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
        64 32 s.α ξ r n R w ec,
      ∀ {size : ℕ} {ord : Fin n × Bool ≃ Fin (2*n)}
        {common : CommonField G (φ ∘ cube.table) q k size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r w w w (T+6)), reader.charge ≤ c*(T+1)^power →
        ∀ L : Routing.WireLayout (R+1) r (link ξ (R+1) n), 0<L.header → reader.FrozenBootMeter cube geo L := by
  filter_upwards [b.eventually_fixed_signed_sites G cube φ q f hf c power] with k offered
  intro n r R w ξ ec T
  obtain ⟨geo,checks⟩ := offered
  refine ⟨geo,?_⟩
  intro size ord common chart prime alg reader small L positive valuation entry total ext site u
  have sameLink : b.physical.link n = link ξ (R+1) n := by
    dsimp only [R,ξ]
    rw [(b.sizes (Nat.succ_pos k)).1]
    rfl
  let L' : Routing.WireLayout (R+1) r (b.physical.link n) :=
    ⟨L.three,L.width,L.header,fun e => by rw [sameLink]; exact L.fits e⟩
  have ready := (checks chart reader small L' positive valuation entry total ext).2.1
  exact ready.installedTicks site u

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0139
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedOriginalPacket
section
/-! # The actual signed verifier body at its receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the meaningful header and body bytes of the original verifier at the numeric
address in its emitted descriptor. This is a statement on the delivered
team history, prior to any private call or passing test. -/
theorem ChosenReader.deployedFrozenSites_originalBody (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  intro bit meaningful
  have actual := receipt bit
  rw [siteSlot,body,headerWidth,bodyWidth] at actual
  have bound : (CellSparse.Packet.Source.boxBody (factors j)).length ≤ bodyCap :=
    W.seedBody_room pos (ParseTable.signedLiteralCode ord) sites edges ports _ _ _
  simp only [CellSparse.Packet.Source.siteData,List.length_append,List.length_ofFn] at meaningful
  simpa only [CellSparse.Packet.Source.siteWithTally,ite_eq_left (by omega : bit.val<H₀+bodyCap)] using actual

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedOriginalMarked
section
/-! # The complete original report at its routed and published addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles H₀
local notation3 (prettyPrint := false) "routeSlot[" pp "," j "]" =>
  task.cube.cellBank+(pp j).1*task.cube.cellStride+(pp j).2

/-- The chosen receiving team reads each literal bit at the address assigned by
the returned routing run. The placement can come from any completed route. -/
theorem ChosenReader.deployedFrozenSites_receivedBits (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (bit : Fin desc) :
    readings (runs (owner (pp j).1)).history.val.2.2 (routeSlot[pp,j]+bit.val) =
      (strings j bit).toNat := by
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry
    (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
  let base := (ordinary).withOperands (reader.siteOperandsWith physical P ordinary place fit L.header)
  let packets := fun u : Fin (R+1) => reader.packetAt (place u)
  let geometryBits := fun _ : Fin (R+1) => GeometryAdvice.serialized
    (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t
      (fun i => (A₀).broadcastBase+1+Fin.val i))
  have heard := joint_private_received_with physical P base dir packets (signedBootStripe first) st
    (fun _ => []) geometryBits strings fit pin wire L pp lp owner task.cube.cellBank task.cube.cellStride
    runs ib hb sb delivery room rfl tailPos short totalPositions j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

local notation3 (prettyPrint := false) "template" => tapeTemplate (R:=R) (r:=r) (link:=link)
  (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
local notation3 (prettyPrint := false) "channels" => (groupedGridRows template axes d gridOrder pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- The returned private bytes are exactly the staged grid verifier with its
actual ordered tally positions, including the padding and the full suffix. -/
theorem ChosenReader.deployedFrozenSites_routedMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (boxBase copyCount : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle pos (ParseTable.signedLiteralCode ord) sites edges ports channels groups
      (gridOrder (finProdFinEquiv.symm j).2) (routeSlot[pp,j]) boxBase copyCount bank).delivered
        layout desc (readings (runs (owner (pp j).1)).history.val.2.2) := by
  intro bit
  rw [headerWidth, bodyWidth]
  exact reader.deployedFrozenSites_receivedBits physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget pin wire pp lp owner runs ib hb sb delivery room tailPos short
    totalPositions j bit


variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the entire marked packet at the signed pointer emitted for its host. The
meaningful verifier body is available on the same physical history. -/
theorem ChosenReader.deployedFrozenSites_originalMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout desc (readings (runs (owner (cell (host j)).val)).history.val.2.2) ∧
      CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  exact ⟨receipt, reader.deployedFrozenSites_originalBody physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget N cell state sid edgeID portID F x boxes idRow host live digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room
    tailPos short totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalDeployedFrozenColumns
section
/-! # Reference, accepting and rejected columns on the deployed signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open RoutingISA.Transmission DiagonalResidueRAM ResidueEntryInput ResidueRates
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (task : SignedTaskArena.Layout)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "reservedGap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "base₀" => StartupArena.next arena+reservedGap
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest base₀ reserve (Table.size sourceTable) o field
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "routeFields" => routingExtension (signedBudgetWords rw (exterior ξ r (k+1)))
  dir origin₀ task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "selectedPlace" u => reader.frozenTaskPlacement task arena u routeFields
local notation3 (prettyPrint := false) "pinnedFields" u => CubeHeaderInstall.pinFields (selectedPlace u).extension
  (Allocation.stop base₀ reserve (Table.size sourceTable) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "offset₀" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeLen" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "fields₀" u => Allocation.fields (pinnedFields u) base₀ reserve sourceTable.size o field offset₀ stripeLen
local notation3 (prettyPrint := false) "packets₀" => fun u : Fin (R+1) => reader.packetAt (ReaderPlacement.inArena arena
  (selectedPlace u).valuation (selectedPlace u).entry (selectedPlace u).totals (fields₀ u))
local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData P lib marker geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- Every column of the fixed deployed tape uses the reference reader and the
specified traffic budget, even when the exterior supplies a malformed header. -/
theorem ChosenReader.deployedFrozenColumns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets₀)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets₀)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets₀) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets₀ u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets₀ u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.frozenTask_columns cube geo W pos sites edges ports copies bundles headerFactor
    (fun u => (selectedPlace u).valuation) (fun u => (selectedPlace u).entry) (fun u => (selectedPlace u).totals)
    (fun u => pinnedFields u) L sourceTable (signedBootStripe (freeStartWith physical r 32 64 rw (k+1)))
    (fun _ => []) reservedGap task origin₀ queryCount guessCount reader.gates mode ok bad

/-- The budget for all charts at the chosen length applies to the real
installed literal, including its complete gate stripe and the team-specific
reserved scalar and reader locations. -/
theorem ChosenReader.deployedFrozenMeter (meter : reader.FrozenBootMeter cube geo L) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    ∀ u, let ad := (arena).unitAddresses adOff (packets₀ u)
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro T wire u
  exact meter (fun v => (selectedPlace v).valuation) (fun v => (selectedPlace v).entry)
    (fun v => (selectedPlace v).totals) (fun v => fields₀ v) T u

section SelectedTask

variable [NeZero D] {schedule : Normalized.SiteSchedule paid} {extra E degree Q A B j : ℕ}
    {epoch : EpochScales schedule (cube.pred+1) extra} (sched : JointSchedule.{0} epoch (E+1) degree Q A B j)

/-- The same startup bound on the actual header overlay of the chosen frozen
task. This spells the installed extension in signed-profile coordinates so
the owner and reader checks use their own physical addresses. -/
theorem ChosenReader.selectedFrozenMeter (dirs : SignedTaskArena.GeometryDirectories)
    (meter : reader.FrozenBootMeter cube geo L) :
    let ar := sched.frozenSignedTask cube (k+1) k s headerFactor arena dir reserve sourceTable.size o field dirs
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable ar (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    let raw := SignedTaskArena.rawAddress arena ar.cube.header.profile ar.cube.n ar.cube.header.d ar.cube.header.cap
    let ext := fun u : Fin (R+1) => signedProfileExtension ar (signedBudgetWords rw (exterior ξ r (k+1)))
      dir origin₀ ar.cube.cables ar.cube.cells raw u.val rw base₀ reserve sourceTable.size o field offset₀ stripeLen
    ∀ u, let ref := reader.nativePacket (ar.valuation rw) (ar.entry rw queryCount guessCount reader.gates)
          (arena).ibase (arena).hbase ar.tallyBits (ext u)
      let ad := (arena).unitAddresses adOff ref
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro ar T wire raw ext u
  exact meter (fun _ => ar.valuation rw) (fun _ => ar.entry rw queryCount guessCount reader.gates)
    (fun _ => ar.tallyBits) ext T u

end SelectedTask

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceLookupWords
section
/-! # Signed table pointers on the actual reference-writer source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open BorderVNP.Cube.Physical TeamContraction DiagonalTallyPacketEmit LocalRow Transmission

variable {w R : ℕ} (task : SignedTaskArena.Layout)
    {D : Packing.Directory.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {pins : Pins.Layout}
    (H : WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) pub mac s m es t mt)
    (writer : ReturnedWriters task.cube D pp lp owner decl group pins H)

include writer

/-- Every lookup control is below the secondary arena and distinct from the
data-count word changed by the publishing writer. Its real shared input
therefore still contains the lookup controls of its actual starting memory. -/
theorem ReturnedWriters.shared_lookup {visits : ℕ}
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (initial : LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings m)) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply initial.transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  have low : (pub 0).val+j < task.cube.header.header := by omega
  have dest : (pub 0).val+j < (DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    writer.emission.demand.records ▸ low.trans_le (secondary_le_records task.cube)
  have other : (pub 0).val+j ≠ (pub 0).val+13 := by omega
  apply congrArg Fin.val
  rw [H.dataImage writer.emission.demand.ready,DataWriter.publish,Function.update_of_ne other,
    Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl dest)]
  exact writer.low _ low



/-- Decode the five lookup controls from the signed extension of the
published packet. No new run of the routing prefix is needed. -/
theorem ReturnedWriters.signed_lookup (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins pub f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy m)
    (room : task.after.packed ≤ 2^w) (primary : (pub 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) := by
  apply writer.shared_lookup task H primary
  apply (task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room).transfer
  intro j hj
  apply joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell signed j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit DiagonalTallyPacketEmit RoutingISA.LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} (task : SignedTaskArena.Layout) {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {frame : ℕ} {header : List Bool}
    {pin : Fin d → Bool} {guess : Fin (R+1) → ℕ → Bool} {dst ib hb sb : Fin (R+1) → ℕ}

variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory task.cube.n (selectorWidth task.cube.n task.cube.K task.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    {F : PreparationFrame G wire task.cube decl header pin pub mac reg mem}
    (chosen : PreparationFrame.WriterProjection G wire task.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include chosen in
/-- The table descriptor base, ID destination, reference base, width and
vertex count of a signed packet are read at the reference frame's actual
source for this exterior and this team. -/
theorem PreparationFrame.WriterProjection.sourceLookup (x : HeaderExterior wire header) (u : Fin (R+1))
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u)) (old : Fin 81 → Word w)
    (origin edges cells raw team subtotal fresh profile gates outputs bits off ell visits : ℕ)
    {f : BroadcastFrame} {copy : List Bool}
    (signed : BootPins (pub x u) f (signedProfileExtension task old D origin edges cells raw team subtotal
      fresh profile gates outputs bits off ell) copy (published x u).val.2.2)
    (room : task.after.packed ≤ 2^w) (primary : (pub x u 0).val+112 ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  rw [chosen.image]
  exact writer.signed_lookup task (W x u) old origin edges cells raw team subtotal fresh profile gates outputs
    bits off ell visits signed room primary

open ProcessorSlots CellMacro.Generator

/-- The original boot snapshot of a deployed signed packet supplies every
lookup and table-deck entry through its actual packet extension. -/
theorem JointHeader.BootHeaderState.lookupFields
    {w d : ℕ} {L : Pins.Layout} {input : Pins.ProcessorFields L} {f : BroadcastFrame}
    {adv : AdviceLayout} {ref : ReferencePacket w d} {p : Arg → Word w} {hdr : List Bool}
    {bank : Bank w} {bootMem : Memory w}
    (boot : JointHeader.BootHeaderState input f adv ref p hdr bank bootMem)
    (l : SignedTaskArena.Layout) (base : Fin 81 → Word w) (dir : Packing.Directory.Layout)
    (origin edges cells raw owner subtotal fresh reserve gates outputs width off ell : ℕ)
    (literal : ref.extension=signedProfileExtension l base dir origin edges cells raw owner subtotal
      fresh reserve gates outputs width off ell) (j : Fin 81) (hj : j.val ∈ [14,40,49,52,53,16,48,50,51]) :
    bootMem ((p 0).val+31+j.val)=l.extension raw owner subtotal base j := by
  rw [boot.extension,literal]
  exact signedProfileExtension_lookupWord l base dir origin edges cells raw owner subtotal fresh reserve gates
    outputs width off ell j hj

include chosen

set_option maxRecDepth 6500 in
set_option maxHeartbeats 950000 in
/-- At the frozen positive startup the complete signed extension is known
before any pin guess. The very pin, geometry execution, private placement and
publication keep the five lookup slots until the shared writer reads them. -/
theorem PreparationFrame.WriterProjection.sourceBootLookup (x : HeaderExterior wire header)
    (u : Fin (R+1)) (A : StartupArena)
    (writer : ReturnedWriters task.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W x u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    (head : (pub x u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (raw team subtotal visits : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      B.memory ((pub x u 0).val+31+j.val)=task.extension raw team subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : task.after.packed ≤ 2^w) (secondary : A.next ≤ task.cube.header.header) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub x u 0).val (F.source x u) := by
  have lowI : A.frame+112≤A.ibase := by
    dsimp only [StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  have lowH : A.ibase≤A.hbase := Nat.le_add_right ..
  have lowN : A.hbase≤A.next := Nat.le_add_right ..
  rw [chosen.image]
  apply writer.shared_lookup task (W x u) (by rw [head]; omega)
  apply (task.lookupPointers_at_boot visits (pub x u 0).val raw team subtotal B.memory old room).transfer
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  let i : Fin 81 := ⟨j-31,by omega⟩
  have addr : (pub x u 0).val+31+i.val = (pub x u 0).val+j := by dsimp only [i]; omega
  have lo : (pub x u 0).val+j < A.ibase := by omega
  have core : (published x u).val.2.2 ((pub x u 0).val+j)=B.memory ((pub x u 0).val+j) := by
    rw [publishedAt,directoryPublished_low (D.directory pp lp) placement outputRoom _ (by omega) (by omega),
      geometry.preserved _ (by omega),memAt,(B.outputs sub).2.2.2.2]
    apply Pins.preparedMemory_other
    · intro k _
      change _ ≠ (args u).ibase+k
      omega
    · intro k _ _
      change _ ≠ (args u).hbase+k
      omega
  apply congrArg Fin.val
  rw [core,←addr,ExtendedFrame.installed_at]
  apply stored
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  dsimp only [i]
  omega

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceBootLookup
section
/-! # Lookup of the signed packet at the ownership return of the reconstructed source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin sa.cube.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior L header → Fin (R+1) → Bank w} {out : HeaderExterior L header → Fin (R+1) → Memory w}
    {events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    (reference : PreparationFrame.WriterProjection G L sa.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include reference in
/-- At the route returned by the joint inverse, the genuine frozen boot of
this team supplies the descriptor and ID pointers for the owned deck. Its
branch and low memory are the ones used by the actual reference writer. -/
theorem PreparationFrame.sourceEquiv_boot_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (A : StartupArena)
    (emitted : ReturnedWriters sa.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W z.1 u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (boot : BootedPinStart gen G (pub z.1) hardware args pin z.1.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem z.1 u=(boot.pins sub).val.2.2)
    (head : (pub z.1 u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (claimBase who subtotal : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      boot.memory ((pub z.1 u 0).val+31+j.val)=sa.extension claimBase who subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch z.1 u).val.2.2))
    (publishedAt : (published z.1 u).val.2.2=Packing.Directory.ISA.publish (epoch z.1 u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : sa.after.packed ≤ 2^w)
    (secondary : A.next ≤ sa.cube.header.header)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have ptr := reference.sourceBootLookup sa z.1 u A emitted hardware args boot sub memAt head row col old
    claimBase who subtotal (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length stored
    geometry sourceRoom outputRoom placement publishedAt room secondary
  exact F.sourceEquiv_owned_lookup sa fixed S B agree q reports template slots f writer rows handoff groupMap u
    demand ptr room capacity width

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootLookupInputs
section
/-! # The writer and boot evidence for a recovered ownership lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

/-- The global directory and the chronological epoch, publication and writer
histories whose source projection is used by this preparation frame. -/
structure PreparationFrame.LookupPublication where
  /-- Layout of the published demand directory. -/
  directory : Packing.Directory.Layout
  /-- Placement of private entrants in the directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Placement of live entrants in the directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Processor receiving each directory entry. -/
  owner : ℕ → Fin (R+1)
  /-- Processor assigned to each shared symbol group. -/
  group : Fin sa.cube.header.d → Fin (R+1)
  /-- Base address of the reference frame. -/
  frame : ℕ
  /-- Proposed pin bits at each team. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Broadcast destination of each team. -/
  dst : Fin (R+1) → ℕ
  /-- Input-bank base of each team. -/
  ib : Fin (R+1) → ℕ
  /-- Saved-column base of each team. -/
  hb : Fin (R+1) → ℕ
  /-- Reference-bank base of each team. -/
  sb : Fin (R+1) → ℕ
  /-- Actual epoch-placement return for each exterior and team. -/
  epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)
  /-- Directory publication starting from the corresponding epoch return. -/
  published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
    (epoch x u).val.2.1 (epoch x u).val.2.2
  /-- Registers at the writer's return. -/
  endReg : HeaderExterior L header → Fin (R+1) → Bank w
  /-- RAM at the writer's return. -/
  out : HeaderExterior L header → Fin (R+1) → Memory w
  /-- Chronological trace of the writers. -/
  events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)
  /-- Writer histories starting from the published directories. -/
  history : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
    (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)
  projection : PreparationFrame.WriterProjection G L sa.cube directory privatePlacement livePlacement owner decl
    group frame header pin guess dst ib hb sb pub mac reg mem epoch published endReg out events history F

/-- An actual startup and published directory on the chosen pin, including the
original signed packet and the geometry writer's return. -/
structure PreparationFrame.LookupStartup (u : Fin (R+1)) where
  /-- Returned reference writer whose input carries the lookup fields. -/
  publication : F.LookupPublication sa
  /-- Allocation of the startup banks. -/
  arena : StartupArena
  emitted : ReturnedWriters sa.cube publication.directory publication.privatePlacement publication.livePlacement
    publication.owner decl publication.group (G.pinLayout u (publication.ib u) (publication.hb u) (publication.sb u))
    (publication.history z.1 u)
  /-- Generator of the started machine's native library. -/
  generator : Fragment IO
  /-- Initial hardware registers of each team. -/
  hardware : Fin (R+1) → Bank w
  /-- Argument-bank addresses of each team. -/
  args : Fin (R+1) → UnitAddresses
  /-- Actual positive startup of the recovered team and exterior. -/
  boot : BootedPinStart generator G (pub z.1) hardware args pin z.1.val u
  /-- Pin choice that realizes the chosen start memory. -/
  sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool
  memAt : mem z.1 u=(boot.pins sub).val.2.2
  head : (pub z.1 u 0).val=arena.frame
  row : (args u).ibase=arena.ibase
  col : (args u).hbase=arena.hbase
  /-- Reference packet loaded by the original startup. -/
  packet : ReferencePacket w d
  loaded : BootHeaderState (G.processorFields u pin z.1.val (args u).ibase (args u).hbase (args u).starbase)
    (G.transferFrame u (args u).header (args u).dst) (args u).advice packet (pub z.1 u) (observed L z.1.val fixed)
    boot.out boot.memory
  /-- Literal words before installing the signed profile extension. -/
  old : Fin 81 → Word w
  /-- Number of geometry outputs. -/
  outputs : ℕ
  /-- Bound used in the geometry return. -/
  clock : ℕ
  /-- Beginning of the geometry's temporary allocation. -/
  fresh : ℕ
  /-- Base address at which the geometry outputs are written. -/
  dest : ℕ
  /-- Number of reserved profile bits. -/
  reserve : ℕ
  /-- Gate count of the installed geometry program. -/
  gates : ℕ
  /-- Word width of its output fields. -/
  fieldWidth : ℕ
  /-- Starting offset of the emitted geometry stripe. -/
  offset : ℕ
  /-- Width of the emitted geometry stripe. -/
  stride : ℕ
  literal : packet.extension=signedProfileExtension sa old publication.directory dest sa.cube.cables sa.cube.cells
    (rawAddress arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap) u.val w
    fresh reserve gates outputs fieldWidth offset stride
  /-- Integer values emitted by the geometry run. -/
  output : Fin outputs → ℕ
  /-- Event trace of that geometry run. -/
  trace : List (TeamRAM.Event w)
  /-- Registers returned by the geometry run. -/
  after : Bank w
  /-- Memory returned by the geometry run. -/
  geo : Memory w
  geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo
  sourceRoom : arena.next ≤ fresh
  outputRoom : arena.next ≤ dest
  /-- Reserved cable capacity of the private layout. -/
  edgeCap : ℕ
  /-- Reserved cell capacity of the private layout. -/
  cellCap : ℕ
  /-- Padding of the private layout. -/
  gap : ℕ
  placement : (Packing.RoutingOutputs.privateLayout arena.frame dest edgeCap cellCap publication.directory.entries
    publication.directory.description gap).Image (readings geo) publication.directory.entries
    (readings (publication.epoch z.1 u).val.2.2)
  publishedAt : (publication.published z.1 u).val.2.2=Packing.Directory.ISA.publish (publication.epoch z.1 u).val.2.2
    arena.frame arena.next (publication.directory.directory publication.privatePlacement publication.livePlacement)
  room : sa.after.packed ≤ 2^w
  secondary : arena.next ≤ sa.cube.header.header
  capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices
  cubeWidth : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth

/-- At one routed team, the startup snapshot and the genuine ownership
return. Both refer to the replay of the same declared shared words. -/
structure PreparationFrame.BootLookupAt (u : Fin (R+1)) extends F.LookupStartup sa fixed S q u where
  /-- Physical layout of the initial constant table. -/
  template : Frame
  /-- Number of rows in the indexed route table. -/
  slots : ℕ
  /-- Transmitting histories on the replayed exterior. -/
  teams : Fin (R+1) → TeamHistory w
  /-- Returned delivery on precisely those histories. -/
  delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
    teams (fun v => G.pinLayout v (F.inputBase v) (F.columnBase v) (F.referenceBase v))
  writer : SharedWriters delivery F.rows (F.source z.1)
  rows : delivery.receivedRows F.rows F.group=(raw).val
  handoff : OwnedHandoff delivery F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family
  groupMap : F.group=owners q.val.val.1

/-- Replay this particular boot and publication for any report guess and
demand; all lookup inputs come from the attained native ownership state. -/
theorem PreparationFrame.BootLookupAt.prepared {u : Fin (R+1)}
    (physicalInputs : F.BootLookupAt sa fixed S B q u) (demand : ℕ) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  let h := physicalInputs
  let ctl := rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
  have fields := h.loaded.lookupFields sa h.old h.publication.directory h.dest sa.cube.cables sa.cube.cells ctl
    u.val w h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
  exact F.sourceEquiv_boot_lookup sa fixed S B agree q reports h.publication.projection h.template h.slots h.delivery
    h.writer h.rows h.handoff h.groupMap u demand h.arena h.emitted h.hardware h.args h.boot h.sub h.memAt
    h.head h.row h.col h.old ctl u.val w fields h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt
    h.room h.secondary h.capacity h.cubeWidth

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeDemandCore
section
/-! # Private coordinates selected by the same directory as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- All private call indices on the native packet. The prefix scan of the
actual delivery rows determines both the padded slots and greedy owners. -/
noncomputable def checkedDirectory
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    CoreDirectory N cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) cube.b cube.h cube.copies r where
  cells := C
  siteRows := sv
  edgeRows := ne
  portRows := np
  cell := cell
  siteID := site
  edgeID := edge
  portID := port
  programs := state
  owners := greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) recv cost
  slot := meanPackedEmbedding N cell recv cost (cableOrder N cell edge) (List.finRange C)
    (List.nodup_finRange C) (by ext; simp) cube.pred d hd cube.block_pos budget

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSelectedPacketOwner
section
/-! # Native report ownership for the selected packet and its original sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The directory and packet use the same delivery ordinal and the same
conditional-mean labels. The packet labels can therefore be used directly
with a declaration read back at one candidate's entry. -/
theorem checkedDirectory_packetOwners {Team : Type} (teams : Fin (r+1) ≃ Team)
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    let selected := checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget
    let labels := (packet N cell edge port dir old live gap bounds cube teams hd budget).label
    selected.owners=(greedyOwner r cube.b cube.width labels recv cost) := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
end
