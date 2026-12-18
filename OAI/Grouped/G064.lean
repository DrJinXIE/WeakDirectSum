module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G059
public import OAI.Grouped.G055
public import OAI.Grouped.G048
public import OAI.Compact.P129
public import OAI.Grouped.G001
public import OAI.Compact.P119
public import OAI.Compact.P103
public import OAI.Compact.P122
public import OAI.Grouped.G039
public import OAI.Fused.W0124
public import OAI.Grouped.G056
public import OAI.Grouped.G060
public import OAI.Grouped.G062
public import OAI.Fused.W0120
public import OAI.Grouped.G057
public import OAI.Grouped.G037
public import OAI.Grouped.G026
public import OAI.Grouped.G031
public import OAI.Fused.W0137
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Fused.W0094
public import OAI.Grouped.G058
public import OAI.Fused.B0376x0
public import OAI.Fused.W0084
public import OAI.Grouped.G047
public import OAI.Fused.W0076
public import OAI.Grouped.G053
public import OAI.Grouped.G052
public import OAI.Compact.P136
public import OAI.Fused.W0038
public import OAI.Fused.W0057
public import OAI.Fused.W0106
public import OAI.Fused.W0118
public import OAI.Compact.P118
public import OAI.Grouped.G033
public import OAI.Grouped.G020
public import OAI.Grouped.G040
public import OAI.Grouped.G035

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0134
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalBootedLeadInput
section
/-! # The pin reader specialized at a returned physical boot -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- The supported lead reader on one concrete boot, after the physical
startup evidence and all address bounds have been checked. -/
def ChosenReader.ProtectedReader {sites t inner n : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (G : Wiring R sites t bits link inner n Edge)
    {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin bits → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen G pub regs args col ext 0)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) : Type :=
  ∀ next : PositiveContinuation l.id gen n (pub 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
    let team := next.team burst cap B.frameFit
    ∀ p : team.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt l A G team p p.1 col

/-- First specialize to the physical startup and its recovered
common header. Its resulting input operation works simultaneously
for every returning continuation and every later pin. -/
noncomputable def ChosenReader.leadPacketAfterBoot {x b h j z : ℕ}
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
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
        reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B stored ceiling endRoom next T p kept
  exact reader.leadPacketOfBootedSource physical P S fit L sa cable plan extension dir bootStripe geom bootBits geomBits
    strings id gen col ext header positiveHeader copies limit burst cap B next p stored ceiling endRoom kept

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalJointSeedStorage
section
/-! # Original tape and per-cell budgets on the already selected processor sequence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube


universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The numerical charges of the complete initialized original bank, throughout
the propagated public/expanded history and its final description deliveries. -/
def SeedStorage (q n r d copies T fan factor header : ℕ) (α : ℝ) : Prop :=
  let degree := Fintype.card (Direction q)
  let H := seedChannelWidth n r q d
  let cap := seedBoxCapacity n r q d degree
  let dB := seedDescriptionWidth n r q d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let mass := factor^T*baseMass degree cap H copies dB
  5*copies*(factor^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
    7*mass ≤ TeamScales.width n (1/5) ∧ 7*mass < 2^(60*logWidth r n) ∧
    dB ≤ literal α n/2 ∧ fan^T*GridHosts.tileCount q d*dB ≤ copies*fan^T*r*(literal α n/2)

/-- This works on the common chosen stretched sequence itself. The threshold
does not request a further restriction on the stretch exponent. -/
theorem JointSchedule.eventually_seedStorage (b : JointSchedule.{u} s E deg Q A B j) (factor header : ℕ)
    (positive : 1 ≤ factor) (rate : (s.τ:ℝ)*Real.logb 2 factor ≤ 2*(s.α:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) factor header s.α := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have caps := eventually_seed_actual_caps_of_parse α0 s.alpha_small τ0 s.tau_small positive rate
    q (Fintype.card (Direction q)) header
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  obtain ⟨sparse,expanded,individual,total⟩ := raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  refine ⟨sparse,expanded,expanded.trans_lt (small.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))),
    individual,total _⟩

/-- The geometric record propagation in every genuine terminal of the chosen plan. -/
theorem JointSchedule.eventually_geometricSeedStorage (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.recordFactor header s.α := by
  have pos := record_pos S
  have h : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((s.rate pos (epochGrowth_bounds S extra).2.2.2.1).trans (by linarith))

/-- The genuine propagated stored-program mass fits the physical selector
and final cell addressing width on that very same processor sequence. -/
theorem JointSchedule.eventually_programSeedStorage {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e} {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.publicProgramFactor header s.α := by
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have alpha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((calibrated_program_rate S s).trans (by linarith))

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedLiteralRange
section
/-! # Physical source capacity of the actual private signed descriptions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete private source matrix fits the shared original literal tails.
These bounds include the true header, padded factor body and report suffix.
Their threshold is uniform over all later private witness and chart choices. -/
theorem JointSchedule.eventually_seedLiteralRanges (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
      let entries := (epochCopies S)^epochs s.τ n*GridHosts.tileCount axes d
      let tail := literal s.α n/2
      0 < tail ∧ cap ≤ n ∧ desc ≤ n ∧ desc ≤ tail ∧ entries*desc ≤ (b.physical.teamsPred n+1)*r*tail := by
  filter_upwards [b.eventually_geometricSeedStorage header,eventually_ge_atTop 1] with n storage hn
  intro r d axes cap desc entries tail
  have small : desc ≤ tail := storage.2.2.2.1
  have capBody : cap < BottomGridBank.bodyBudget cap := by
    unfold BottomGridBank.bodyBudget
    exact (show cap < 1+19*cap by omega).trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have capDesc : BottomGridBank.bodyBudget cap ≤ desc := by
    dsimp only [desc,seedDescriptionWidth]
    omega
  have αpos : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have lit : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n)
      (show (1:ℝ)-(s.α:ℝ)/3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  have bound := small.trans ((Nat.div_le_self _ _).trans lit)
  refine ⟨(Nat.zero_le _).trans_lt ((capBody.trans_le capDesc).trans_le small),
    (capBody.le.trans capDesc).trans bound,bound,small,?_⟩
  rw [(b.sizes hn).1]
  exact storage.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedSewnCellLoads
section
/-! # The two per-cell record thresholds on the selected signed seed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP Shortening.PreparedBins
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {n r d T copies headerFactor Q R : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "g₀" => GridHosts.inputBlockWidth r n axes d
local notation "seedBits" => fun _ : Fin tiles => copies*g₀
local notation "admit" => Boundary.Good (S := S) (start := d+1) (bits := seedBits)
  (shape := boundaryShape S (d+1)) (w := 60*logWidth r n) (boundaryBudget S (initialMass (D := D) n r d copies headerFactor))
local notation "degree" => Fintype.card (DeckGrid.Direction axes)
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- On every reachable signed branch, the public records and expanded work of its wired
birth metadata meet the two prescribed thresholds on each final reduced tile after sewing. -/
def SewnCellLoads (count : (fan S)^T*copies = R+1) (ell : ℕ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge)
    (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ q : (packHistory bottom M.epoch T).Index, ∀ tile : Cube D → Deck (depth S (d+1) T+1),
    let output := ((packHistory bottom M.epoch T).term q).val
    let data := Boundary.seedBirthFields W pos tag sites edges ports copies dB
    let records := fun ex => M.historyFields bottom (data ex) T q
    let sewn := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let load := fun ex => localRecords sewn ex (records ex).prior (records ex).payload
      (fun v => reduceMove (depth S (d+1) T) (output.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5)

/-- The two numerical bounds on the common batch apply to the actual initialized wired
program, its own private descriptors and the terminal obtained from that same word assignment. -/
theorem sewnCellLoads_of_seedStorage {α : ℝ} (count : (fan S)^T*copies = R+1) (ell : ℕ)
    (positive : 0 < g₀) (small : g₀ ≤ ell)
    (storage : SeedStorage axes n r d copies T (fan S) S.recordFactor headerFactor α) :
    plan.SewnCellLoads count ell := by
  intro t pins inner Edge finite G order pos g len state W tag ns ne np sites edges ports table words ready
    bottom M q tile output data records sewn load
  let channels := (groupedGridRows G axes d order pos copies).edge
  let groups := (Equiv.refl (Fin tiles)).toEmbedding
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  exact enrichedSewn_seedThresholds G axes d order pos count M bottom rfl W tag sites edges ports
    channels groups dB coord (Boundary.seed_origin S G d order pos copies table) positive small
    storage.1 storage.2.1 q tile

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Shortening Packing DeckGrid TeamScales Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The row-major team enumeration and the occupied exterior blocks of the
selected grid fit the very same physical link for every later wiring. -/
theorem JointSchedule.eventually_signed_grid (b : JointSchedule.{u} s E deg Q A B j) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    (fan S)^T*copies = R+1 ∧ 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ∧
      GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ b.physical.link n := by
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have fields := eventually_block_fields (Cube D) hα s.alpha_small hτ.le s.tau_small (epochCopies_pos S) s.copy_rate
  filter_upwards [fields,eventually_ge_atTop 1] with n bounds hn
  intro r d T copies R
  have hr : 1 ≤ r := stretch_one ..
  have count : (fan S)^T*copies = R+1 := (Nat.mul_comm ..).trans (b.sizes hn).1.symm
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have pos : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]
    omega
  have tile : GridHosts.tileCount (Fintype.card (Cube D)) d = CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n) := by
    rw [←hd]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fit := bounds r hr (r*n) (Nat.mul_pos hr hn) le_rfl
  rw [←tile] at fit
  exact ⟨count,fit.1,fit.2.2.2⟩

/-- On the same stretched processor sequence and selected depth, the word-block bounds
and both sewn record thresholds hold before the private witness or branch is chosen. -/
theorem JointSchedule.eventually_signedSewnCellLoads (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := TeamScales.width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies = R+1, plan.SewnCellLoads count (b.physical.link n) := by
  filter_upwards [b.eventually_geometricSeedStorage header,b.eventually_signed_grid] with n store grid
  intro r d T copies R work plan
  exact ⟨grid.1,plan.sewnCellLoads_of_seedStorage grid.1 _ grid.2.1 grid.2.2 store⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProgramMass
section
/-! # The scaled immutable program mass in the chosen diagonal schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Any fixed charge per physical node is absorbed by the strict exponent gap of the original parse bound. -/
theorem eventually_scaled_seed_mass {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor c : ℕ) [NeZero q] :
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
      c*M ≤ width n (1/5) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) ((c:ℝ)*A)
  filter_upwards [sizes,mass,eventually_ge_atTop 1] with n nsize nm hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  apply (Nat.cast_le (α:=ℝ)).mp
  dsimp only [M]
  push_cast
  calc
    _ ≤ (c:ℝ)*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
    _ = ((c:ℝ)*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
    _ ≤ _ := by simpa only [one_mul] using nm

end Packing.DeckGrid

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube
open PackedHistoryCircuit.Normalized.SelectedSchedule

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One common length threshold pays all staged rows and their guards at the actual
cover level, for the prescribed replication count and true privately stored seed. -/
theorem JointSchedule.eventually_signed_program_mass (b : JointSchedule.{u} s E deg Q A B j) (header c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      c*(S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d (TeamScales.width n s.α) header) ≤
        TeamScales.width n (1/5) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have rate : (s.τ:ℝ)*Real.logb 2 S.publicProgramFactor ≤ 2*(s.α:ℝ) := (calibrated_program_rate S s).trans (by linarith)
  have caps := eventually_scaled_seed_mass α0 s.alpha_small τ0 s.tau_small positive rate q (Fintype.card (Direction q)) header c
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  exact raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDescriptionFits
section
/-! # Length and representability of each opaque body at its signed descriptor pointer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

open TeamScales


variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- Each original factor body fits the physical description section after
its published length header. That length is itself representable in the
header, even if the encoded original uses none of the reserved payload. -/
theorem seed_body_source_fits (factor : ℕ) (hr : 1≤r) (hf : 8≤factor) :
    let H := factor*logWidth r n
    let budget := bodyBudget (seedBoxCapacity n r q depth (Fintype.card (Direction q)))
    let description := seedDescriptionWidth n r q depth H budget
    let bytes := Packet.Source.boxBody (W.seedStored position code siteID edgeID portID channelID groupID c)
    description ≤ n → H+bytes.length ≤ description ∧ bytes.length < 2^H := by
  intro H budget description bytes small
  have body := W.seedBody_room position code siteID edgeID portID channelID groupID c
  have full : H+bytes.length ≤ description := (Nat.add_le_add_left body H).trans (Nat.le_add_right _ _)
  exact ⟨full,((Nat.le_add_left _ _).trans (full.trans small)).trans_lt (n_header hr hf)⟩

end Packing.DeckGrid.WiredWitness

namespace Diagonal

open Filter Cover Epoch Crossing Packing Inherited DeckGrid TeamScales Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The very seed description used in the reserved packet satisfies the
bound needed by the header decoder at every later field and layout. -/
theorem JointSchedule.eventually_signed_description_fit (b : JointSchedule s E deg Q A B j) (factor : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      seedDescriptionWidth n r axes d (factor*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes)))) ≤ n := by
  filter_upwards [b.eventually_programSeedStorage factor,eventually_ge_atTop 1] with n store hn
  have alpha : 0 ≤ (s.α : ℝ) := by exact_mod_cast s.alpha_pos.le
  have fits : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by linarith : 1-(s.α:ℝ)/3≤1)).trans_eq (Real.rpow_one _))
  exact store.2.2.2.1.trans ((Nat.div_le_self _ _).trans fits)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOriginalBankCapacity
section
/-! # The complete original-description interval inside an actually selected signed cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch TeamScales Packing DeckGrid Inherited Filter ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual stride pays for the supplied lanes, the signed report gap and
all one-copy original descriptions. The estimate is uniform over the later
choice of owner map, so also applies to the specific reached cells. -/
theorem JointSchedule.eventually_signed_original_bank (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let axes := Fintype.card (Cube D)
      let tiles := GridHosts.tileCount axes d
      let J := (epochCopies S)^T*tiles
      let B₀ := initialMass (D:=D) n r d (width n s.α) header
      let cap := 15*(S.publicProgramFactor^T*B₀)
      let bytes := seedDescriptionWidth n r axes d (header*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
      ∀ {C : ℕ} (owner : Fin J → Fin C) (c : Fin C) (gap supplied : ℕ),
        gap ≤ n^2 → supplied ≤ cap →
          supplied+gap+(∑ j, if owner j=c then bytes else 0) ≤ 3*(r*n)^2+1 := by
  filter_upwards [b.eventually_programSeedStorage header,b.eventually_lengths 0,eventually_ge_atTop 15] with n stored geom hn
  intro r d T axes tiles J B₀ cap bytes C owner c gap supplied hg hsup
  have pos : 1≤n := by omega
  have hr : 1≤r := stretch_one ..
  have rn : n≤r*n := Nat.le_mul_of_pos_left n hr
  have exponent : 2*(s.α:ℝ)≤1 := by linarith [s.alpha_small]
  have num : b.physical.teamsPred n+1 ≤ n := by
    exact_mod_cast geom.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) exponent).trans_eq (Real.rpow_one _))
  have teams : width n s.α * (epochCopies S)^T ≤ n := by
    rw [(b.sizes pos).1] at num
    exact num
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast pos
  have one : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have alpha : 0≤(s.α:ℝ) := by exact_mod_cast s.alpha_pos.le
  have ls : literal s.α n ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : 1-(s.α:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _))
  have paid : J*bytes ≤ width n s.α*(epochCopies S)^T*r*(literal s.α n/2) := stored.2.2.2.2
  have tot : J*bytes ≤ (r*n)^2 := by
    calc
      _ ≤ n*r*n := paid.trans (Nat.mul_le_mul (Nat.mul_le_mul_right r teams) ((Nat.div_le_self _ _).trans ls))
      _ ≤ _ := by rw [Nat.mul_comm n r,pow_two]; exact Nat.mul_le_mul_left _ rn
  have upto : (∑ j, if owner j=c then bytes else 0) ≤ J*bytes := by
    calc
      _ ≤ ∑ _ : Fin J, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = J*bytes := by simp
  have measured : 7*(S.publicProgramFactor^T*B₀) ≤ TeamScales.width n (1/5:ℝ) := stored.2.1
  have bb : S.publicProgramFactor^T*B₀ ≤ n := by omega
  have leak : supplied ≤ (r*n)^2 := hsup.trans <| (Nat.mul_le_mul (hn.trans rn) (bb.trans rn)).trans_eq (pow_two _).symm
  exact (Nat.add_le_add (Nat.add_le_add leak (hg.trans (Nat.pow_le_pow_left rn 2))) (upto.trans tot)).trans (by omega)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDemandCapacity
section
/-! # The signed history's actual receiving cells and native label budget -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell X : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admit 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc
local notation "data" => Boundary.seedBirthFields (G:=G) (D:=D) (d:=d) (order:=order) (len:=len) (state:=st) W pos tag sites edges ports copies desc

/-- Both the actual delivery weights and each descriptor's receiving site are
charged on the same attained history of the signed evaluator. -/
theorem signed_directory_resources (widths : plan.SewnWidths count ell X (1/2)) (loads : plan.SewnCellLoads count ell)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (q : (packHistory bottom (M).epoch T).Index) :
    let state := ((packHistory bottom (M).epoch T).term q).val
    let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
    let base := data
    let fields := (M).historyFields bottom (base true) T q
    let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
    let old := originalDescriptionRows M bottom q dir rfl order
    (∀ j, desc ≤ fields.payload (old j)) ∧ intercellWidth N cell ≤ 2*(R+1)*X ∧
      ∀ c, localRecords N true fields.prior fields.payload (fun v => cell v=c) ≤ TeamScales.width n (1/5) := by
  intro state N base fields cell old
  let tile := fun v : N.Site => reduceMove (depth S (d+1) T) (state.route.origin v)
  have ren : intercellWidth N cell = intercellWidth N tile := by
    unfold intercellWidth
    congr 1
    funext edge
    exact propext (not_congr number.injective.eq_iff)
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun hz => by rw [hz,Nat.mul_zero] at count; omega)
  have bound (v) : desc ≤ (base true).payload v := (Nat.le_mul_of_pos_left _ copiesPos).trans (Nat.le_add_left _ _)
  have measured := (widths G order pos table words ready q).2.2 le_rfl
  refine ⟨originalDescriptionRows_payload M bottom q dir rfl order (base true) bound,?_,?_⟩
  · rw [ren]
    exact measured.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
  · intro c
    have measured := (loads G order pos W tag sites edges ports table words ready q (number.symm c)).2
    have test : (fun v : N.Site => cell v=c) = (fun v : N.Site => tile v=number.symm c) :=
      funext fun _ => propext number.eq_symm_apply.symm
    rw [test]
    exact measured

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReportRoom
section
/-! # Numeric report words and private call bounds on the selected processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

set_option maxHeartbeats 1000000 in
/-- On the common diagonal schedule the cell uses its whole physical word
for each reported multiplicity. The genuine aggregated local storage and the
wide gadget digits fit together in the quarter-power private input. -/
theorem JointSchedule.eventually_signed_report_room (b : JointSchedule s (E+1) deg Q A B j)
    (gadgets coefficient : ℕ) (degree : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let w := b.physical.word n
      let M := TeamScales.width n (1/5)
      let ext := TeamScales.width n (1/4)
      0<w ∧ w≤M ∧ M<2^w ∧ gadgets≤M+1 ∧ 3*M+gadgets*w≤ext ∧
        w≤(logWidth r n+1)^(E+2) ∧
        ∀ mass seed Z : ℕ, mass≤M → seed≤M →
          Z ≤ max seed (max (coefficient*(mass+1)) (max 1 (15*mass))) →
          3*M+Z≤4*(M+ext+1)^3 := by
  have big := eventually_le_rounded_width (show (0:ℝ)<1/5 by norm_num) (by norm_num)
    (by norm_num : (0:ℝ)<1) ((max gadgets (max coefficient 15) : ℕ):ℝ)
  have quarter := eventually_le_rounded_width (show (1:ℝ)/5<1/4 by norm_num) (by norm_num) (by norm_num : (0:ℝ)<1) (3+(gadgets:ℝ))
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1 1,big,quarter,eventually_ge_atTop 1] with n h space large extent hn
  intro r w M ext
  let L := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    exact (Nat.size_pos.mpr hn).trans_le (CellMacro.Generator.size_le_logWidth n r hr)
  have total : max gadgets (max coefficient 15) ≤ M := by
    exact_mod_cast (by simpa only [Real.rpow_zero,mul_one,one_mul] using large :
      ((max gadgets (max coefficient 15):ℕ):ℝ) ≤ (TeamScales.width n (1/5):ℝ))
  have formula : w=L^(E+2) := (b.sizes hn).2.2.1
  have power : w≤M := by
    apply Nat.le_floor
    calc
      (w:ℝ) = (L:ℝ)^(E+2) := by exact_mod_cast formula
      _ ≤ (L:ℝ)^deg := pow_le_pow_right₀ (by exact_mod_cast hL) degree
      _ ≤ (n:ℝ)^((s.τ:ℝ)/2000) := h.logs
      _ ≤ (n:ℝ)^(1/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith [s.tau_small,s.alpha_small])
  have Mle : M ≤ n := Nat.floor_le_of_le ((Real.rpow_le_rpow_of_exponent_le hn'
    (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have wide : M < 2^w :=
    (Mle.trans (Nat.le_succ_of_le (Nat.le_mul_of_pos_left n hr))).trans_lt (by simpa only [one_mul,pow_one] using space.2.2.1)
  have positive : 0<w := by rw [formula]; exact Nat.pow_pos hL
  refine ⟨positive,power,wide,by omega,?_,?_,?_⟩
  · have limit : (3+gadgets)*M ≤ ext := by
      exact_mod_cast (calc
        (3+(gadgets:ℝ))*(M:ℝ) ≤ (3+gadgets)*(n:ℝ)^(1/5:ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) (by positivity)
        _ ≤ (ext:ℝ) := by simpa only [one_mul] using extent)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left gadgets power) _).trans ((by ring : 3*M+gadgets*M=(3+gadgets)*M).le.trans limit)
  · rw [formula]; exact Nat.pow_le_pow_left (Nat.le_succ L) _
  · intro mass seed Z hm hs hz
    have cf : coefficient ≤ M := by omega
    have above : 15 ≤ M := by omega
    have product := Nat.mul_le_mul cf (Nat.succ_le_succ hm)
    have fifteen := Nat.mul_le_mul above hm
    have one : 1 ≤ M*(M+1) := by nlinarith
    have sum : Z≤M*(M+1) := hz.trans (max_le (by nlinarith) (max_le product (max_le one (by nlinarith))))
    nlinarith [Nat.zero_le ext, Nat.zero_le M, Nat.zero_le (M^2*ext), Nat.zero_le (ext^2*M)]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedDemandLabels
section
/-! # Selection of the signed cube placement on every attained public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One threshold supplies all numerical and structural assumptions of the
native conditional-mean placement on the selected signed startup's own rows. -/
theorem JointSchedule.eventually_signed_label_rows (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies=R+1, plan.SignedLabelRows count (b.physical.link n) a s.α ((s.τ:ℝ)/5) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litPositive : 0 < 1-(s.α:ℝ)/3 := by linarith [s.alpha_small]
  have litLarge := ((tendsto_rpow_atTop litPositive).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),b.eventually_signedSewnCellLoads header,
    b.eventually_geometricSeedStorage header,b.eventually_signed_grid,
    RoutingOutputs.NativeDemands.eventually_rows_budget α0 a s.label_slack.1 s.label_slack.2.1,litLarge]
    with n wires loads storage grid budget literalBig
  intro r d T copies R work plan
  obtain ⟨count,wire⟩ := wires header work plan
  obtain ⟨_,load⟩ := loads work plan
  refine ⟨count,?_⟩
  intro time pins inner Edge _ G lit order pos g len st W tag ns ne np sites edges ports table words ready dir
  have two : 2 ≤ literal s.α n := Nat.le_floor literalBig
  have half : 0 < (G.program.length+time)/2 := by rw [lit]; omega
  have hr : 0 < r := stretch_one ..
  have bounds : dir.DestinationBounds := by
    refine ⟨half,grid.2.1,hr,le_rfl,?_⟩
    simpa only [dir,freeDirectory,Directory.Layout.stride,Nat.add_sub_cancel,publicWidth] using
      GridHosts.gridRoom G (show 0<GridHosts.tileCount (Fintype.card (Cube D)) d from Fintype.card_pos)
  refine ⟨bounds,?_⟩
  intro bottom M q cells number state N cell old live ce cp edge port gap list recv
  obtain ⟨paid,wc,lc⟩ := plan.signed_directory_resources count G order pos W tag sites edges ports table words
    ready wire load number q
  have allTeams := (Nat.mul_comm copies ((fan S)^T)).trans count
  have tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) := by
    change _ ≤ (R+1)*r*((G.program.length+time)/2)
    rw [←allTeams,lit]
    exact storage.2.2.2.2
  exact budget N cell edge port dir old live gap bounds _ _ (Nat.succ_pos R) (by decide : 0<2) tails lit
    paid (fun _ => rfl) wc lc

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPacketAdmission
section
/-! # Eligible cube headers on the calibrated signed histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- The eligible header test on the one packet per attained history, with
the actual receiver and width of every delivered private or exterior field. -/
def AdmitsSignedPackets {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (count : (fan S)^T*copies=R+1)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  ∀ (lit : G.program.length+t = literal α n) (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    let bounds := (calibrated G lit order pos W tag sites edges ports table words ready).choose
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (hd : 0 < BorderVNP.Cube.alphabet α n) (hp : (fieldSewParams G axes d).Valid)
      (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp state.rows.edge
      let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
      let list := NativeDemands.rows N cell edge port dir old live gap
      let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
      let packet := plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ
        calibrated lit hd hp number gap q
      ∀ select : BorderVNP.Cube.Packet cube.pred (BorderVNP.Cube.alphabet α n) packet.blocks →
          BorderVNP.Cube.Selector cube.pred cube.copies cube.h,
        BorderVNP.Cube.Physical.broadcastAllowed R (exterior ξ r n) packet.blocks cube.b cube.copies cube.h
          packet.label recv (fun i : Fin list.length => list[i.val].width) (BorderVNP.Cube.Physical.broadcast cube.b cube.width select)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- All sufficiently large lengths of this single chosen schedule admit
every original routed selector on the same cube packets as the numbered
polynomial expansion, uniformly over the later rows and pin valuations. -/
theorem JointSchedule.eventually_signed_packet_admission {F : Type} [Field F] (cube : FixedCube F)
    {scales : EpochScales S (cube.pred+1) extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs scales.τ n
    let copies := width n scales.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work, ∃ count : (fan S)^T*copies=R+1,
      ∃ calibrated : plan.SignedLabelRows count (b.physical.link n) (cube.pred+1) scales.α ((scales.τ:ℝ)/5),
        plan.AdmitsSignedPackets cube scales.α ((scales.τ:ℝ)/5) count calibrated := by
  have pos : 0 < (scales.α:ℝ) := by exact_mod_cast scales.alpha_pos
  filter_upwards [b.eventually_signed_label_rows header,b.eventually_geometricSeedStorage header,b.eventually_lengths 0,
    RoutingOutputs.NativeDemands.eventually_packet_admission cube pos scales.label_slack.1
      (by simpa only [Nat.cast_add,Nat.cast_one] using scales.label_slack.2.2)]
    with n rows storage length admission
  intro r d T copies R work plan
  obtain ⟨count,calibrated⟩ := rows work plan
  refine ⟨count,calibrated,?_⟩
  intro t pins inner Edge _ G lit order pos g len st W tag ns ne np sites edges ports table words ready dir
    bounds bottom M hd hp q cells number gap state N cell old live edge port list recv packet select
  have budget := (calibrated G lit order pos W tag sites edges ports table words ready).choose_spec q number edge port gap
  have heads := (Nat.mul_comm copies ((fan S)^T)).trans count
  have tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) := by
    change _ ≤ (R+1)*r*((G.program.length+t)/2)
    rw [←heads,lit]
    exact storage.2.2.2.2
  exact admission r R (BorderVNP.Cube.alphabet scales.α n) cells N cell edge port dir old live gap bounds
    (CellEntries.SewnTape.teamNumber (fan S) T copies R count).symm hd (TeamScales.width n (1/4)) budget (stretch_one ..)
    (by simpa only [Nat.cast_add,Nat.cast_one] using length.teams.2) rfl rfl rfl lit (by decide : 0<2) tails select

end Diagonal

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0135
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPreparedCompletedPacket
section
/-! # The actual accepted route supplies the lead packet of its own completion -/

namespace OAI
namespace Computability
namespace BorderVNP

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

variable {X Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
  {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
  {digits reserve groups cap : ℕ}
  (S : X → Fin (T+1) → PositiveTeam id gen n w)
  (joined : ∀ x (p : (u : Fin (T+1)) → (S x u).Prefix),
    JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

variable (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
  (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
  {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
  (rows : PreparedCellRows S joined prep banks i hist v)
  (fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : rows.candidate.Completion fields)

/-- The canonical report and subtotal of this completion select a unique
original pre-call prefix. Its physical pinned Fourier packet yields the
post-call packet required for the column proof on that same candidate. -/
noncomputable def ChosenReader.completedPacketAtPrepared
    (col : Fin bits → Bool) (ib hb sb : Fin (T+1) → ℕ)
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (protectedWords : ∀ u, H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) u l A)
    (lead : ∀ z : JointBeforeCells S, (row : Fin bits → Bool) ×
      reader.LeadPacketAt l A W (S z.1 0) (z.2 0) row col)
    (guessed : ∀ z : JointBeforeCells S, List.ofFn (lead z).1=List.ofFn (z.2 0).1)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((W.jointGuess ib hb sb).symm f.1 0)) :
    reader.CompletedPacket W rows.candidate H i col := by
  let claim := PositiveFields.canonicalSubtotals digits H.rows
  let reported := canonicalReports rows.candidate.assigned H.core
  let f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report := ⟨i,hist,v.1,claim,rows.order.symm reported⟩
  let z := prep.symm f
  have packet := ChosenReader.LeadPacketAt.decodedRow reader (lead z).2 ib hb sb ((guessed z).trans (decoded f))
  exact ⟨fun _ => l,fun _ => A,protectedWords,pdim,gdim,teamCount,packet⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenPreparedLeaf
section
/-! # Complete named read at every actually subdivided leaf

The public geometry and two width columns come from the selected width
preparation. The chronological tape is read at the very same installed
program. The named run uses the original port capacity throughout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Inherited WorkWords FrozenTape EnrichedOuter SourcePath.NamedRun VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {start T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    (C : Compiled bits deep budget cap w) (base : Format) (t : ℕ) (ht : t<T)
variable (header : WorkWords.Ports (CoverScale.sites (Cube D) start))
    (leaf : P ↪ Fin (CoverScale.sites (Cube D) start)) (wr : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := boundaryShape S start) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)
    (x : Fin (fan S) × ProgramSchemas.outerPins S start w base t → Bool)
    (B : ℕ)

local notation3 (prettyPrint := false) "A" => C.atLevel t ht
local notation3 (prettyPrint := false) "port" => privatePorts S leaf t
local notation3 (prettyPrint := false) "p" => header.outer S start t
local notation3 (prettyPrint := false) "rows" => C.privateSiteRows leaf seeds t ht
local notation3 (prettyPrint := false) "fit" => wr.initial t ht
local notation3 (prettyPrint := false) "pre" => C.tapePre base t ht (prepHeader t header) fit
local notation3 (prettyPrint := false) "oldY" => fun i j => x (i,Sum.inl j)
local notation3 (prettyPrint := false) "flat" => ((A).epoch.run c).flat
local notation3 (prettyPrint := false) "pr" => (A).epoch.installedPrivatePrograms rows c old

private theorem pre_header_cast {np nq : ℕ} (eqn : np=nq) (a : WorkWords.Ports np) :
    (A).widthPre rfl (castHeader eqn a) fit = (A).widthPre rfl a fit := by
  subst nq
  rfl

/-- At inner depth zero both width columns, all physical geometry and the
full frozen tape are evaluated at each real selected child. -/
theorem tapePre_leafRead
    (child : ∀ i, Boundary.WidthReads (c i).val (old i) (fun j => x (i,.inl j)))
    (previous : ∀ i, (ProgramSchemas.epoch S start w base t).schema.Image (fun z => x (i,.inr z))
      ((c i).val.rows.site.trans Fin.valEmbedding) (fun v => (old i v).program))
    (portOK : ∀ i, (p).Reads (c i).val.pack.layout (c i).val.rows.site port)
    (small : (PortTable.mk _ leaf header).Widths bits w)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (leafFit : 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) ×
      Fin (hopCount S.budget S.radius)))*B < 2^w) (one : 1 < 2^w) (i : Fin (fan S)) :
    NativeTape.Read p port (widthBudget S B) 0 (ProgramSchemas.stage S start w base t 0)
      (flat i) (pr i) (fun j => (pre).eval x (i,j)) := by
  let initial := (A).widthPre rfl p fit
  have same : (A).widthPre rfl (prepHeader t header) fit = initial :=
    pre_header_cast C t ht wr (input_port_count t) p
  have word : (fun j => (pre).eval x (i,.inl j)) = fun j => initial.eval (Function.uncurry oldY) (i,j) := by
    funext j
    exact (C.tapePre_width base t ht (prepHeader t header) fit x i j).trans
      (congrArg (fun f => Frame.eval f (Function.uncurry oldY) (i,j)) same)
  refine ⟨?_,C.tapePre_native_image base t ht header leaf seeds fit c old x i child (previous i) (portOK i)
    small childCap leafFit one⟩
  change WidthRead p port (widthBudget S B) 0 (flat i) (pr i) (fun j => (pre).eval x (i,.inl j))
  rw [word]
  refine ⟨(A).widthPre_assigned rfl p fit oldY c (fun j => (child j).geometry) i,?_,?_,?_⟩
  · exact fun b => (A).widthPre_covers rfl fit oldY rows c old p (fun j => (child j).geometry)
      (fun j => (child j).covers true) portOK (header.outer_widths leaf S start small t).fit
      ((A).widthPre_room rows c old childCap leafFit) i b
  · exact (A).widthPre_ports rows c p portOK i
  · have capacity := (A).epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
    exact fun tile => (capacity tile).trans (by simp only [widthBudget,pow_zero,one_mul]; rfl)

end PackedHistoryCircuit.Normalized.SelectedSchedule.Compiled

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenPacketInputs
section
/-! # Inputs of the signed packet at its selected physical degree and team count -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The width and volume facts used by the literal signed packet for its own
starting format and original descriptor directory. The parameters permit a
proof transport when the selected level or volume is rewritten. -/
def SignedPacketInputBounds (S : SiteSchedule e) (start T cells live short native H E A hooks : ℕ)
    (seed : Format) (dir : Directory.Layout) (count : dir.entries=(fan S)^T*dir.sites) (number : e.Entry → ℕ) : Prop :=
  let shape := boundaryShape S start T
  let rows := routingRows shape cells dir.entries live
  let cap := ProgramSchemas.signedTagCapacity (e:=e)
  let history := ProgramSchemas.epoch S start short seed T
  let source := history.schema.append (Sewn.schema (2*shape.edges+6*live) short)
  let lastTape := FinalTies.tieSchema (shape.edges+4*live) live native
  ∀ positive : 0<shape.sites,
    let boxes := scheduledBoxes dir count number positive
    let report := FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let priv := FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=native) (E:=Fin dir.entries)
    let volume := sourceVolume source lastTape boxes report
    volume ≤ A*rows*H^(max 2 (E+2)) ∧
    (256*volume+2*rows+1 < 2^native ∧ keyWidth axes (EnrichedOuter.depth S start T+1) ≤ native ∧
      Nat.clog 2 rows ≤ native ∧ short ≤ native ∧ cells+1 < 2^short ∧ shape.sites ≤ 2^short) ∧
    (∀ j, source.width j ≤ native) ∧ (∀ j, lastTape.width j ≤ native) ∧
    ∃ sh : ∀ j, (source.tags j).length ≤ cap, ∃ th : ∀ j, (lastTape.tags j).length ≤ cap,
    let tpl := template source lastTape boxes sh th priv report
    let len := (roster shape.sites source lastTape).length
    shape.sites < 2^native ∧ cells < 2^native ∧ len < 2^native ∧
    tpl.publicDepth ≤ native ∧ tpl.chunkDepth ≤ native ∧ tpl.recordDepth ≤ native ∧
    Nat.clog 2 (len+(cells+1)) ≤ native ∧ Nat.clog 2 ((shape.sites+1)+len) ≤ native

/-- One constant chosen before the processor exponents applies to all input
wiring choices and original pointer directories. The proof uses the scheduled
number of teams, the actual source format with zero additional holes and the
true RAM word; there is no premise bounding the emitted source volume. -/
theorem EpochScales.exists_frozen_packet_bounds {a extra : ℕ} (scales : EpochScales S a extra) (g E : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j),
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,range⟩ := ProgramSchemas.eventually_signed_directory_bounds S scales 0 g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b
  filter_upwards [range,eventually_ge_atTop 1] with n inputs hn
  intro r d tiles T cells copies R teams time pins link inner Edge G order position dir number physical
  let start := CoverScale.initialDepth (Cube D) r n
  have level : d+1=start := by
    change start-1+1=start
    exact Nat.sub_add_cancel (Nat.succ_pos _)
  have card : tiles = CoverScale.sites (Cube D) start := (seedPortCount (D:=D) d).trans (congrArg _ level)
  have team : R+1 = TeamScales.teams scales.α scales.τ (fan S) n := (b.sizes hn).1
  have size : b.physical.word n = (logWidth r n)^(E+2) := rfl
  let orig := (groupedGridRows G axes d order position copies).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  have source := inputs r (stretch_one ..) order position orig group copies 0 (Nat.zero_le _) physical
    (show physical.sites=CoverScale.sites (Cube D) start from card) rfl number
  change SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
    ((R+1)*tiles) _ _ _ _ _ _ _ _ _ _
  rw [level,team,card,size]
  exact source

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCalibratedSignedOutput
section
/-! # A single choice of public table ceiling and signed directory bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Cover.AddressCircuit Epoch Packing DeckGrid PackedHistoryCircuit
open Packing.Inherited FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet Shortening.PublicCapacity
open ExternalSew ExternalSew.RowTrace TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- Choose the size constant of the actual public geometry table before the
two stretch exponents or any later field data. At every sufficiently large
degree both the native interpretation window and the slot/word certificates
for the same real signed output are available together. -/
theorem EpochScales.exists_signed_output_calibration {a extra : ℕ} (scales : EpochScales S a extra) (g E controlsCap : ℕ) :
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+controlsCap)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (dir : Directory.Layout) (number : e.Entry → ℕ),
        let physical := {dir with sites := tiles, entries := (fan S)^T*tiles}
        SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  obtain ⟨A,selected⟩ := scales.exists_frozen_packet_bounds g E
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power
  let U := 8*(11920000+1500000+16008100*A+controlsCap)
  have measured := b.eventually_native_geometry_window U (4*(E+2)) (by omega)
  filter_upwards [measured,selected b] with n window inputs
  exact ⟨window,inputs⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalChargedFrozenOutput
section
/-! # The actual signed geometry table, input literal and paid reader on one schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Packing DeckGrid PackedHistoryCircuit Packing.Inherited FrozenTape
open ExternalSew TeamContraction PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales Filter
open _root_.OAI.Computability.BorderVNP.Cube VPVNP TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m} {S : SiteSchedule e}
local notation "axes" => Fintype.card (Cube D)

/-- The public descriptor directory of the selected signed startup. Its site
and entry counts are the original grid size and full replicated bundle count. -/
noncomputable def JointSchedule.signedStartupDirectory {a x e₀ deg Q a₀ b₀ j : ℕ} {scale : EpochScales S a x}
    (b : JointSchedule scale e₀ deg Q a₀ b₀ j) (n desc : ℕ) : Directory.Layout :=
  let r := stretch b.ρ n
  let sites := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
  freeDirectory (b.physical.teamsPred n) r (literal scale.α n) (b.physical.link n)
    sites (blockWidth (r*n) sites) ((epochCopies S)^epochs scale.τ n*sites) desc

/-- Select the geometry ceiling once, before the field reader or the candidate
word. The resulting receipt installs the actual lowered table of the frozen
signed program at its designated free literal and computes the native stop
and branch-clock share on that same startup arena and free directory. -/
theorem EpochScales.exists_charged_signed_output {extra : ℕ} (cube : FixedCube K)
    (scales : EpochScales S (cube.pred+1) extra) (φ : K →+* F) (q E : ℕ) :
    let g := Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
    ∃ A : ℕ, ∀ {deg Q a₀ b₀ j : ℕ} (b : JointSchedule.{0} scales (E+1) deg Q a₀ b₀ j), 5*(E+2) ≤ deg →
    ∀ adv : ℕ → ℕ, PolynomiallyBounded adv → ∀ c k factor : ℕ, ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let tiles := GridHosts.tileCount axes d
      let T := epochs scales.τ n
      let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
      let copies := TeamScales.width n scales.α
      let R := b.physical.teamsPred n
      NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r
        (b.physical.word n) (R+1) tiles ((fan S)^T*tiles)
        (routingRows (boundaryShape S (d+1) T) cells ((fan S)^T*tiles) ((R+1)*tiles)) ∧
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e) adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n ∧
      ∀ {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
        (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
        (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
        (desc : ℕ) (number : e.Entry → ℕ),
        let dir := b.signedStartupDirectory n desc
        let physical : Directory.Layout := {dir with sites := tiles, entries := (fan S)^T*tiles}
        physical = dir ∧ SignedPacketInputBounds S (d+1) T cells ((R+1)*tiles) (60*logWidth r n) (b.physical.word n)
          (logWidth r n) E A g (Boundary.seedFormat G order position copies) physical rfl number := by
  intro g
  obtain ⟨A,selected⟩ := scales.exists_signed_output_calibration g E 37
  refine ⟨A,?_⟩
  intro deg Q a₀ b₀ j b power adv poly c k factor
  let U := 8*(11920000+1500000+16008100*A+37)
  have installed := b.eventually_install_signed_receipts (aux:=φ ∘ cube.table) (q:=q) cube
    (cube.signedSiteProgram e) adv poly c k factor (4*(E+2)) U (by omega)
  filter_upwards [selected b power,installed] with n checked deploy
  refine ⟨checked.1,deploy,?_⟩
  intro teams time pins link inner Edge G order position desc number dir physical
  let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
  let d := start-1
  have positive : 1 ≤ start := Nat.succ_pos _
  have depth : d+1=start := by dsimp only [d]; omega
  have grid : GridHosts.tileCount axes d=CoverScale.sites (Cube D) start := by
    rw [←depth]
    simp only [GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  refine ⟨?_,checked.2 G order position dir number⟩
  dsimp only [physical,dir,JointSchedule.signedStartupDirectory,freeDirectory]
  rw [show GridHosts.tileCount axes (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n-1) =
    CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch b.ρ n) n) from grid]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveUncheckedCores
section
/-! # Passing private native weights force all original cell guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA.Evaluator RoutingISA.CompactMachine DiagonalTallyCellReports VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D C ns ne np n d blocks b h K s T w order : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (q : Routed (b:=b) (s:=s) owners)
local notation3 "size" => placedSize N state
variable (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (ss : ∀ u,List (AssignedCell (layout u)))

/-- Identify every original finite cell with the actual received owned row
at its native team. The table and the bank include its guessed internal
wires, retained-site staging and addressed path supply. -/
structure OriginalRows where
  /-- Actual local report ordinal at the native owner. -/
  atRow : Fin C → Σ u : Fin T,Fin (ss u).length
  directory : ∀ c, ((ss (atRow c).1).get (atRow c).2).initial=
    FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) c.val (reports c)
  coreBank : ∀ c, ((ss (atRow c).1).get (atRow c).2).pre=
    bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
      (pathSupply N cell edgeID portID owners slot ports q c)
  unsigned : ∀ c,((ss (atRow c).1).get (atRow c).2).initial.SignFree

variable (image : OriginalRows N cell siteID edgeID portID state owners slot ports owner reports q raw ss)
    (ho : ∀ v,owner (siteID v)=(cell v).val) (hin : ∀ v,(state v).program.incoming=incoming N v)
    (schema : ∀ v,(state v).program.Schema) (locality : ∀ v,(state v).program.Local)
    (relative : ∀ v,(state v).program.RelativeBoxes)

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
local notation3 "dir" c => FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) (Fin.val c) (reports c)
local notation3 (prettyPrint := false) "before" c => bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
  (pathSupply N cell edgeID portID owners slot ports q c)

include ho hin schema locality relative in
/-- Failure is preserved on every possible byte suffix at the actual ordinal. -/
theorem OriginalRows.absent_tail (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    ∀ tail,A.initial.guardedObservations (lookup (A.pre++tail))=none := by
  intro j A tail
  change ((ss (image.atRow c).1).get (image.atRow c).2).initial.guardedObservations
    (lookup (((ss (image.atRow c).1).get (image.atRow c).2).pre++tail))=none
  rw [image.directory c,image.coreBank c]
  exact (FinalCell.finite_guarded_tail N cell c siteID edgeID portID owner state (reports c) ho hin schema
    locality relative _ _ _ tail).trans bad

include ho hin schema locality relative in
/-- At a failed original cell no actual clocked validator can return, for
either sign and for any received report digits. -/
theorem OriginalRows.no_return (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    0<w → A.initial.ProfileWidths →
    (∀ x : Fin A.report.tailWidth → Bool,FiniteDiagonal.CellTrace.Copied.FitsClock A.augmented w order A.privateWires
      (A.boundary++List.ofFn x)) →
    ∀ (r : ReportCell (layout j.1)), r.bits.length=A.report.tailWidth → ∀ ret,¬ A.Returns w order r ret := by
  intro j A hw profile clock r len ret
  exact A.no_return (image.unsigned c) (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c bad) hw profile clock r len ret

variable {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {Prefix : Fin T → Type}
    {pub : Fin T → RoutingISA.Arg → Word w} {mem : ∀ u,Prefix u → Memory w}
    {cells : ∀ u a,GeneratedCells gen order (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem cells pre) (z : J.Private)
    (r : NativeReports ss) (physical : J.ReportImage z ss r)

include image physical ho hin schema locality relative in
/-- Recover all original compact guards from the true positive product.
The supplied pin condition is checked by the native control visits before
the report-stage state exists. Failed original cells have zero local weight
on every proposed report, including otherwise valid subtotal headers. -/
theorem OriginalRows.guarded_of_nonzero (pins : Path.Pins N cell slot (rawPath N cell edgeID state owners q raw))
    (weight : J.privateWeight z ≠ 0) : guard q raw := by
  refine ⟨pins,?_⟩
  intro c
  let j := image.atRow c
  let A := (ss j.1).get j.2
  let row := (r j.1).val.get (Fin.cast (assignedRows_length (r j.1)).symm j.2)
  cases obs : (dir c).guardedObservations (lookup (before c)) with
  | some os => exact ⟨os,rfl⟩
  | none =>
    have zero : A.reportWeight row=0 := A.reportWeight_zero (image.unsigned c)
      (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c obs) row
    have nonzero := (Finset.prod_ne_zero_iff.mp weight) (physical.number ⟨j.1,j.2⟩) (Finset.mem_univ _)
    rw [physical.directory,physical.privateBits,physical.external,← List.append_assoc] at nonzero
    exact (nonzero zero).elim

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreReceived
section
/-! # Original private banks at their physical report ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open DiagonalTallyCellReports
open scoped Classical

/-- The owned rows in native visitation order, with their published global cell
numbers. Empty teams and cells with empty bundle inventories are included. -/
structure ReceivedRows {T : ℕ} (layout : Fin T → ReportLayout) (C : ℕ) where
  /-- The physically published compact report rows of each team. -/
  cells : ∀ u, List (ReportCell (layout u))
  /-- The global numeral for every compact team-local ordinal. -/
  order : (Σ u : Fin T, Fin (cells u).length) ≃ Fin C
  number : ∀ u i, ((cells u).get i).number=(order ⟨u,i⟩).val

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "size" => placedSize N state
local notation3 "guessed" c => privateWires N cell size c (raw c)
local notation3 "staged" c => privateStaging N cell size c (raw c)
local notation3 "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)

/-- Native addresses of all report count bits at the team which visits the cell. -/
noncomputable def ReceivedRows.countReports (c : Fin C) : List (List ℕ) :=
  let l := layout (R.order.symm c).1
  countFields (FinalCell.countBase N key progs c.val) l.gadgets l.countWidth

local notation3 "fields" => R.countReports N cell state
local notation3 "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c) (fields c)

/-- Attach the routed supply and the original private bank to the physical row.
The observation payload uses the actual guard result even before acceptance
has been checked. -/
noncomputable def ReceivedRows.assignedAt (u : Fin T) (i : Fin (R.cells u).length) : AssignedCell (layout u) :=
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  FinalCell.assignedReport N key c.val siteID edgeID portID owner progs ((R.cells u).get i)
    ((guessed c) ∘ Fin.cast widths.1) ((staged c) ∘ Fin.cast widths.2.1)
    ((supplied c) ∘ Fin.cast widths.2.2) (bottom c)
    (((initial c).guardedObservations (lookup (originalBank c))).getD [])

local notation3 "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The directory is assembled at the published global number of this very row. -/
theorem ReceivedRows.assignedAt_directory (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).initial=initial (R.order ⟨u,i⟩) := by
  simp only [assignedAt,FinalCell.assignedReport,countReports,Equiv.symm_apply_apply]

/-- The compact validator receives the original guessed, staged and supplied
bits consecutively, with precisely the same ordering under the native numeral. -/
theorem ReceivedRows.assignedAt_pre (u : Fin T) (i : Fin (R.cells u).length) :
    (row u i).pre=originalBank (R.order ⟨u,i⟩) := by
  let c := R.order ⟨u,i⟩
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := (guessed c) ∘ Fin.cast widths.1
  let a := (staged c) ∘ Fin.cast widths.2.1
  let x := (supplied c) ∘ Fin.cast widths.2.2
  change List.ofFn (Fin.append g a) ++ List.ofFn x=originalBank c
  rw [List.ofFn_fin_append,List.append_assoc]
  exact FinalTies.bank_nat N cell c progs (guessed c) (staged c) (supplied c)

/-- A successful original guard supplies the actual observation list in the
received cell, including the case of a successful empty observation list. -/
theorem ReceivedRows.assignedAt_observed (u : Fin T) (i : Fin (R.cells u).length)
    (passed : ∃ os, (initial (R.order ⟨u,i⟩)).guardedObservations
      (lookup (originalBank (R.order ⟨u,i⟩)))=some os) :
    (row u i).initial.guardedObservations (lookup (row u i).pre)=some (row u i).observations := by
  obtain ⟨os,ok⟩ := passed
  rw [R.assignedAt_directory,R.assignedAt_pre,ok]
  change some os=some (((initial (R.order ⟨u,i⟩)).guardedObservations
    (lookup (originalBank (R.order ⟨u,i⟩)))).getD [])
  rw [ok]
  rfl

/-- All physical private assignments on one team, in the visit order of
its frozen report rows. -/
noncomputable def ReceivedRows.assigned (u : Fin T) : List (AssignedCell (layout u)) :=
  List.ofFn (row u)

local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The native report-stage input is exactly the immutable row list on which
the assignment was constructed. -/
theorem ReceivedRows.assigned_report (u : Fin T) :
    (allRows u).map AssignedCell.report=R.cells u := by
  simp [assigned,assignedAt,FinalCell.assignedReport,List.map_ofFn,Function.comp_def]

/-- Every original cell occurs once at its actual local ordinal. This
receipt is defined on arbitrary original banks, including failed guards. -/
noncomputable def OriginalRows.ofReceived (unsigned : ∀ v,(state v).program.SignFree) :
    OriginalRows N cell siteID edgeID portID state owners slot ports owner fields q raw allRows := by
  let ordinal (c : Fin C) : Σ u : Fin T, Fin (allRows u).length :=
    let j := R.order.symm c
    ⟨j.1,Fin.cast (List.length_ofFn (f:=row j.1)).symm j.2⟩
  have dir (c : Fin C) : ((allRows (ordinal c).1).get (ordinal c).2).initial=initial c := by
    let j := R.order.symm c
    have h := R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).initial=initial (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  refine ⟨ordinal,dir,?_,?_⟩
  · intro c
    let j := R.order.symm c
    have h := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
    change (row j.1 j.2).pre=originalBank (R.order j) at h
    rw [show R.order j=c from R.order.apply_symm_apply c] at h
    simpa [ordinal,ReceivedRows.assigned,j] using h
  · intro c
    rw [dir c]
    exact sortedDirectory_signFree N key siteID edgeID portID owner progs c.val (fields c) unsigned

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreDirectories
section
/-! # Enumerating the original cell banks from the compact native report directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open RoutingISA TypedTaskBuilder DiagonalTallyCellReports ReportDirectory Packing.BundleDirectory
open Packing.BottomReports CellSparse
open scoped Classical

variable {T C : ℕ} (layout : Fin T → ReportLayout)
    (d : Fin T → Packing.BundleDirectory.Layout) (rows : Fin T → CellControlRows.Layout)
    (host : ∀ u, Fin (d u).bundles → Fin (d u).cells) (source : ∀ u, Fin (d u).bundles → ReportBundle)
    (prior : Fin T → ℕ → ℕ) (digits : ∀ u, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)
    (team : Fin C → Fin T)
    (size : ∀ u,(rows u).cells=C) (nativeTeam : ∀ u,(rows u).team=u.val)
    (stored : ∀ u (c : Fin C),(rows u).owner (grouped (d u) (host u) (source u) (prior u)) c.val=(team c).val)

local notation3 "middle" u => grouped (d u) (host u) (source u) (prior u)
local notation3 "directory" u => directoryCells (d u) (rows u) (layout u) (host u) (source u) (middle u) (digits u)

theorem atDirectory (u : Fin T) (i : Fin (directory u).length) :
    (directory u).get i = directoryCell (d u) (rows u) (layout u) (host u) (source u)
      (middle u) (digits u) (globalCell (rows u).toLayout (middle u) i.val) :=
  List.get_ofFn _ i

noncomputable def localOrder (u : Fin T) :
    Fin (directory u).length ≃ {c : Fin C // team c=u} := by
  refine (finCongr (List.length_ofFn)).trans ((ownedOrder (rows u).toLayout (middle u)).symm.trans
    (Equiv.subtypeEquiv (finCongr (size u)) ?_))
  intro j
  change (rows u).owner (middle u) j.val=(rows u).team ↔ team (Fin.cast (size u) j)=u
  rw [nativeTeam u,← Fin.val_inj,← stored u (Fin.cast (size u) j)]
  rfl

/-- The actual marker-free grouped directory and compact native owner scan
enumerate every original cell exactly once, using their global cell numbers.
Only the stored owner words and team frame numbers enter this proof. -/
noncomputable def ofDirectories : ReceivedRows layout C where
  cells := fun u => directory u
  order := (Equiv.sigmaCongrRight (localOrder layout d rows host source prior digits team size nativeTeam stored)).trans
    (Equiv.sigmaFiberEquiv team)
  number := by
    intro u i
    have lim : i.val < (rows u).before (middle u) (rows u).cells := by
      simpa only [directoryCells,List.length_ofFn] using i.isLt
    change ((directory u).get i).number=(localOrder layout d rows host source prior digits team size nativeTeam stored u i).val.val
    rw [atDirectory layout d rows host source prior digits u i]
    change globalCell (rows u).toLayout (middle u) i.val=_
    rw [globalCell,dite_eq_left lim]
    rfl

local notation3 "received" => ofDirectories layout d rows host source prior digits team size nativeTeam stored

/-- The grouped native directory presents this cell on its actual owning team. -/
theorem ofDirectories_owner (u : Fin T) (i : Fin ((received).cells u).length) :
    team ((received).order ⟨u,i⟩)=u :=
  (localOrder layout d rows host source prior digits team size nativeTeam stored u i).property

/-- At its global numeral the emitted row has precisely the stable filter of
all original bundle source ordinals, even if the filter is empty. -/
theorem ofDirectories_bundles (u : Fin T) (i : Fin ((received).cells u).length) :
    (((received).cells u).get i).bundles =
      (sourceRows (host u) ((received).order ⟨u,i⟩).val).map (source u) := by
  rw [← (received).number u i]
  change ((directory u).get i).bundles=(sourceRows (host u) ((directory u).get i).number).map (source u)
  rw [atDirectory layout d rows host source prior digits u i]
  rfl

/-- On the actual one-copy physical payload, the stable group has exactly the
marked copy count required by the native private validator. Its uses may be
resampled on any candidate report tape. -/
theorem ofDirectories_useCount (u : Fin T) (i : Fin ((received).cells u).length)
    (bundle : Fin (d u).bundles → Bundle) (body : Fin (d u).bundles → List Factor)
    (bank : Fin (d u).bundles → ℕ → Bool)
    (payload : ∀ j,source u j=physicalBundle (bundle j).header (body j) (bundle j).factors (bank j))
    (tape : ℕ → Bool) (offset : ℕ) :
    ((tapeBundles tape offset (((received).cells u).get i).bundles).map ReportBundle.useCount).sum=
      (((sourceRows (host u) ((received).order ⟨u,i⟩).val).map bundle).map Bundle.useBits).sum := by
  rw [ofDirectories_bundles]
  simp only [tapeBundles_useCount,List.map_map,Function.comp_def,payload,physicalBundle,ReportBundle.useCount,
    positions_length,Bundle.useBits]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedReceivedNumber
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original global number of every received compact ordinal -/

namespace Cube.Physical.NativeAssignments

open DiagonalTallyCellReports

/-- Reindexing an emitted array by its true length recovers the received row number at the
same natural ordinal. -/
theorem ReceivedRows.emittedNumber {T C n : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (size : n=(R.cells u).length) (number : Fin n → Fin C) (global : ℕ → ℕ)
    (read : ∀ j, (number j).val=global j.val)
    (scheduled : ∀ j, number j=R.order ⟨u,Fin.cast size j⟩) :
    ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=global i.val := by
  intro i
  let j := Fin.cast size.symm i
  have ij : Fin.cast size j=i := Fin.ext rfl
  have row := scheduled j
  rw [ij] at row
  exact (R.number u i).trans ((congrArg Fin.val row).symm.trans (read j))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReceivedLedgerOrder
section
/-! # The signed operand order on the actual compact native report table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (owner : Fin C → Fin T) (stored : ∀ j, owner (R.order j) = j.1)

/-- Restrict the joint physical cell enumeration to the records visited by
one processor, in their actual memory order. -/
noncomputable def compactOrder (t : Fin T) :
    Fin (R.cells t).length ≃ {c : Fin C // owner c=t} := Equiv.ofBijective
  (fun i => ⟨R.order ⟨t,i⟩,stored ⟨t,i⟩⟩) (by
    constructor
    · intro i j eqn
      exact heq_iff_eq.mp ((Sigma.mk.inj_iff.mp (R.order.injective (congrArg Subtype.val eqn))).2)
    · rintro ⟨c,owned⟩
      obtain ⟨⟨v,i⟩,sameCell⟩ := R.order.surjective c
      have same : v=t := (stored ⟨v,i⟩).symm.trans ((congrArg owner sameCell).trans owned)
      subst v
      exact ⟨i,Subtype.ext sameCell⟩)

open Crossing Diagonal.CellEntries NativeLedger FiniteEvaluator BorderVNP.Cube.Tally
open scoped Classical

variable {D n d blocks b h K s B H U : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C}
    (tags : N.Tables (Entry (Fin H) (Fin U))) (words : PowerWords (Fin T) (Fin H) (Fin U) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (path : Path N cell n d blocks b h K s)
    (owners : ∀ j, pathCellOwner label team path (R.order j)=j.1)

/-- An order on the sources of a signed team. Cell ordinals come from
its real compact report table and cube ordinals from the signed vertex
scanner on this path. Unary slots have their complete finite enumeration. -/
noncomputable def ledgerOrder (t : Fin T) : Orders tags words label team path t where
  nUse := Fintype.card {i // routedPowerOwner tags words label team path i=t}
  uses := (Fintype.equivFin _).symm
  nCell := (R.cells t).length
  cells := R.compactOrder (pathCellOwner label team path) owners t
  nVertex := (CubeVisits.teamList (chosen b s path.2.2.2.1) blocks (Fin.val ∘ team) t.val).length
  vertices := nativeVertexOrder label team path t

variable {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin T => l) C)

/-- Obtain the descriptor of a global cell at its actual publishing processor and
compact ordinal, including cells that have no private rows. -/
def nativeReport (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  (rc.cells j.1).get j.2

variable (numTags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets)))
    (numWords : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N numTags)
    (hosts : ∀ j, pathCellOwner label team path (rc.order j) = j.1)

/-- The report cells passed to the signed subtotal routine are exactly the
list returned by this processor. The physical vertex ordering operation preserves
this equality. -/
theorem teamReports_native (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      rc.nativeReport = rc.cells t := by
  intro o
  change (List.ofFn fun j => rc.nativeReport (rc.order ⟨t,j⟩))=_
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rc.cells j.1).get j.2
  exact (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans
    (List.ofFn_get (rc.cells t))

/-- The row for a global cell after the native count and use choices were
written onto its owner's actual compact report bank. -/
def reportedWithTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (c : Fin C) : ReportCell l :=
  let j := rc.order.symm c
  let updated := tapeCells (stream j.1) (start j.1) (rc.cells j.1)
  updated.get (Fin.cast (tapeCells_length ..).symm j.2)

/-- A single source array works on every reported word of every team, at the
same report cursor and in the same native cell order as the signed suffix. -/
theorem teamReports_withTape (stream : Fin T → ℕ → Bool) (start : Fin T → ℕ) (t : Fin T) :
    let o := rc.ledgerOrder numTags numWords label team path hosts t
    teamReports numTags numWords label team path t (Orders.withNativeVertices numTags numWords label team path t o)
      (rc.reportedWithTape stream start) = tapeCells (stream t) (start t) (rc.cells t) := by
  intro o
  change (List.ofFn fun j => rc.reportedWithTape stream start (rc.order ⟨t,j⟩))=_
  let rows := fun t => tapeCells (stream t) (start t) (rc.cells t)
  let get (j : (t : Fin T) × Fin (rc.cells t).length) := (rows j.1).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg List.ofFn (funext fun i => congrArg get (rc.order.symm_apply_apply ⟨t,i⟩))).trans ?_
  apply List.ext_getElem
  · exact List.length_ofFn.trans (tapeCells_length ..).symm
  · intro i h h'
    simp only [List.getElem_ofFn]
    rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubePhysicalReportReaders
section
/-! # The native count and use readers that identify a physical path subtotal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize
open scoped Classical

variable {D C n d blocks b h K s T B : ℕ} {P : Type} {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {l : ReportLayout}
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (tags : N.Tables (Entry (Fin l.parameters) (Fin l.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin T) (Fin l.parameters) (Fin l.gadgets) B N tags)
    (label : Fin C → Label (n+1) d) (team : Fin d → Fin T) (a : Path N cell n d blocks b h K s)
    (t : Fin T) (o : Orders tags words label team a t) (reports : Fin C → ReportCell l)
local notation3 (prettyPrint := false) "cs" => teamReports tags words label team a t o reports

/-- The actual passing sparse call of each cell supplies its complete checked
scalar rows in the native numbering and its observed report addresses. -/
structure ReportCellReaders (reports : Fin C → ReportCell l) where
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g, (((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

/-- All operands read from a real signed report table: physical selected-bit
addresses, per-cell scalar counts, and the chronological ownership bijection. -/
structure ReportReaders where
  /-- Pointers of the native unary occurrence at its owning report cursor. -/
  use : PowerSlot (Fin T) (Fin l.parameters) B → UseRead
  /-- The ordered count reader at each physically assigned cell. -/
  cells : ∀ c, CellRead {v : N.Site // cell v=c} l.gadgets
  /-- Native report occurrences in bijection with this team's original numbered powers. -/
  source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t}
  useBit : ∀ i, (use i).bit=words.localUse (pathEdges slot a) (fun _ p => x p.val) i.1 i.2.1 i.2.2
  align : ∀ row, let i := (source row).val
    occurrencePair cs row=(i.2.1.val,if (use i).bit then 2^i.2.2.val else 0)
  siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val =
    (counters (tags v.val (pathEdges slot a v.val) (fun p => x p.val))).2 g
  fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
    l.gadgets l.countWidth
  digits : ∀ c g j,(reports c).counts g j=(cells c).bank
    ((reports c).privateWires+(reports c).supplied+g.val*l.countWidth+j.val)

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0146
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveReportMap
section
/-! # The native received report rows are independent of the original private choices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- Transport assignments between two received directories that agree after
erasing the proposed digits. The actual list of report rows is kept literally. -/
def sameReportAssignments {l : ReportLayout} {cs ds : List (ReportCell l)}
    (same : eraseReportBits cs=eraseReportBits ds) : ReportAssignments cs ≃ ReportAssignments ds where
  toFun x := ⟨x.val,x.property.trans same⟩
  invFun x := ⟨x.val,x.property.trans same.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T w : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (physical : ∀ u,List (ReportCell (layout u))) (same : ∀ u,eraseReportBits (physical u)=eraseReportBits (R.cells u))

local notation3 "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw

/-- The reports indexed by the physical preparation and the reports indexed
by the original core have exactly the same rows, even on a failed original
core and on every malformed report. -/
noncomputable def physicalReportEquiv :
    ((u : Fin T) → ReportAssignments (physical u)) ≃ NativeReports ss :=
  Equiv.piCongrRight fun u => sameReportAssignments ((same u).trans (congrArg eraseReportBits
    (R.assigned_report N cell siteID edgeID portID state owners slot ports owner bottom q raw u)).symm)

local notation3 "E" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw physical same

/-- Both directions keep every proposed physical byte and its immutable cell
header at the same team and native ordinal. -/
theorem physicalReportEquiv_rows (r : (u : Fin T) → ReportAssignments (physical u)) (u : Fin T) :
    ((E r) u).val=(r u).val := rfl

theorem physicalReportEquiv_symm_rows (r : NativeReports ss) (u : Fin T) :
    (((E).symm r) u).val=(r u).val := rfl

/-- Read the chronological physical report choices and the resulting cell
images on an arbitrary original-core-indexed assignment through the actual
native report-return bijection. -/
theorem physicalReportEquiv_return (u : Fin T) {pub : Arg → Word w} {mem : Memory w} {cursor : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub mem (physical u) cursor description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (r : NativeReports ss) :
    let z := assignedReportReturnEquiv seed mac reg ((E).symm r u)
    TraceOK z.val.1 (reportBits (r u).val) z.val.1.length ∧
      readings z.val.2.2=Function.update (cellImages (r u).val cursor (readings mem))
        ((layout u).frame+35) (cellOperands (r u).val cursor).length :=
  assignedReportReturnEquiv_spec seed mac reg ((E).symm r u)

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSourceReceivedRows
section
/-! # Global cell order of the report rows fixed by a routed cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Cube.Physical.NativeAssignments

variable {C T J : ℕ} (layout : Fin T → ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : Fin C → Fin T) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin C,who c.val=(team c).val) (bank supply privateWidth : ℕ → ℕ)
    (digits : ∀ u : Fin T, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)

abbrev owned (u : Fin T) := (List.range C).filter fun c => decide (who c=u.val)

def ownedMembership (u : Fin T) :
    {j : ℕ // j ∈ owned (C:=C) who u} ≃ {c : Fin C // team c=u} where
  toFun j := by
    have h := List.mem_filter.mp j.property
    let c : Fin C := ⟨j.val,List.mem_range.mp h.1⟩
    exact ⟨c,Fin.ext ((assigned c).symm.trans (of_decide_eq_true h.2))⟩
  invFun c := ⟨c.val.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.val.isLt,
    decide_eq_true ((assigned c.val).trans (congrArg Fin.val c.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation3 (prettyPrint := false) "issued(" u ")" => sourceCells (layout u) home payload (Fin.val u) who bank supply privateWidth (digits u)

noncomputable def sourceLocalOrder (u : Fin T) :
    Fin (issued(u)).length ≃ {c : Fin C // team c=u} :=
  (finCongr (List.length_map _)).trans ((List.Nodup.getEquiv (owned (C:=C) who u) (List.Nodup.filter _ List.nodup_range)).trans
    (ownedMembership team who assigned u))

/-- A fixed filtered report directory already indexes every cell exactly once,
in its selected owner's original ordinal order. The equivalence also covers
empty teams and cells containing zero bundles. -/
noncomputable def receivedSourceRows : ReceivedRows layout C where
  cells u := issued(u)
  order := (Equiv.sigmaCongrRight (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits)).trans
    (Equiv.sigmaFiberEquiv team)
  number u i := by
    change ((issued(u)).get i).number = (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).val.val
    let f := sourceCell (layout u) home payload bank supply privateWidth (digits u)
    have bound : i.val < ((owned (C := C) who u).map f).length := i.isLt
    exact congrArg ReportCell.number (List.getElem_map f (l := owned (C := C) who u) (h := bound))

/-- The owner computed from the selected cube coordinates agrees with the
team indexing each of these globally numbered source rows. -/
theorem receivedSourceRows_owner (u : Fin T)
    (i : Fin ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).cells u).length) :
    team ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).order ⟨u,i⟩)=u :=
  (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).property

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b := ar.b) (s := ar.s) owners)

/-- The seeded cube's report directory, before any private bank, per-cell
report or global subtotal is sampled. Its team rows are exactly those
decoded by the actual routed preparation equivalence. -/
noncomputable def routedReceivedRows : ReceivedRows charts ar.cells :=
  receivedSourceRows charts home bodies (fun c => owners q.1 (label c (chosen ar.b ar.s q.1)))
    (routedOwnerWord ar owners label q) (routedOwnerWord_at ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ _ => false)

omit [Fintype P] in
theorem routedReceivedRows_cells (u : Fin (R+1)) :
    (routedReceivedRows ar owners label charts home bodies supplied wires q).cells u =
      (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).cells q u := rfl

/-- Regroup the report returns over all actual teams on this routed selector
as the reports of these very same source cells. -/
def routedReportAssignments :
    (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).actual q ≃
    ((u : Fin (R+1)) → ReportAssignments ((routedReceivedRows ar owners label charts home bodies supplied wires q).cells u)) :=
  Equiv.refl _

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedReportProposals
section
/-! # The report proposal on a routed selection and all its receiving teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- A routed source selection satisfying the endpoint tests, together with its
original report assignment on every team. -/
abbrev SourceReports.Proposals {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (source : SourceReports ar owners) :=
  (q : Subtype source.pins) × source.actual q.val

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

local notation3 (prettyPrint := false) "dataRows" =>
  routedSourceReports ar N cell owners slot label charts home bodies supplied wires
local notation3 (prettyPrint := false) "received(" z ")" =>
  routedReceivedRows ar owners label charts home bodies supplied wires z
local notation3 (prettyPrint := false) "pinned" =>
  {v : Routed (b:=ar.b) (s:=ar.s) owners // RoutedPins N cell owners slot v}
local notation3 (prettyPrint := false) "ownerRows" =>
  (v : pinned) × ((u : Fin (R+1)) → ReportAssignments ((received(v.val)).cells u))

/-- The original pinned selection and its issued reports are exactly the same
selection with the received assignments on each team's own cell list. -/
def routedReportProposals : (dataRows).Proposals ≃ ownerRows := Equiv.refl _

omit [Fintype P] in
/-- Restoring a receiver's proposal gives the original layout, cells and
assignment at the chosen team. -/
theorem routedReportProposals_key (z : ownerRows) (u : Fin (R+1)) :
    let before := (routedReportProposals ar N cell owners slot label charts home bodies supplied wires).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨charts u,(received(z.1.val)).cells u,z.2 u⟩ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparseReportOrdinals
section
/-! # The signed receiving-cell roster at the real fragment bucket output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder


/-- Changing the physical layout type or sampling new digits preserves the complete
ordered list of global cell numbers in the received directory. -/
theorem SameReportCells.numbers {l l' : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell l')}
    (h : SameReportCells cs ds) : cs.map ReportCell.number=ds.map ReportCell.number := by
  obtain ⟨rfl,same⟩ := h
  have ids (xs : List (ReportCell l)) : (eraseReportBits xs).map ReportCell.number=xs.map ReportCell.number :=
    tape_map (fun _ => false) _ (fun _ _ => rfl) xs 0
  exact (ids cs).symm.trans ((congrArg (List.map ReportCell.number) same).trans (ids ds))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem Visits.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

/-- If the original source lists these real cells in increasing global order,
each returned sparse row is the original cell with exactly that local ordinal. -/
theorem emitted_roster_order {label : ReportLayout} {cs : List (ReportCell label)}
    (rows : CellControlRows.Layout) (mem who : ℕ → ℕ) (C u : ℕ)
    (size : rows.cells=C) (processor : rows.team=u)
    (owners : ∀ c : Fin C, rows.owner mem c.val=who c.val)
    (listed : cs.map ReportCell.number=(List.range C).filter (fun c => decide (who c=u))) :
    ∃ roster : rows.before mem C=cs.length,
      ∀ i : Fin (rows.before mem C), (cs.get (Fin.cast roster i)).number=globalCell rows.toLayout mem i.val := by
  let ids := List.ofFn fun i : Fin (rows.before mem C) => globalCell rows.toLayout mem i.val
  have ord : ids=cs.map ReportCell.number := by
    rw [listed]
    have physical := globalCell_prefix rows.toLayout mem rows.cells le_rfl
    rw [size] at physical
    refine physical.trans ?_
    apply List.filter_congr
    intro c hc
    rw [owners ⟨c,List.mem_range.mp hc⟩,processor]
  have roster : rows.before mem C=cs.length := by simpa only [ids,List.length_ofFn,List.length_map] using congrArg List.length ord
  refine ⟨roster,fun i => ?_⟩
  have same := List.getElem_of_eq ord (i:=i.val) (by simpa only [ids,List.length_ofFn] using i.isLt)
  simpa only [ids,List.getElem_ofFn,List.getElem_map,List.get_eq_getElem,Fin.val_cast,Fin.eta] using same.symm


open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports.ReportDirectory

/-- The global identifier in the routed received roster equals the task builder's
cell at that compact ordinal. The first cast reindexes the actual scanner's
physical cells and the second one those of the selected source history. -/
theorem routed_emitted_ordinals {R bundles : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Cube.Label (ar.n+1) ar.header.d) (charts : Fin (R+1) → ReportLayout)
    (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle) (supply wire : ℕ → ℕ)
    (q : Routed (b:=ar.b) (s:=ar.s) owners) (u : Fin (R+1)) (rows : CellControlRows.Layout) (mem : ℕ → ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) :
    let issued := routedReceivedRows ar owners label charts home bodies supply wire q
    SameReportCells cs (issued.cells u) → rows.cells=ar.cells → rows.team=u.val →
    (∀ c : Fin ar.cells, rows.owner mem c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val) →
    ∃ physical : rows.before mem ar.cells=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin (rows.before mem ar.cells), (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell rows.toLayout mem i.val := by
  intro issued same size processor stored
  let who := routedOwnerWord ar owners label q
  have named : (issued.cells u).map ReportCell.number=(List.range ar.cells).filter (fun c => decide (who c=u.val)) := by
    change (((List.range ar.cells).filter _).map _).map _=_
    simp only [List.map_map,Function.comp_def,sourceCell]
    exact List.map_id _
  have names : ∀ c : Fin ar.cells, rows.owner mem c.val=who c.val :=
    fun c => (stored c).trans (routedOwnerWord_at ar owners label q c).symm
  obtain ⟨roster,pos⟩ := emitted_roster_order rows mem who ar.cells u.val size processor names named
  have len : cs.length=(issued.cells u).length := by simpa only [List.length_map] using congrArg List.length same.numbers
  refine ⟨roster.trans len.symm,len,fun i => ?_⟩
  exact ((issued.number u (Fin.cast roster i)).symm.trans (pos i))

/-- On a genuine physical report and stable fragment return, the received
selector's ordered cells are the actual sparse tasks. Only the original
owner word from the public owned scan is needed to recover their order. -/
theorem Visits.routed_roster_on_emission {R J : ℕ} (u : Fin (R+1)) (axis : Fin (a.cube.n+1))
    (owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bodies : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (route : Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (owners route.1 (label c (chosen a.cube.b a.cube.s route.1))).val)
    (teamIndex : team=u.val) :
    let issued := routedReceivedRows a.cube owners label charts home bodies supply wire route
    let count := (cols).before (readings e.output) a.cube.cells
    SameReportCells cs (issued.cells u) →
    ∃ physical : count=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin count, (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell (cols).toLayout (readings e.output) i.val := by
  intro issued count same
  let who := routedOwnerWord a.cube owners label route
  have kept := V.owners_at_emission a owner header axis room position ready seed alloc e ptr who
    (fun c => (source c).trans (routedOwnerWord_at a.cube owners label route c).symm)
  exact routed_emitted_ordinals a.cube owners label charts home bodies supply wire route u (cols) (readings e.output)
    cs same rfl teamIndex (fun c => (kept c).trans (routedOwnerWord_at a.cube owners label route c))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Ownership after a fragment emission on a report-only suffix -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    (V : ReportsThrough pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem ReportsThrough.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings m))
    (ready : OpenSuffix.Ready H head (readings m) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings m (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings m) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedOriginalVisits
section
/-! # Original cell numbers are independent of every guessed report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports

/-- Recover the physical original-cell occurrence from its semantic row number. -/
theorem SameReportCells.originalVisit {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (number : ℕ) (found : ∃ d∈ds, d.number=number) :
    ∃ c∈cs, number=c.number := by
  have stored : number∈ds.map ReportCell.number := List.mem_map.mpr found
  rw [←same.numbers] at stored
  obtain ⟨c,hc,equal⟩ := List.mem_map.mp stored
  exact ⟨c,hc,equal.symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMatchedOriginalBundles
section
/-! # Original deliveries retained by a matching report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transfer the delivered original words and their room from the actual
sampled report to matching owner rows, including rows restored from the
packet's cell labels. -/
theorem SameReportCells.originalBundles {C sites w description : ℕ}
    {observed chosen : ReportLayout} {cells : List (ReportCell observed)} {reports : List (ReportCell chosen)}
    {host : Fin sites → Fin C} {header : Fin sites → BundleHeader}
    {payload factors : Fin sites → List CellSparse.Factor} {bits : Fin sites → ℕ → Bool} {ram : ℕ → ℕ}
    (same : SameReportCells cells reports)
    (received : ∀ j, (∃ c∈cells, (host j).val=c.number) →
      (physicalBundle (header j) (payload j) (factors j) (bits j)).delivered observed description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (bits j)).SiteRoom observed w description) :
    ∀ j, (∃ c∈reports, c.number=(host j).val) →
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).delivered chosen description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).SiteRoom chosen w description := by
  obtain ⟨layout,rows⟩ := same
  subst chosen
  intro j visited
  have actual := (show SameReportCells cells reports from ⟨rfl,rows⟩).originalVisit _ visited
  obtain ⟨word,room⟩ := received j actual
  exact ⟨word,room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
section
/-! # Owners on the actual sparse emitter after the public greedy schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment RoutingISA.LocalRow

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports


variable {r : ℕ} {A : Type} [Fintype A]
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {group : Fin a.cube.header.d → Fin (r+1)}
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
local notation3 (prettyPrint := false) "choiceOwners" => greedyOwner r a.cube.b a.cube.s label recv incoming

/-- Pass directly from the actual public schedule and the observed returned
ownership to the original global rows of this particular sparse emitter.
The two scheduler memories enter only through their certified owner words. -/
theorem Visits.scheduledOwners_at_emission
    {family : TeamRows.Returns (Fin (r+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) choiceOwners}
    (observed : ObservedOwned a.cube decl group family choiceOwners rowBits assignment)
    {prof assigned : ℕ → ℕ}
    (schedule : GroupWeights.ScheduleResult (weightLayout a.cube head decl.1.val) (teamLayout a.cube r) prof assigned)
    (image : GroupWeights.PhysicalImage (weightLayout a.cube head decl.1.val) prof a.cube.header.blocks
      a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c decl.1)).val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=ScheduleClock.scheduledCellOwner a.cube decl label assigned c := by
  let who (i : ℕ) := if h : i<a.cube.cells then (group (label ⟨i,h⟩ decl.1)).val else 0
  have real := V.owners_at_emission a owner header decl.1 room position ready seed alloc e ptr who
    (fun c => (source c).trans (by simp only [who,dite_eq_left c.isLt]))
  have legal : passesLengths a.cube.b a.cube.s assignment.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  intro c
  have selected := (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c decl.1)).trans
    (congrArg (fun h => (h (label c decl.1)).val) observed.allocation)
  have localOwner := real c
  simp only [who,dite_eq_left c.isLt] at localOwner
  exact localOwner.trans selected.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedCallRows
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reading the routed source row through its actual global call ordinal -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- All fields of an original routed cell are fixed by its actual global
ordinal, including its empty initial report digits and exact per-cell sidecars. -/
theorem routedReceivedRow (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    ((routed).cells u).get i =
      sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false) ((routed).order ⟨u,i⟩).val := by
  let old := ((routed).cells u).get i
  let src := sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false)
  have mem := List.get_mem ((routed).cells u) i
  change old ∈ ((List.range ar.cells).filter fun c => decide (routedOwnerWord ar owners label q c=u.val)).map src at mem
  obtain ⟨n,_,e⟩ := List.mem_map.mp mem
  have key : n=((routed).order ⟨u,i⟩).val :=
    (congrArg ReportCell.number e).trans ((routed).number u i)
  exact e.symm.trans (congrArg src key)

/-- An actual post-builder owner table for the selected cube gives an occupied
dispatch entry for every source row of the native preparing equivalence. -/
theorem routedDispatch {w n : ℕ} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {gen : Fragment IO}
    (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u,(S u).Prefix) (calls : ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,calls,ar.cells⟩ (PositiveTeam.ownerWord own))
    (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    let c := (routed).order ⟨u,i⟩
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro c f
  have owns := receivedSourceRows_owner charts home bodies own (routedOwnerWord ar owners label q)
    (routedOwnerWord_at ar owners label q) bank supplied wires (fun _ _ _ _ => false) u i
  have word := (table u).atRow c.val c.isLt
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt] at word
  have same : f=⟨u.val,calls,ar.cells⟩ := (table u).frame
  rw [same]
  exact ⟨c.isLt,word.trans (congrArg Fin.val owns)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
section
namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original cell coordinates of every proposed signed report on the routed word packet -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- Choosing any report count or use-bit tape retains its original global
number, external address and width of the supplied part of that cell. -/
theorem routedProposedCoordinates (u : Fin (R+1)) (rows : ReportAssignments ((routed).cells u))
    (i : Fin ((routed).cells u).length) :
    let r := rows.val.get (Fin.cast rows.length.symm i)
    let c := (routed).order ⟨u,i⟩
    r.number=c.val ∧ r.external=ar.cellBank+c.val*ar.cellStride ∧ r.supplied=supplied c.val := by
  intro r c
  let fields (row : ReportCell (charts u)) := (row.number,row.external,row.supplied)
  have captured := congrArg fields (rows.row_eq i)
  have fixed := congrArg fields (routedReceivedRow ar owners label charts home bodies supplied wires q u i)
  have eq : fields r=(c.val,ar.cellBank+c.val*ar.cellStride,supplied c.val) := captured.trans fixed
  exact ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq,congrArg (fun x => x.2.2) eq⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEmittedOwnerTable
section
/-! # The real call owner table after the emitted sparse and typed arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open CellDispatch ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- All global owners selected by the physical scanner survive the genuine fragment, supplemental,
compressed and typed task writers. The intermediate owner table and the produced roster use the
same chronological fragment return for the very same prefix. -/
theorem Visits.ownerTable_after_emission {teams : ℕ} (who : Fin a.cube.cells → Fin teams)
    (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    e.output=parts.1.val.2.2 → ∀ (packet : SparseCallInput pub parts.2.1.val.2.2),
      ProducedRoster a cols (readings e.output) placed geom extra packet →
      OwnerTable pub (visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
        (PositiveTeam.ownerWord who) := by
  intro parts banked packet produced
  have observed := V.owners_at_emission a owner header axis room position ready seed alloc e ptr (PositiveTeam.ownerWord who)
    (fun c => (source c).trans (by simp only [PositiveTeam.ownerWord, dite_eq_left c.isLt]))
  rw [banked] at observed produced
  have roster := ownerTable_on_arguments V.arguments (cols) a ctl placed geom extra packet rfl
    produced.fields produced.room produced.span produced.frameLow.1 produced.frameLow.2
    produced.callsHigh.1 produced.callsHigh.2 produced.merge produced.count produced.layout
    produced.globals produced.widths produced.early rfl le_rfl
  rw [visitsEquiv_outState id pub mac V]
  exact ⟨roster.frame,fun i hi => (roster.atRow i hi).trans (observed ⟨i,hi⟩)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0149
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCoreSound
section
/-! # Soundness on every physically assigned row before the private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellMacro.Generator
open RoutingISA.Evaluator DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T dim digits word input : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (v : PinnedRaw (s:=s) N cell state owners slot)
    {id : TableEntry n b h K s → ℕ} {gen : Fragment IO} (A : UncheckedCandidate id gen input word T dim digits)
    (R : ReceivedRows A.layout C)
    (same : A.assigned = R.assigned N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2)
    (stored : ∀ x, owner (siteID x)=(cell x).val)
    (schema : ∀ x, (state x).program.Schema) (locality : ∀ x, (state x).birth.Local)
    (relative : ∀ x, (state x).program.RelativeBoxes) (sign : ∀ x, (state x).program.SignFree)

include same stored schema locality relative sign in
/-- A nonzero product on arbitrary proposed report/tally fields forces every
original signed directory to have passed. Only the actual received-cell order
is required, and the hypothesis holds before the local reports have been
screened. Both endpoint padding tests come from the stored routed assignment. -/
theorem ReceivedRows.guarded_of_privateWeight (r : NativeReports A.assigned) (claim : Fin (T*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) v.1.val v.2 := by
  have rows : OriginalRows N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state)
      v.1.val v.2 A.assigned := by
    rw [same]
    exact OriginalRows.ofReceived R N cell siteID edgeID portID state owners slot ports owner bottom v.1.val v.2 sign
  exact OriginalRows.guarded_of_nonzero N cell siteID edgeID portID state owners slot ports owner
    (R.countReports N cell state) v.1.val v.2 A.assigned rows stored (fun x => (state x).size) schema
    (fun x => (state x).retention.locality (locality x)) relative
    (A.joined r claim (A.candidate r claim).1) (A.candidate r claim).2 r (A.image r claim)
    ((routedPins_iff N cell edgeID state owners slot v.1.val v.2).mp v.1.property) weight

section

variable {N} {teamsPred : ℕ} (B : CoreDirectory N n d blocks b h K teamsPred)
    (pin : Ports bits) (reportedOwner : Fin B.siteRows → ℕ) (originalBundles : Fin B.cells → List Bundle)
    (physical : ∀ x, reportedOwner (B.siteID x) = (B.cell x).val)
    (legal : ∀ x, (B.programs x).birth.Local ∧ (B.programs x).program.Schema ∧
      (B.programs x).program.RelativeBoxes ∧ (B.programs x).program.SignFree)

include physical in
/-- The normalized source guard and the received guard have identical
acceptance on every proposed private bank, before checking its report. -/
theorem CoreDirectory.guard_iff_received (v : B.Route s × B.Bank) (reports : Fin B.cells → List (List ℕ)) :
    B.Guard pin v ↔ GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner reports v.1.val v.2 :=
  guardedCores_congr_occupied N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    B.owner reportedOwner (fun x => (B.owner_site x).trans (physical x).symm)
    (fun _ => []) reports v.1.val v.2

include physical legal in
/-- A native nonzero product on the physically received rows forces the
fixed source guard, even if an empty published owner row was malformed or
the visiting team's count-field addresses depended on its chosen schedule. -/
theorem CoreDirectory.receivedSound (v : B.Route s × B.Bank)
    (A : UncheckedCandidate id gen input word (teamsPred+1) dim digits)
    (R : ReceivedRows A.layout B.cells)
    (same : A.assigned = R.assigned N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
      pin reportedOwner originalBundles v.1.val v.2)
    (r : NativeReports A.assigned) (claim : Fin ((teamsPred+1)*dim*digits) → Bool)
    (weight : (A.joined r claim (A.candidate r claim).1).privateWeight (A.candidate r claim).2 ≠ 0) : B.Guard pin v := by
  have actual := R.guarded_of_privateWeight N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin
    reportedOwner originalBundles v A same physical (fun x => (legal x).2.1) (fun x => (legal x).1)
    (fun x => (legal x).2.2.1) (fun x => (legal x).2.2.2) r claim weight
  exact (B.guard_iff_received pin reportedOwner physical v (R.countReports N B.cell B.programs)).mpr actual

end

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCoreTerminal
section
/-! # The published cell directory and the source used by the signed path decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellSparse.Packet
open RoutingISA.CompactMachine SparseExterior

variable {D n d blocks b h K teams slots : ℕ} {P Orig : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) (fs : Orig → List Factor)
    (header : ℕ) (places : Fin (B.cells+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places geometry) (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout) (c : Fin B.cells)

local notation3 (prettyPrint := false) "sites" => fun v => (B.programs v).program
local notation3 (prettyPrint := false) "home" => fun v => (B.cell v).val
local notation3 (prettyPrint := false) "counts" => countFields (FinalCell.countBase N home sites c.val) layout.gadgets layout.countWidth

include shape occupied
/-- Private wiring and the whole sorted sparse directory of a genuine cell of
the returned placement. The floor between the used cells and the spare row is
the same one used by the native ownership scan. -/
theorem CoreDirectory.placedAtReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    : (places c.castSucc).directory = FinalCell.directory parsedOwner N home B.siteID B.edgeID B.portID sites c.val counts ∧
      (places c.castSucc).privateWires=FinalCell.privateBits N home sites c.val := by
  let placed := places c.castSucc
  have emitted : placed.directory=(geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (placed.boxes.map (Source.factors placed.factors)) placed.rows placed.reports =
      CellSparse.Directory.mk ((geometry.cellBoxes c.castSucc).map (Source.factors fs)) (geometry.cellRecords c.castSucc)
        (geometry.reports c.castSucc)
    simp only [placed,shape.boxes,shape.records,shape.reports,body]
  have merged := emitted.trans published
  rw [reported] at merged
  have owners := FinalCell.directory_congr_occupied N home B.siteID B.edgeID B.portID sites
    parsedOwner publishedOwner occupied c.val counts
  exact ⟨merged.trans owners.symm,(shape.privateWires c.castSucc).trans wires⟩

/-- Read a real cell of the published terminal (before the spare row) on its
native allocation. Only occupied site ordinals affect the directory; guessed
subtotal and use bits can be arbitrary. -/
theorem CoreDirectory.logicalReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    (report : ReportCell layout) (cursor : LocalReportCursor) (field : Field) (supply : List Bool)
    (bytes : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring (FinalCell.cellInput N home B.siteID B.edgeID B.portID parsedOwner sites c.val
        layout.gadgets layout.countWidth (supply++report.bits)) (bindingRows report.bundles cursor) := by
  obtain ⟨live,pw⟩ := B.placedAtReceivedCell geometry fs header places shape parsedOwner publishedOwner occupied layout c
    body wires reported published
  change CellInput.mk (BottomReports.appendRows (places c.castSucc).directory _) (places c.castSucc).privateWires field.values = _
  rw [live,pw,bytes]
  rfl

end Cube.Physical.NativeAssignments

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- A true native geometry publication yields one common pair of marker tables
for all owned cells. For every genuine cell the directory and width agree with
the signed core used by the path decoder, on this same reached memory. -/
theorem CoreDirectory.nativePublishedRows
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc)) :
    ∃ hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p,
    ∃ hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk,
      let places := atRanges (dest := dest) (H := header) geometry ptr hf hs ram slot fs ext scratch burst bytes
      (∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c).val))) ram) ∧
      ∀ c : Fin B.cells,
        (places c.castSucc).directory = FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (countFields
            (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
        (places c.castSucc).privateWires = FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  obtain ⟨hf,hs,shape,mem⟩ := publication.places geometry ptr ram slot fs ext scratch burst bytes address
  refine ⟨hf,hs,mem,fun c => ?_⟩
  exact B.placedAtReceivedCell geometry fs header _ shape parsedOwner publishedOwner occupied layout c rfl
    (returned c).1.1 (returned c).1.2 ((returned c).2 (fun _ => 0) 0 0 0 0 0 [])

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedCallPlacement
section
/-! # Actual sparse placement at every selected global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- Read the returned directory at exactly the total global lookup used by the
sparse producer. The published start and stop markers supplied by the native
geometry are the addresses of the same placed packet. -/
theorem CoreDirectory.nativeCallPlacement
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc))
    (hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p)
    (hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk)
    (c : Fin B.cells) :
    let rows := atRanges (dest:=dest) (H:=header) geometry ptr hf hs ram slot fs ext scratch burst bytes
    let pl := Terminal.placeAt rows c.val
    CellMemory pl (pl.publicBase+((Supplement.prefixParts pl).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c.castSucc).val))) ram ∧
    pl.directory=FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
      (fun v => (B.programs v).program) c.val (countFields
        (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val)
        layout.gadgets layout.countWidth) ∧
    pl.privateWires=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  intro rows pl
  obtain ⟨_,_,read,shape⟩ := B.nativePublishedRows geometry ptr args ram publication slot fs ext scratch burst bytes
    address parsedOwner publishedOwner occupied layout returned
  have same : pl = rows c.castSucc := congrArg rows (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [same]
  exact ⟨read _,shape c⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedScale
section
/-! # Joint size of signed reports, compact compiler operands and actual sewn rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The scalar cap for the full signed directory, after adding its actual
zero and equality intervals to the complete named history. -/
def signedMarkedLimit (copies initialCap coefficient mass : ℕ) :=
  max (max 2 (max copies initialCap)) (max (coefficient*(mass+1)) (max 1 (15*mass)))

/-- The joint source range used by the physically prepared report array. -/
structure SignedReceivedScale (M ext w gadgets mass low Z digitBound : ℕ) : Prop where
  program : 1042*mass ≤ M
  publicWord : 0 < w
  wordFit : w ≤ M
  digitFit : M < 2^w
  gadgetsFit : gadgets ≤ M+1
  space : 3*M+gadgets*w ≤ ext
  digits : w ≤ digitBound
  marked : 3*M+Z ≤ 4*(M+ext+1)^3
  relative : low ≤ 4*(M+ext+1)^3

set_option maxHeartbeats 1000000 in
/-- The physical word width, private checker, actual tilted grid and shared
subtotal layout work at one length threshold before any chart or wire assignment. -/
theorem JointSchedule.eventually_signed_received_scale (b : JointSchedule s (E+1) deg Q A B j)
    (header gadgets : ℕ) (large : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let K₀ := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let copies := TeamScales.width n s.α
      let mass := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
      let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets
        mass (max (tableLimit e) (max 8 K₀)) (signedMarkedLimit copies K₀ C₀ mass) ((logWidth r n+1)^(E+2)) := by
  let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let g := max gadgets (max 8 (tableLimit e))
  filter_upwards [b.eventually_signed_program_mass header 1042,b.eventually_signed_report_room g C₀ large] with n charge room
  intro r d axes K₀ copies mass C
  let M := TeamScales.width n (1/5)
  let ext := TeamScales.width n (1/4)
  let w := b.physical.word n
  have hm : mass≤M := (Nat.le_mul_of_pos_left _ (by decide : 0<1042)).trans charge
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have init : initialMass (D:=D) n r d copies header ≤ mass := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have seed := SeedPlan.seedScalar_le_mass (D:=D) (n:=n) (r:=r) (d:=d) (copies:=copies) (headerFactor:=header)
  change max 2 (max copies (max K₀ (2*copies*K₀))) ≤ _ at seed
  have src : max 2 (max copies K₀) ≤ M :=
    (max_le_max_left _ (max_le_max_left _ (le_max_left ..))).trans (seed.trans (init.trans hm))
  obtain ⟨hw,word,digit,fit,space,digits,marked⟩ := room
  have gadgetsFit : gadgets≤g := le_max_left ..
  have columns : max 8 (tableLimit e) ≤ g := le_max_right ..
  refine ⟨charge,hw,word,digit,gadgetsFit.trans fit,?_,digits,?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right w gadgetsFit) _).trans space
  · exact marked mass (max 2 (max copies K₀)) (signedMarkedLimit copies K₀ C mass) hm src le_rfl
  · change max (tableLimit e) (max 8 K₀) ≤ 4*(M+ext+1)^3
    have basis : M+1 ≤ 4*(M+ext+1)^3 := by nlinarith [Nat.zero_le (M^2*ext),Nat.zero_le (M*ext^2)]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalGridReportRoom
section
/-! # Length bounds for every marked report on the chosen signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized
open scoped Classical

universe u

section
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- One cutoff fits all numbered grammar marks and all their binary places.
It depends only on the chosen schedule, before the chart, its reader or a route
has been selected. -/
theorem JointSchedule.eventually_gridMarkWidths (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,eventually_ge_atTop 1] with n lengths words hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (k+1)
  let size := stretch b.σ (k+1)
  let h := pairedTableParameters (k+1) size
  have hr : 1 ≤ r := stretch_one ..
  have sizeLe : size ≤ r := by
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans lengths.replication)
  have degree := assigned_degree_polynomial 1 r k size hr (by omega)
    (sizeLe.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (Nat.le_succ _)))
  have bits : 0 < 2^Nat.clog 2 (r*(2*k+1)+1)-1 := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*k+1)+1)
    have pos : 0 < r*(2*k+1) := Nat.mul_pos hr (Nat.succ_pos (2*k))
    omega
  have capped : h ≤ batchDegree 1 h r k := by
    simpa only [batchDegree,one_mul] using Nat.le_mul_of_pos_right h bits
  exact ⟨(capped.trans (degree.trans_lt words.2.2.1).le),hr,words.1⟩

end

open Cover Epoch Packing Packing.DeckGrid Packing.Inherited
open PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E d Q A B j : ℕ}
    (cube : FixedCube K) {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scales (E+1) d Q A B j) (header n : ℕ)

/-- Space and digit widths of the actual receipt directory on the selected
batch, with its original deck depth, copies and chronological compiler mass. -/
abbrev GridReportScaleAt : Prop :=
  let r := stretch b.ρ n
  let depth := CoverScale.initialDepth (Epoch.Cube D) r n-1
  let axes := Fintype.card (Epoch.Cube D)
  let capacity := seedBoxCapacity n r axes depth (Fintype.card (Direction axes))
  let copies := TeamScales.width n scales.α
  let mass := S.publicProgramFactor^epochs scales.τ n*initialMass (D:=D) n r depth copies header
  let coefficient := (birthWordCoefficient G+8)*(BankCharges.bound G+1)*(S.populationFactor+2)
  let gadgets := Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets mass
    (max (tableLimit G) (max 8 capacity)) (signedMarkedLimit copies capacity coefficient mass)
    ((logWidth r n+1)^(E+2))

/-- On the same scheduled lengths, the enlarged phase degree bounds the true
received reports before any reader, table, route or assignment is chosen. -/
theorem JointSchedule.eventually_gridReportScale :
    ∀ᶠ n : ℕ in atTop, E+2 ≤ d → GridReportScaleAt cube b header n := by
  by_cases h : E+2 ≤ d
  · filter_upwards [b.eventually_signed_received_scale header
      (Fintype.card (G.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) h] with n fits
    exact fun _ => fits
  · exact Filter.Eventually.of_forall (fun _ good => (h good).elim)

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportUseReadback
section
/-! # The checked source bundles on the actual all-team report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports Packing.BundleDirectory CellSparse


variable {T C n w : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)

/-- The count and use stream at a published global ordinal begins after every
earlier cell of its team. The same formula applies to each proposed report tape. -/
theorem reportedWithTape_at (t : Fin T) (i : Fin (R.cells t).length) :
    R.reportedWithTape tape start (R.order ⟨t,i⟩) =
      ((R.cells t).get i).withTape (tape t) (start t+(((R.cells t).take i.val).map ReportCell.tailWidth).sum) := by
  let get (j : (t : Fin T) × Fin (R.cells t).length) := (tapeCells (tape j.1) (start j.1) (R.cells j.1)).get
    (Fin.cast (tapeCells_length ..).symm j.2)
  exact (congrArg get (R.order.symm_apply_apply ⟨t,i⟩)).trans (tapeCells_get (tape t) (start t) (R.cells t) i)

variable (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret, (assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)
    {J : ℕ} (host : Fin J → Fin C) (bundles : Fin J → Bundle) (body : Fin J → List Factor)
    (before : Fin J → ℕ → Bool)
    (placed : ∀ j, (assigned j).bundles=(sourceRows host (R.order j).val).map bundles)
    (published : ∀ j,(assigned j).report.bundles=(sourceRows host (R.order j).val).map fun t =>
        physicalBundle (bundles t).header (body t) (bundles t).factors (before t))

/-- The source's chosen private bank is the one of its actual final host. -/
def reportSourceBank (j : Fin J) : ℕ → Bool :=
  lookup (assigned (R.order.symm (host j))).pre

include same passes returns placed published in
/-- Every returned native report lists exactly the source bundles of its
global cell, in their stable order and with flags read from the actual private
assignments. In particular the result is independent of the initial placeholder
values in the immutable source directory. -/
theorem reportedWithTape_bundles (c : Fin C) :
    (R.reportedWithTape tape start c).bundles = (sourceRows host c.val).map fun t =>
      physicalBundle (bundles t).header (body t) (bundles t).factors (R.reportSourceBank assigned host t) := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  let offset := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have row : R.reportedWithTape tape start (R.order j)=(assigned j).report.withTape (tape j.1) offset := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [row] at run ⊢
  have phys := (assigned j).returned_bundles (passes j) (sourceRows host (R.order j).val)
    bundles body before (placed j) (published j) (tape j.1) offset ret run
  refine phys.trans (List.map_congr_left fun t ht => ?_)
  have owner : host t=R.order j := Fin.ext (mem_sourceRows.mp ht)
  simp only [reportSourceBank,owner,Equiv.symm_apply_apply]

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportGuard
section
/-! # The initial source guard and bit extent of an actual received cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical

variable {D n d blocks b h K R symbols w order : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
  {N : Network D P bits} (B : CoreDirectory N n d blocks b h K R) {chart : Fin (R+1) → ReportLayout}
  (rc : ReceivedRows chart B.cells) {l : ReportLayout} (rows : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
  (pin : Ports bits) (bundles : Fin B.cells → List Bundle)
  (v : B.Route symbols × B.Bank)

local notation3 (prettyPrint := false) "assigned" => rc.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2

/-- Every passing received cell satisfies its original guard on the actual private
bank. Together with both routed endpoint checks this gives the source guard. -/
theorem CoreDirectory.guard_of_received_passing
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    B.Guard pin v := by
  apply (B.guard_iff_received pin B.owner B.owner_site v (rc.countReports N B.cell B.programs)).mpr
  refine ⟨(routedPins_iff N B.cell B.edgeID B.programs B.owners B.slot v.1.val v.2).mp v.1.property,?_⟩
  intro c
  obtain ⟨j,rfl⟩ := rc.order.surjective c
  obtain ⟨t,i⟩ := j
  refine ⟨(assigned t i).observations,?_⟩
  have observed := (pass ⟨t,i⟩).seen []
  simp only [List.append_nil] at observed
  rw [rc.assignedAt_directory,rc.assignedAt_pre] at observed
  exact observed

/-- The private and supplied widths stored in the published row account for the
entire pre-report bit vector, including the immutable staging words. -/
theorem CoreDirectory.received_extent (t : Fin (R+1)) (i : Fin (rc.cells t).length)
    (widths : let c := (rc.order ⟨t,i⟩).val
      let row := (rc.cells t).get i
      row.supplied = suppliedSize N (fun x => (B.cell x).val) c ∧
        row.privateWires = guessedSize N (fun x => (B.cell x).val) c +
          siteSize N (fun x => (B.cell x).val) c (placedSize N B.programs)) :
    ((rc.cells t).get i).privateWires+((rc.cells t).get i).supplied =
      (assigned t i).privateWires+(assigned t i).boundary.length := by
  rw [widths.1,widths.2]
  simp only [ReceivedRows.assignedAt, FinalCell.assignedReport, FinalCell.privateBits, List.length_ofFn]

open Site.Programs Diagonal.CellEntries

/-- On the passing received rows, the native staged bank itself supplies
the complete path guards for the given model of its site programs. -/
theorem CoreDirectory.corePassed_of_received {J Param Gadget : Type} (host : J ↪ N.Site) (slabs : J → Slab)
    (mult : J → ℕ) (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N B.edgeID B.portID B.programs (tags z) number
      (carryPred host (birthPredicate slabs mult z)))
    (birthLocal : ∀ x, (B.programs x).birth.Local) (schema : ∀ x, (B.programs x).program.Schema)
    (relative : ∀ x, (B.programs x).program.RelativeBoxes)
    (pass : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length, (assigned j.1 j.2).Passing w order) :
    CorePassed N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths
      B.owners B.slot pin number tags model v.1.val v.2 := by
  exact (guardedCores_iff N B.cell B.siteID B.edgeID B.portID B.programs host slabs mult widths B.owners
    B.slot pin number tags model B.owner (fun _ => []) B.owner_site birthLocal schema relative v.1.val v.2).mp
    (B.guard_of_received_passing rc pin bundles v pass)

section CommonChart

local notation3 (prettyPrint := false) "sourceAt" => rows.assignedAt N B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot pin B.owner bundles v.1.val v.2
local notation3 (prettyPrint := false) "originalSize" => placedSize N B.programs
local notation3 (prettyPrint := false) "originalBank" c => bank N B.cell c originalSize
  (privateWires N B.cell originalSize c (v.2 c)) (privateStaging N B.cell originalSize c (v.2 c))
  (pathSupply N B.cell B.edgeID B.portID B.owners B.slot pin v.1.val c)

/-- Loading the report tape preserves every private and supplied bit extent
at the exact global numeral of its published team-local row. -/
theorem CoreDirectory.returnedBank_extent
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ)
    (extent : ∀ j : (t : Fin (R+1)) × Fin (rows.cells t).length,
      ((rows.cells j.1).get j.2).privateWires+((rows.cells j.1).get j.2).supplied =
        (sourceAt j.1 j.2).privateWires+(sourceAt j.1 j.2).boundary.length) (c : Fin B.cells) :
    (originalBank c).length = (rows.reportedWithTape tape start c).privateWires +
      (rows.reportedWithTape tape start c).supplied := by
  obtain ⟨⟨t,i⟩,rfl⟩ := rows.order.surjective c
  have pre := rows.assignedAt_pre N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot
    pin B.owner bundles v.1.val v.2 t i
  rw [←pre, rows.reportedWithTape_at]
  have len : (sourceAt t i).pre.length=(sourceAt t i).privateWires+(sourceAt t i).boundary.length := by
    simp only [AssignedCell.pre,List.length_append,List.length_ofFn]
  exact len.trans (extent ⟨t,i⟩).symm

end CommonChart

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalWiredReturnedReportRows
section
/-! # The checked retained source bundles of the prewired named verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq
variable {l : ReportLayout} {C T w n₀ : ℕ} (rows : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (rows.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(rows.cells j.1).get j.2) (passes : ∀ j,(assigned j).Passing w n₀)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n₀ (rows.reportedWithTape tape start (rows.order j)) ret)
    (home : Fin N → Fin C) (prior : Fin N → ℕ → Bool)
local notation3 (prettyPrint := false) "cores" => fun i => W.seedCoreBundle position code sites edges ports
  (origin i).2 (slot i) (base i) copies
local notation3 (prettyPrint := false) "payloads" => fun i => W.seedStored position code sites edges ports channels groups (origin i).2

include same passes returns in
/-- For any returned report tape, the complete chronological source list
used by the numbered operand theorem is the actual retained bundle array
read on those same private bits. It carries the original stable source ordinals. -/
theorem returned_seed_rows
    (inventory : ∀ j,(assigned j).bundles=(BundleDirectory.sourceRows home (rows.order j).val).map cores)
    (stored : ∀ j,(assigned j).report.bundles=(BundleDirectory.sourceRows home (rows.order j).val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base prior))
    (c : Fin C) :
    (rows.reportedWithTape tape start c).bundles=(BundleDirectory.sourceRows home c.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base
        (rows.reportSourceBank assigned home)) :=
  rows.reportedWithTape_bundles tape start assigned same passes returns home cores payloads prior inventory stored c

end Packing.DeckGrid.WiredWitness

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


/-- The bank in which the reported seed uses are looked up is exactly the
received private staging, wire, and supplied endpoint vector of the seed's
current host cell on this same complete routed assignment. -/
theorem sourceBank_assignedAt {J : ℕ} (home : Fin J → Fin C) (j : Fin J) :
    R.reportSourceBank (fun i => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2) home j =
      lookup (originalBank (home j)) := by
  let i := R.order.symm (home j)
  have read := R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2
  have hc : R.order i=home j := R.order.apply_symm_apply _
  refine congrArg lookup (read.trans ?_)
  exact congrArg (fun c => originalBank c) hc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedCanonicalGuard
section
/-! # The returning owned cell's full augmented guard on its global row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports Packing.BottomReports CellSparse
open scoped Classical

variable {T C w n : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (assigned : ((t : Fin T) × Fin (R.cells t).length) → AssignedCell l)
    (same : ∀ j,(assigned j).report=(R.cells j.1).get j.2)
    (passes : ∀ j,(assigned j).Passing w n)
    (returns : ∀ j, ∃ ret,(assigned j).Returns w n (R.reportedWithTape tape start (R.order j)) ret)

include same passes returns in
/-- The actual returning cell has preserved its private and supplied extents.
Its complete supplemented directory sees its original observations on the full
returned bank, before the lead processor reads the tally. -/
theorem returnedCertificate (c : Fin C) :
    let j := R.order.symm c
    let s := assigned j
    let out := R.reportedWithTape tape start c
    out.privateWires=s.report.privateWires ∧ out.supplied=s.report.supplied ∧
    (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
      (lookup (s.pre++out.bits))=some s.observations := by
  obtain ⟨j,rfl⟩ := R.order.surjective c
  simp only [Equiv.symm_apply_apply]
  let s := assigned j
  let atBit := start j.1+(((R.cells j.1).take j.2.val).map ReportCell.tailWidth).sum
  have atRow : R.reportedWithTape tape start (R.order j)=s.report.withTape (tape j.1) atBit := by
    rw [same]
    exact R.reportedWithTape_at tape start j.1 j.2
  obtain ⟨ret,run⟩ := returns j
  rw [atRow] at run ⊢
  have actual := (passes j).canonical_augmented (s.report.withTape (tape j.1) atBit)
  obtain ⟨_,classify⟩ := s.native w n (passes j)
  have spelling := ((classify (tape j.1) atBit ret).mp run).1
  refine ⟨rfl,rfl,actual ?_ spelling⟩
  change ((tapeBundles (tape j.1) _ s.report.bundles).map ReportBundle.useCount).sum=(s.bundles.map Bundle.useBits).sum
  rw [tapeBundles_useCount]
  exact (passes j).uses

end Cube.Physical.NativeAssignments.ReceivedRows

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited CellSparse DiagonalTallyCellReports
open scoped Classical
variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle)
    (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 (prettyPrint := false) "key" => (fun v => (cell v).val)
local notation3 (prettyPrint := false) "progs" => (fun v => (state v).program)
local notation3 (prettyPrint := false) "size" => placedSize N state
local notation3 (prettyPrint := false) "guessed" c => privateWires N cell size c (raw c)
local notation3 (prettyPrint := false) "staged" c => privateStaging N cell size c (raw c)
local notation3 (prettyPrint := false) "supplied" c => pathSupply N cell edgeID portID owners slot ports q c
local notation3 (prettyPrint := false) "originalBank" c => bank N cell c size (guessed c) (staged c) (supplied c)


local notation3 (prettyPrint := false) "src" => fun j : (u : Fin T) × Fin (R.cells u).length =>
  R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw j.1 j.2
local notation3 (prettyPrint := false) "initial" c => FinalCell.directory owner N key siteID edgeID portID progs (Fin.val c)
  (R.countReports N cell state c)

/-- The actual physical cell ordinal reads its full accepted augmented guard on
the original staged assignment and the ordered bits returned to that ordinal. -/
theorem returnedCertificate_assignedAt {w order : ℕ} (tape : Fin T → ℕ → Bool) (start : Fin T → ℕ)
    (passes : ∀ j,(src j).Passing w order)
    (returns : ∀ j, ∃ ret,(src j).Returns w order (R.reportedWithTape tape start (R.order j)) ret)
    (c : Fin C) :
    let out := R.reportedWithTape tape start c
    (appendRows (initial c) (supplements ((originalBank c).length+l.gadgets*l.countWidth) (bottom c))).guardedObservations
      (lookup ((originalBank c)++out.bits))=some (src (R.order.symm c)).observations := by
  intro out
  let i := R.order.symm c
  let s := src i
  have atCell : R.order ⟨i.1,i.2⟩=c := R.order.apply_symm_apply c
  have p : s.pre=(originalBank c) :=
    (R.assignedAt_pre N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => originalBank u) atCell)
  have d : s.initial=(initial c) :=
    (R.assignedAt_directory N cell siteID edgeID portID state owners slot ports owner bottom q raw i.1 i.2).trans
      (congrArg (fun u => initial u) atCell)
  have rows : s.bundles=bottom c := congrArg bottom atCell
  have receipt := (R.returnedCertificate tape start src (fun _ => rfl) passes returns c).2.2
  change (appendRows s.initial (supplements (s.pre.length+l.gadgets*l.countWidth) s.bundles)).guardedObservations
    (lookup (s.pre++out.bits)) = some s.observations at receipt
  rw [d,p,rows] at receipt
  exact receipt

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReturnedReaders
section
/-! # Signed operand readers for the actual exterior-sewn source history -/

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

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance returnedReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

variable (q : (packHistory bottom M.epoch T).Index)
    (z : Fin ((EnrichedOuter.fan S)^T) → Fin copies → W.Hidden position)
    {cn cd blocks cb ch ck cs : ℕ} {C : ℕ}
    {cell : (network p fit position free count M bottom installed q).Site → Fin C}
    (slot : LiveBit (network p fit position free count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (path : Physical.Path (network p fit position free count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))


variable {N : ℕ} (origin : Fin N ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    (label : Fin C → Label (cn+1) cd) (owners : Fin cd → Fin (R+1))
    {l : ReportLayout} (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)

local notation "fan₀" => EnrichedOuter.fan S
local notation "tag₀" => tags p fit W position free count M bottom installed y hy pos hg q z
local notation "batch₀" => SewnTape.teamNumber fan₀ T copies R count

open NativeLedger

set_option quotPrecheck false
attribute [local instance] WiredWitness.reportDeckEq

local notation "ntags" => numberTables param scalar (tag₀).tags
local notation "nwords" => (tag₀).words.number batch₀ param scalar
local notation "powner" => pathCellOwner label owners path
local notation "host" => originalReportCell (cell := cell) p fit position free count M bottom installed q origin
local notation "weightOwner" => fun u => powner (host (W.weightRow position origin u))
local notation "readOwner" => routedPowerOwner ntags nwords label owners path
local notation "code" => param.toEmbedding.trans Fin.valEmbedding
local notation "Weight" => WeightSites (k+1) _ r (Fin.last k)

variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin N → ℕ) (physical : Fin N → ℕ → Bool)
local notation "start₀" => W.retainedReportStart position origin
local notation "bundle₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups boxSlot offset physical

open NativeAssignments
variable (rc : ReceivedRows (fun _ : Fin (R+1) => l) C) (tape : Fin (R+1) → ℕ → Bool)
    (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "reports" => rc.reportedWithTape tape start
local notation3 (prettyPrint := false) "observed" => SeedReportObserved p fit W position free count M bottom installed y hy pos hg q z
  slot path bank origin param sites edges ports channels groups boxSlot offset physical
local notation3 (prettyPrint := false) "readReport" => ReportCellReaders slot ntags bank path reports

/-- Construct all six operand conditions of the native finish from the accepted
cell readouts and the original named verifier's actual chronological source list. -/
noncomputable def numberedReportReaders
    (hosts : ∀ j : (t : Fin (R+1)) × Fin (rc.cells t).length,powner (rc.order j)=j.1)
    (grouped : ∀ c,(reports c).bundles=(BundleDirectory.sourceRows host c.val).map bundle₀)
    (seen : observed) (counts : readReport) (t : Fin (R+1)) :
    let o := rc.ledgerOrder ntags nwords label owners path hosts t
    ReportReaders slot ntags bank nwords label owners path t (Orders.withNativeVertices ntags nwords label owners path t o) reports := by
  let chosen (u : Fin (R+1)) := Orders.withNativeVertices ntags nwords label owners path u
    (rc.ledgerOrder ntags nwords label owners path hosts u)
  let bits := numberedPathUseRead p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor
  let source := numberedSeedReportSource p fit W position free count M bottom installed y hy pos hg q z
    (cell:=cell) path origin label owners param scalar sites edges ports channels groups boxSlot offset physical t (chosen t) reports grouped
  exact ⟨bits,counts.cells,source,numberedPathUseRead_bit p fit W position free count M bottom installed y hy pos hg q z
      slot path bank origin label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen,
    numberedPathUseRead_pair p fit W position free count M bottom installed y hy pos hg q z slot path bank origin
      label owners param scalar sites edges ports channels groups boxSlot offset physical reports grouped chosen cursor seen t,
    counts.siteID,counts.fields,counts.digits⟩

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalRetainedBankExtension
section
/-! # Reading retained report bundles before and after a native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open BorderVNP.Cube.Physical.NativeAssignments CellAddresses
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ)

attribute [local instance] reportDeckEq

variable {D' C ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (net : Network D' P bits) (cell : net.Site → Fin C) (siteID : net.Site ↪ Fin ns) (programs : Site.Programs net)
    (host : Fin leaves × (Fin q → Deck (depth+2)) ↪ net.Site)
    (width : ∀ z, (programs (host z)).birth.work=copies*(W.seedSlab position code sites edges ports z.2).stride)

local notation3 (prettyPrint := false) "size" => placedSize net programs
local notation3 (prettyPrint := false) "home" j => cell (host (origin j))
include width in
/-- Every selected operand lies inside the retained work slab in its true host's native
private bank. Appending the complete returned report preserves the whole source bundle. -/
theorem retainedBundle_host_bank_append (guessed : ∀ c, Fin (guessedSize net cell c) → Bool)
    (staged : ∀ c, Fin (siteSize net cell c (placedSize net programs)) → Bool)
    (supplied : ∀ c, Fin (suppliedSize net cell c) → Bool)
    (address : ∀ j, base j=siteBase net cell (home j) siteID size ⟨host (origin j),rfl⟩)
    (tail : Fin C → List Bool) (j : Fin N) :
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup ((CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))++tail (home i))) j =
    W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base
      (fun i => lookup (CellAddresses.bank net cell (home i) (placedSize net programs)
        (guessed (home i)) (staged (home i)) (supplied (home i)))) j := by
  apply W.seedUseBundle_append
  rw [address j]
  let x := host (origin j)
  have privateLength : copies*(W.seedSlab position code sites edges ports (origin j).2).stride ≤ size x := by
    rw [←width (origin j)]
    exact (programs x).retention.work_le.trans (Nat.le_add_right _ _)
  have room := siteBase_fits net cell (home j) siteID size ⟨x,rfl⟩
  let c₀ := cell x
  have bankLength : guessedSize net cell c₀+siteSize net cell c₀ size ≤
      (CellAddresses.bank net cell c₀ (placedSize net programs) (guessed c₀) (staged c₀) (supplied c₀)).length := by
    simp only [CellAddresses.bank,List.length_append,List.length_ofFn]
    omega
  exact (Nat.add_le_add_left privateLength _).trans (room.trans bankLength)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0150
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveGuardedReports
section
/-! # Passing native reports of every genuinely guarded original routed core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Filter Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales
open scoped Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Source and size hypotheses for the actual retained, owner-numbered
directories and the genuine bottom bundles in each frozen received row. -/
structure ReceivedBounds {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
    {layout : Fin T → ReportLayout} (R : ReceivedRows layout C) (N : Network D P bits)
    (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    (M E Z high table rows digitBound : ℕ) : Prop where
  ownerID : ∀ v,owner (siteID v)=(cell v).val
  incoming : ∀ v,(state v).program.incoming=Packing.Inherited.incoming N v
  schema : ∀ v,(state v).program.Schema
  locality : ∀ v,(state v).program.Local
  relative : ∀ v,(state v).program.RelativeBoxes
  unsigned : ∀ v,(state v).program.SignFree
  publicLoad : ∀ c : Fin C,Shortening.localRecords N false (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  expandedLoad : ∀ c : Fin C,Shortening.localRecords N true (fun v => (state v).program.staticNodes)
    (fun v => (state v).program.expandedLoad) (fun v => (cell v).val=c.val) ≤ M
  gadgetCount : ∀ u,(layout u).gadgets ≤ M+1
  countWidth : ∀ u,(layout u).countWidth ≤ M+1
  widthBound : ∀ u,(layout u).countWidth ≤ digitBound
  digitFit : ∀ u,M < 2^(layout u).countWidth
  space : ∀ u,3*M+(layout u).gadgets*(layout u).countWidth ≤ E
  scalars : ∀ v,(state v).program.ScalarBound Z
  rowSize : ∀ v,(state v).program.RowBound rows
  tableSize : ∀ v,(state v).program.TableBound table
  split : ∀ v,(state v).program.SplitFields (4*(M+E+1)^3) high
  ids : ∀ u i v, v ∈ FinalCell.sites siteID owner (R.order ⟨u,i⟩).val →
    ∀ fs∈(state v).program.boxes,∀ f∈fs,f.IDRange (layout u).gadgets
  retained : RetainedBirths N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
  unique : ∀ c,(origins c).Nodup
  belongs : ∀ c j,j ∈ origins c → (cell (host j)).val=c.val
  copies : ∀ c j,j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride
  uses : ∀ u i,(((R.cells u).get i).bundles.map ReportBundle.useCount).sum =
    (((origins (R.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum

/-- After the true native core guards pass, every real cell in its owner's
native report batch is passing. The private time bound applies to all
proposed report spellings and the radius and word-width schedule is uniform
over the core, the padding, and the choice of route. -/
theorem eventually_guarded_reports (table rows B j coeff k : ℕ) (enough : 9≤rows) :
    ∃ ω : ℝ,0<ω ∧ ∀ᶠ order : ℕ in atTop, ∀ r M E w Z high : ℕ,
      1≤r → (r:ℝ)≤2^((order:ℝ)^ω) → M≤TeamScales.width order (1/5) → E≤TeamScales.width order (1/4) →
      0<w → w≤order → high.size+1≤B*(logWidth r order+1)^j → 3*M+Z≤4*(M+E+1)^3 →
      ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  obtain ⟨ω,pos,event⟩ := FinalCell.eventually_retained_passing table rows B j coeff k enough
  refine ⟨ω,pos,?_⟩
  filter_upwards [event] with order valid
  intro r M E w Z high hr hω hM hE hw hwn bound size T C D ns ne np n d blocks b h K s P J Team instP instJ
    bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  exact valid r M E w Z high hr hω hM hE hw hwn bound size N key siteID edgeID portID owner progs c.val
    ((R.cells u).get i) host bundle (origins c) good.ownerID good.incoming good.schema good.locality good.relative
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (good.digitFit u) (good.space u) (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split
    (good.ids u i) good.retained (good.unique c) (good.belongs c) (good.copies c) (good.uses u i)
    g a x (row u i).observations sg (pre.symm ▸ observed)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedReportExtent
section
/-! # The true sparse-call size on an arbitrary report spelling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)

include bound in
/-- Counts and expanded uses in the tail are allocated on the received cell before
their bits are guessed. Replacing the whole report tape, even by values which
subsequently fail the validator, preserves the full sparse call's resource bounds. -/
theorem ReceivedBounds.fieldInputs (field : SparseExterior.Field)
    (width : field.width=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (len : field.tail.length=((R.cells u).get i).tailWidth) :
    let bs := (origins (R.order ⟨u,i⟩)).map bundle
    (bs.map (fun x => count x.factors)).sum+bs.length ≤ 2*(M+1) ∧
      field.width+field.tail.length ≤ E ∧
      field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum ∧
      ∀ x ∈ bs, count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧
        x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3 := by
  intro bs
  let c := R.order ⟨u,i⟩
  have resource := retained_call_bounds N (fun v => (cell v).val) (fun v => (state v).program) siteID host bundle
    bound.retained c.val M E (layout u).gadgets (layout u).countWidth (origins c) (bound.unique c)
    (bound.belongs c) (bound.copies c) bound.incoming (bound.publicLoad c) (bound.expandedLoad c) (bound.space u)
  have size : field.tail.length=(layout u).gadgets*(layout u).countWidth+(bs.map Bundle.useBits).sum := by
    rw [len,ReportCell.tailWidth,bound.uses u i]
  refine ⟨resource.1,?_,size,resource.2.2⟩
  simpa only [width,size,←Nat.add_assoc] using resource.2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalScheduledGuardedReports
section
/-! # Original unsigned cell reports on the selected true native schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports TeamScales RoutingISA RoutingISA.TypedBatch
open scoped Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Every guarded original route has passing private reports at exactly its
receiving sites. The ordinary cell allowance comes from the same physical
schedule as the sparse input driver, and covers every possible report tail. -/
theorem scheduled_guarded_reports {order r M E w Z high table rows B j coeff k : ℕ}
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order r)
    (hn : 1 ≤ order) (hr : 1≤r) (enough : 9≤rows)
    (hM : M≤TeamScales.width order (1/5)) (hE : E≤TeamScales.width order (1/4))
    (hw : 0<w) (hwn : w≤order) (hhigh : high.size+1≤B*(logWidth r order+1)^j)
    (hz : 3*M+Z≤4*(M+E+1)^3) :
    ∀ {T C D ns ne np n d blocks b h K s : ℕ} {P J Team : Type} [Fintype P] [Fintype J]
        {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
        (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
        (portID : P ↪ Fin np) (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
        (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits) (owner : Fin ns → ℕ)
        (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J),
      ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows (coeff*(logWidth r order+1)^k) →
      ∀ (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool),
      GuardedCores N cell siteID edgeID portID state owners slot ports owner (R.countReports N cell state) q raw →
      ∀ u A, A ∈ R.assigned N cell siteID edgeID portID state owners slot ports owner (fun c => (origins c).map bundle)
        q raw u → A.Passing w order := by
  intro T C D ns ne np n d blocks b h K s P J Team instP instJ bits layout R N cell siteID edgeID portID state owners slot ports owner host bundle origins good q raw guard u A inList
  let bottom := fun c => (origins c).map bundle
  let key := fun v => (cell v).val
  let progs := fun v => (state v).program
  let row := R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
  change A ∈ List.ofFn (row u) at inList
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp inList
  let c := R.order ⟨u,i⟩
  let widths := FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.1
  let a := privateStaging N cell (placedSize N state) c (raw c) ∘ Fin.cast widths.2.1
  let x := pathSupply N cell edgeID portID owners slot ports q c ∘ Fin.cast widths.2.2
  have sg := sortedDirectory_signFree N key siteID edgeID portID owner progs c.val
    (countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth) good.unsigned
  have observed := R.assignedAt_observed N cell siteID edgeID portID state owners slot ports owner bottom q raw u i (guard.2 c)
  have pre : CellAddresses.bank N key c.val (fun v => (progs v).size) g a x = (row u i).pre := by
    change List.ofFn g ++ (List.ofFn a ++ List.ofFn x)=List.ofFn (Fin.append g a)++List.ofFn x
    rw [List.ofFn_fin_append,List.append_assoc]
  let bs := (origins c).map bundle
  let report := (R.cells u).get i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  let reps := countFields (FinalCell.countBase N key progs c.val) (layout u).gadgets (layout u).countWidth
  let reg := CellAddresses.bank N key c.val (fun v => (progs v).size) g a x
  have seen := pre.symm ▸ observed
  have targets := FinalCell.retained_use_cores N key siteID edgeID portID owner good.ownerID progs c.val reps reg
    (origins c) host bundle (fun j => (good.retained j).2.choose) (good.belongs c)
    (fun j _ => (good.retained j).2.choose_spec.1) (fun j _ => (good.retained j).2.choose_spec.2)
    (fun j _ => (good.retained j).1) (by simp [reg,CellAddresses.bank]) seen
  obtain ⟨sum,tail,boxes⟩ := retained_call_bounds N key progs siteID host bundle good.retained c.val M E
    (layout u).gadgets (layout u).countWidth (origins c) (good.unique c) (good.belongs c) (good.copies c)
    good.incoming (good.publicLoad c) (good.expandedLoad c) (good.space u)
  have sizes := FinalCell.supplement_resources N progs key good.incoming (good.expandedLoad c) bs sum tail boxes
  apply FinalCell.assigned_passing N key c.val siteID edgeID portID owner progs report g a x bs (row u i).observations
    w order M hw good.ownerID good.incoming good.schema good.locality good.relative sg seen (good.ids u i)
    (good.expandedLoad c) (good.digitFit u) targets (good.uses u i)
  intro proposed
  let ext := List.ofFn x ++ List.ofFn proposed
  have length : ext.length ≤ E := by
    rw [show ext.length = suppliedSize N key c.val+report.tailWidth by simp [ext,key]]
    simpa only [ReportCell.tailWidth,report,good.uses u i,Nat.add_assoc] using tail
  let task := FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth ext) (supplements start bs)
  have cert := FinalCell.wiring_clock_format hn hr enough hM hE hhigh hz N key siteID edgeID portID owner progs
    c.val (layout u).gadgets (layout u).countWidth ext good.ownerID good.incoming good.schema
    (good.publicLoad c) (good.expandedLoad c) (good.gadgetCount u) (good.countWidth u) (good.widthBound u)
    (fun v _ => good.scalars v) (fun v _ => good.rowSize v) good.tableSize good.split (supplements start bs)
    sizes.1 sizes.2.1 sizes.2.2
  exact (scheduled M E w _ hM hE hw hwn task length cert.static cert.compact cert.records cert.reports
    cert.mass cert.raw cert.rawDigits cert.format cert.tables cert.digits cert.widths).2.1

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
section
/-! # True source-supplied and report widths at every final physical cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA DiagonalTallyCellReports

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)

include bound in
/-- The native call compiler's received bounds control the actual supplied wires and full
expanded report on every cell, including cells outside this team's output and empty cells.
The sparse input used to measure the two lengths may have arbitrary report bits. -/
theorem ReceivedBounds.report_supply_room {j : ℕ} (homes : Fin j → Fin C) (source : Fin j → ReportBundle)
    (g w : ℕ) (parameters : ∀ t,(layout t).gadgets=g ∧ (layout t).countWidth=w)
    (grouped : ∀ u i,((R.cells u).get i).bundles=(BundleDirectory.sourceRows homes (R.order ⟨u,i⟩).val).map source)
    (c : Fin C) :
    suppliedSize N (fun v => (cell v).val) c.val+
      (g*w+weightedCopies ((BundleDirectory.sourceRows homes c.val).map source))≤E := by
  let z := R.order.symm c
  let v := R.order z
  have toCell : v=c := R.order.apply_symm_apply c
  let row := (R.cells z.1).get z.2
  let field : SparseExterior.Field := ⟨suppliedSize N (fun s => (cell s).val) v.val,[],List.replicate row.tailWidth false⟩
  have limit := (ReceivedBounds.fieldInputs R N cell siteID owner state host bundle origins bound (u:=z.1) (i:=z.2)
    field rfl List.length_replicate).2.1
  change suppliedSize N _ v.val+(List.replicate row.tailWidth false).length≤E at limit
  rw [List.length_replicate] at limit
  have b : row.bundles=(BundleDirectory.sourceRows homes v.val).map source := grouped z.1 z.2
  change suppliedSize N _ v.val+((layout z.1).gadgets*(layout z.1).countWidth+(row.bundles.map ReportBundle.useCount).sum)≤E at limit
  simpa only [b,toCell,(parameters z.1).1,(parameters z.1).2,weightedCopies] using limit

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedPrivateGap
section
/-! # The immutable source report fits its native private gap and word -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA

variable {T C D ns : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table rows digitBound : ℕ}
    (bound : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table rows digitBound)
    (u : Fin T) (i : Fin (R.cells u).length)


open TeamScales


include bound in
/-- The actual tail in an immutable received source row fits the native n² gap
without running a sparse call. The private, supplied and selected report
parts fit the machine word together on that same ordinal. -/
theorem ReceivedBounds.reportGap_word {n r w : ℕ} (hn : 1≤n) (hr : 1≤r)
    (mass : M≤TeamScales.width n (1/5)) (exterior : E≤TeamScales.width n (1/4)) (word : 60*logWidth r n≤w)
    (supply : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (R.order ⟨u,i⟩).val)
    (wires : ((R.cells u).get i).privateWires=FinalCell.privateBits N (fun v => (cell v).val)
      (fun v => (state v).program) (R.order ⟨u,i⟩).val) :
    let row := (R.cells u).get i
    row.tailWidth≤n^2 ∧ row.privateWires+row.supplied+row.tailWidth<2^w := by
  intro row
  let c := R.order ⟨u,i⟩
  let field : SparseExterior.Field := ⟨row.supplied,[],List.replicate row.tailWidth false⟩
  have tail : field.tail.length=row.tailWidth := List.length_replicate
  have cap : field.width+field.tail.length≤E :=
    (bound.fieldInputs R N cell siteID owner state host bundle origins u i field supply tail).2.1
  have packed := SignedTaskArena.report_tail_in_gap field hn cap exterior
  have hw := merged_bank_capacity N (fun v => (state v).program)
    (fun v => (cell v).val) c.val bound.incoming
  have htotal := hw.trans (Nat.mul_le_mul_left 3 (bound.expandedLoad c))
  have hM := mass.trans (OAI.Computability.BorderVNP.RoutingISA.TypedBatch.small_width hn (1/5) (by norm_num))
  have hE := exterior.trans (OAI.Computability.BorderVNP.RoutingISA.TypedBatch.small_width hn (1/4) (by norm_num))
  have hnWord : n<2^(logWidth r n) := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  have pos : 0<logWidth r n := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hnWord; omega
  have four : 4*n<2^w := by
    have fourPower : 4*2^logWidth r n=2^(logWidth r n+2) := by rw [pow_add]; ring
    exact (Nat.mul_lt_mul_of_pos_left hnWord (by decide : 0<4)).trans_le
      (fourPower ▸ Nat.pow_le_pow_right (by decide) (show logWidth r n+2≤w by omega))
  change row.supplied+field.tail.length≤E at cap
  have wp : row.privateWires≤3*M := wires ▸ (Nat.le_add_right _ _).trans htotal
  rw [tail] at cap packed
  omega

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReceivedSparseCall
section
/-! # The pre-call resource certificate on every received report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "c" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local notation3 (prettyPrint := false) "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

include b paid in
/-- The received cell and its actual tape length suffice for both the native
producer's burst bound and the residual private-call clock, before the individual
count digits or marked uses are validated. -/
theorem ReceivedBounds.scheduledArgument
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (field : SparseExterior.Field) (sorted : SparseExterior.Ordered field.width 0 field.spans)
    (pos : ∀ s ∈ field.spans, 0<s.bits.length)
    (supplied : field.width=suppliedSize N (fun v => (cell v).val) (c).val)
    (length : field.tail.length=((R.cells u).get i).tailWidth)
    (placed : CellPacket.Placed Origin) (extra : List Record)
    (seen : SparseExterior.logicalCell placed extra field =
      FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle))) :
    let logical := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
      logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  obtain ⟨total,room,tail,boxes⟩ := b.fieldInputs R N cell siteID owner state host bundle origins u i field supplied length
  exact FinalCell.scheduled_placed_call (Diagonal.sparseCellBudget_of_privateCalls paid) hn hr hH hm he hw hwn
    digits size N (fun v => (cell v).val) siteID edgeID portID owner (fun v => (state v).program) (c).val
    (layout u).gadgets (layout u).countWidth field b.ownerID b.incoming b.schema (b.publicLoad c) (b.expandedLoad c)
    (b.gadgetCount u) (b.countWidth u) (b.widthBound u) sorted pos (fun v _ => b.scalars v) (fun v _ => b.rowSize v)
    b.tableSize b.split ((origins c).map bundle) total supplied tail room boxes placed extra seen

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
section
/-! # Exact signed call budgets on the true stable fragment rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {a : SignedTaskArena.Layout} {T D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout a.cube.cells) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin a.cube.cells → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T)
open VPVNP.BurstRAM TypedTaskBuilder FragmentRows Diagonal.ExternalSew.Fragments

variable {f : FragmentRows.Layout} {mem : Memory w} {fit : f.Fits w (readings mem)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f mem fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
local notation3 (prettyPrint := false) "arena" => a.controlRows team frame offsets ctl live ports
local notation3 (prettyPrint := false) "raw" => readings e.output
local notation3 (prettyPrint := false) "num" => (arena).before raw (arena).cells
local notation3 (prettyPrint := false) "idx" => globalCell (arena).toLayout raw
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
  SparseCell a f mem data i.val)
local notation3 (prettyPrint := false) "source" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets)
  (ctl:=ctl) (live:=live) (ports:=ports) e rows
local notation3 (prettyPrint := false) "wire" => fun v => (cell v).val
local notation3 (prettyPrint := false) "programs" => fun v => (state v).program
local notation3 (prettyPrint := false) "base(" c ")" => FinalCell.countBase N wire programs (c).val
local notation3 (prettyPrint := false) "inputs(" c ")" => FinalCell.cellInput N wire siteID edgeID portID owner programs
  (c).val (layout u).gadgets (layout u).countWidth

include b paid in
/-- Apply the selected private-call schedule to the physical source width,
actual stable nonempty spans, and this proposal's report bytes. The unique
owned-array ordinal gives every globally addressed call its exact cutoff. -/
theorem ReceivedBounds.scheduled_emitted_calls
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (count : num=(R.cells u).length) (order : ∀ i, (rows i).number.val=idx i.val)
    (cellsAt : ∀ i : Fin num, (rows i).number=R.order ⟨u,Fin.cast count i⟩)
    (widths : ∀ i : Fin num, readings mem (f.supplied+(rows i).number.val)=suppliedSize N wire (rows i).number.val)
    (tails : ∀ i : Fin num, (rows i).tail.length=((R.cells u).get (Fin.cast count i)).tailWidth)
    (p : ℕ → CellPacket.Placed Origin) (extra : ℕ → List Record)
    (seen : ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩; let field := (source c.val).field
      SparseExterior.logicalCell (p c.val) (extra c.val) field =
        FinalCell.withWiring (inputs(c) field.values)
          (supplements (base(c)+(layout u).gadgets*(layout u).countWidth) ((origins c).map bundle))) :
    ∀ c < (arena).cells, (arena).owner raw c=(arena).team →
      let field := (source c).field
      let logical := SparseExterior.logicalCell (p c) (extra c) field
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro c hc owned field logical
  let target : Fin a.cube.cells := ⟨c,hc⟩
  obtain ⟨i,number,width,trail,sorted,positive⟩ := e.measuredField rows order target owned
  let j₀ := Fin.cast count i
  have received : R.order ⟨u,j₀⟩=target := (cellsAt i).symm.trans number
  have receivedIndex : (R.order ⟨u,j₀⟩).val=c := congrArg Fin.val received
  have extent : field.width=suppliedSize N wire (R.order ⟨u,j₀⟩).val := by
    rw [received]
    exact width.trans (number ▸ widths i)
  have tail : field.tail.length=((R.cells u).get j₀).tailWidth :=
    (congrArg List.length trail).trans (tails i)
  have actual := seen j₀
  have typed : SparseExterior.logicalCell (p c) (extra c) field =
      FinalCell.withWiring (inputs(R.order ⟨u,j₀⟩) field.values)
        (supplements (base(R.order ⟨u,j₀⟩)+(layout u).gadgets*(layout u).countWidth) ((origins (R.order ⟨u,j₀⟩)).map bundle)) := by
    simpa only [receivedIndex] using actual
  exact b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u j₀
    hn hr hH hm he hw hwn digits size field sorted positive extent tail (p c) (extra c) typed

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProposedPrivateBudget
section
/-! # Funding the scanner before constructing any sparse argument row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "c" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local notation3 (prettyPrint := false) "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

open VPVNP.BurstRAM FragmentRows Diagonal.ExternalSew.Fragments

include b paid in
/-- A proposed report already has a sparse private-call budget on the
unfiltered native fragment stream. In particular its first inequality funds
the initial compact-row constructor before a sparse exterior run exists. -/
theorem ReceivedBounds.scheduled_report_proposal
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (assigned : ReportAssignments (R.cells u)) (f : FragmentRows.Layout) (ram : ℕ → ℕ)
    (data : ℕ → ℕ → Bool) (placed : CellPacket.Placed Origin) (extra : List Record)
    (supplied : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (c).val)
    (scan : ram (f.supplied+(c).val)=((R.cells u).get i).supplied)
    (ordered : SparseExterior.Ordered (ram (f.supplied+(c).val)) 0 (spans (f.stream ram) data (c).val)) :
    let proposal := assigned.val.get (Fin.cast assigned.length.symm i)
    let field : SparseExterior.Field := ⟨proposal.supplied,spans (f.stream ram) data (c).val,proposal.bits⟩
    let logical := SparseExterior.logicalCell placed extra field
    logical=FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle)) →
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro proposal field logical seen
  have shape := assigned.row_eq i
  have sz := congrArg ReportCell.supplied shape
  have sizeEq : proposal.supplied=((R.cells u).get i).supplied := by
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).supplied=((R.cells u)[i.val]).supplied
    exact sz
  have tail : proposal.bits.length=((R.cells u).get i).tailWidth := by
    rw [ReportCell.bits_length]
    have old := congrArg ReportCell.tailWidth shape
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).tailWidth=((R.cells u)[i.val]).tailWidth
    simpa only [ReportCell.withTape_tailWidth] using old
  apply b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u i hn hr hH hm he hw hwn digits size
    field _ _ (sizeEq.trans supplied) tail placed extra seen
  · change SparseExterior.Ordered proposal.supplied 0 (spans (f.stream ram) data (c).val)
    rwa [sizeEq,←scan]
  · exact fun span member => stream_positive _ _ _ _ _ _ span member

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFrozenSignedOperandRoom
section
/-! # Room for the relocated operands and paid literals in the selected signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

/-- The absent spare reports and every live count vector have their native
length words at the chosen report precision, even for zero precision. -/
theorem packet_lengths {C g digits w : ℕ} {E : Type} (gfits : g < 2^w) (dfits : digits < 2^w) :
    (∀ c, (reports (C:=C) (g:=g) (digits:=digits) (E:=E) c).length < 2^w) ∧
    ∀ c r, r ∈ reports (C:=C) (g:=g) (digits:=digits) (E:=E) c → r.length < 2^w := by
  constructor
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · simpa [reports,countPins] using gfits
  · intro c
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [reports]
    · rintro r hr
      simp only [reports,Fin.lastCases_castSucc,List.mem_map] at hr
      obtain ⟨xs,member,rfl⟩ := hr
      obtain ⟨_,rfl⟩ := List.mem_ofFn.mp member
      simpa only [List.length_map,List.length_ofFn] using dfits

end Packing.FinalReports.Spare

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid InheritedBank Shortening.PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem relocated_room {n r sites mass birth coefficient : ℕ} (hn : 15 ≤ n) (hr : 1 ≤ r)
    (hs : sites ≤ r*n) (hm : mass ≤ n) (hb : birth ≤ n) (hc : coefficient ≤ n) :
    max (15*mass) sites + max (max birth (coefficient*(mass+1))) (max 1 (15*mass))+1 < 2^(60*logWidth r n) := by
  let h := 2^(logWidth r n)
  have two : 2*n*r ≤ h := by
    dsimp only [h]
    rw [public_logWidth]
    exact Nat.le_pow_clog (by decide) _
  have rn : r*n ≤ h := (show r*n≤2*n*r by nlinarith only).trans two
  have nh : n ≤ h := (Nat.le_mul_of_pos_left n hr).trans rn
  have hh : 2 ≤ h := by omega
  have H1 : 15*mass ≤ h*h := Nat.mul_le_mul (hn.trans nh) (hm.trans nh)
  have H2 : coefficient*(mass+1) ≤ h*h+h := (Nat.mul_le_mul (hc.trans nh) (Nat.add_le_add_right (hm.trans nh) 1)).trans_eq (Nat.mul_succ _ _)
  have H3 : h ≤ h*h := Nat.le_mul_of_pos_left h (by omega)
  have H4 : max (15*mass) sites ≤ h*h := max_le H1 (hs.trans (rn.trans H3))
  have H5 : max (max birth (coefficient*(mass+1))) (max 1 (15*mass)) ≤ h*h+h :=
    max_le (max_le ((hb.trans nh).trans (Nat.le_add_left _ _)) H2)
      (max_le (by omega) (H1.trans (Nat.le_add_right _ _)))
  have square : 2*h ≤ h*h := Nat.mul_le_mul_right h hh
  have cube : 2*(h*h) ≤ h*h*h := by calc
    _ ≤ h*(h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  have fourth : 2*(h*h*h) ≤ h^4 := by calc
    _ ≤ h*(h*h*h) := Nat.mul_le_mul_right _ hh
    _ = _ := by ring
  calc
    _ < h^4 := by omega
    _ = 2^(logWidth r n*4) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete rebased address plus scalar extent fits before a particular
history, word, or team is selected. The same estimate works for every larger
serialization word used by the hardware. -/
theorem JointSchedule.eventually_frozen_operand_room (b : JointSchedule s E deg Q A B j)
    (header : ℕ) (number : e.Entry → ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := epochs s.τ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := width n s.α
      let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
      let grid := Fintype.card (Cube D)
      let birth := max 2 (max copies (seedBoxCapacity n r grid d (Fintype.card (Direction grid))))
      let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      ∀ w ≥ 60*logWidth r n,
        max (15*mass) (boundary S (d+1) T).sites + max (max birth (coeff*(mass+1))) (max 1 (15*mass))+1 < 2^w ∧
          BoxRoster.paidWordLimit e < 2^w ∧ 3 < 2^w ∧ ∀ t, number t < 2^w := by
  let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let table := Finset.univ.sup number
  filter_upwards [b.eventually_programSeedStorage header,eventually_boundaries S s,
    eventually_ge_atTop (15+coeff+BoxRoster.paidWordLimit e+table)] with n stored rectangles hn
  intro r T d copies mass grid birth cc w hw
  have hr : 1 ≤ r := stretch_one ..
  have h15 : 15 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have hi : 1≤CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  have hs : (boundary S (d+1) T).sites ≤ r*n := by
    rw [hd]
    exact (show _ ≤ (boundary S (CoverScale.initialDepth (Cube D) r n) T).volume
      (CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)) by unfold Shortening.PublicCapacity.Shape.volume; omega).trans
      ((rectangles r hr).1 T le_rfl)
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have loaded : 7*mass ≤ TeamScales.width n (1/5) := stored.2.1
  have hm : mass ≤ n := (by omega : mass ≤ TeamScales.width n (1/5)).trans small
  have initial : birth ≤ initialMass (D:=D) n r d copies header := by
    apply le_trans _ (SeedPlan.seedScalar_le_mass (D:=D))
    exact max_le_max le_rfl (max_le_max le_rfl (le_max_left ..))
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have low : birth ≤ n := (initial.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos pos))).trans hm
  have coefficient : coeff ≤ n := by omega
  have raw := relocated_room h15 hr hs hm low coefficient
  have extend := Nat.pow_le_pow_right (by decide : 0<2) hw
  have one : n < 2^w := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨raw.trans_le extend,(by omega),by omega,?_⟩
  intro t
  have bound : number t ≤ table := Finset.le_sup (s:=Finset.univ) (Finset.mem_univ t)
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
section
/-! # The address of the last signed count in a compact cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Cover Crossing Epoch TeamScales Packing Inherited DeckGrid
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

private theorem four_mul_le_two_pow {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The complete cell stack followed by one full hardware word per fixed
gadget fits in the native count-marker address, for all larger word choices
on the same calibrated processor and all sufficiently large lengths. -/
theorem JointSchedule.eventually_signed_count_room (b : JointSchedule s E deg Q A B j) (header gadgets : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let L := S.publicProgramFactor^(epochs s.τ n)*initialMass (D:=D) n r d (width n s.α) header
      ∀ w ≥ 60*logWidth r n, 15*L + gadgets*w ≤ 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop (gadgets+1)] with n storage hn
  intro r d L w hw
  have npos : 1≤n := by omega
  have small : TeamScales.width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast npos : 1≤(n:ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have measured : 7*L ≤ TeamScales.width n (1/5:ℝ) := storage.2.1
  have cap : L≤n := by omega
  let h := logWidth r n
  have hr : 1 ≤ r := stretch_one ..
  have hpos : 1 ≤ h := (GeometryAdviceRate.indexWidths hr npos).1
  have dom : n ≤ 2^h := (Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)).le
  change 60*h ≤ w at hw
  have units := four_mul_le_two_pow (k:=w-h) (by omega)
  calc
    15*L+gadgets*w ≤ 15*2^h+2^h*w :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (cap.trans dom)) (Nat.mul_le_mul_right _ ((by omega : gadgets ≤ n).trans dom))
    _ = 2^h*(15+w) := by ring
    _ ≤ 2^h*2^(w-h) := Nat.mul_le_mul_left _ ((by omega : 15+w ≤ 4*(w-h)).trans units)
    _ = 2^w := by rw [←pow_add,show h+(w-h)=w by omega]

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedPublishedSections
section
/-! # Sizes and absolute source intervals for the emitted history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited.FrozenTape CellSparse.Packet CellPacketGeometry.SiteWords
open scoped BigOperators Classical

/-- The source charge includes the padded roster (with its unused marker),
the complete lengths of both row banks, and both words of every typed
report length. The actual segmented count scan consequently fits its native
word for every receiver and for the spare. -/
theorem terminal_source_counts {R B U V E Orig : Type} [Fintype E] {a C w : ℕ}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (rep : Fin (C+1) → List (List E))
    (room : sourceVolume S L boxes rep < 2^w) :
    (roster a S L).length < 2^w ∧ S.rows.length+L.rows.length < 2^w ∧
      (∑ i, (boxes i).length) < 2^w ∧
      (∀ c, (rep c).length < 2^w) ∧ (∀ c v, v ∈ rep c → v.length < 2^w) := by
  have rowLength (rs : List (List E)) : rs.length ≤ (rs.map (fun r => 1+r.length)).sum := by
    induction rs with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons,List.length_cons,List.sum_cons]; omega
  have vectorLength (rs : List (List E)) (r : List E) (mem : r ∈ rs) : r.length ≤ (rs.map (fun v => 1+v.length)).sum := by
    induction rs with
    | nil => cases mem
    | cons s ss ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp only [List.map_cons,List.sum_cons]; omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  have forCell (c : Fin (C+1)) : (1+((rep c).map (fun r => 1+r.length)).sum) ≤
      ∑ j, (1+((rep j).map (fun r => 1+r.length)).sum) :=
    Finset.single_le_sum (f:=fun j => 1+((rep j).map (fun r => 1+r.length)).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  unfold sourceVolume at room
  simp only [roster,List.length_append,List.length_map,List.length_finRange,List.length_cons,List.length_nil]
  exact ⟨by omega,by omega,by omega,fun c => by have := forCell c; have := rowLength (rep c); omega,
    fun c v hv => by have := forCell c; have := vectorLength (rep c) v hv; omega⟩

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse Packet Packet.Source RoutingISA RoutingISA.Evaluator RoutingISA.CellPacket GeometryFrameEncoding
open scoped Classical

/-- On the actual public permutation the source words of the real cell have
the advertised contiguous RAM interval. Every location the compactor reads
is above both changed frame/control words and below the descriptor sort. -/
theorem Published.ordinary_region {S Orig E : Type} {C p d ctl H frame : ℕ}
    {G : SiteWords.Directory S Orig (C+1)} {ptr : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    (out : Published G p d (ctl+37) H ptr arg mem) (order : frame+112 ≤ ctl) (c : Fin C) :
    let words := (plan (G.privateWires c.castSucc) (G.cellBoxes c.castSucc) (G.cellRecords c.castSucc)
      (G.reports c.castSucc)).flatMap Part.publicBuffer
    ∃ hf : C+1+G.words.length+(C+1) ≤ 2^p,
      let reg := sectionRange mem (ctl+37) (Markers.start hf c.castSucc) (Markers.stop hf c.castSucc)
      reg.2=words.length ∧ WordsAt mem reg.1 words ∧ reg.1+words.length ≤ descriptorBank (ctl+37) p ∧
        ∀ addr ≥ reg.1, addr ≠ frame+90 ∧ addr ≠ ctl+29 := by
  intro words
  obtain ⟨hf,hs,π,buf⟩ := out
  refine ⟨hf,?_⟩
  intro reg
  have raw := buf.publicWords c.castSucc
  exact ⟨raw.1,raw.2,ScheduleClock.publicSection_end buf c.castSucc,fun addr bound => by
    change ctl+37+_+1 ≤ addr at bound
    omega⟩

end CellPacketGeometry.History.Native

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry Packing.RoutingOutputs GeometryAdvice

/-- Word representability of the actual two packet sorts from the charged
native allocation. The extent used here includes the routing rows, private
views, and every real scalar control before the packet. -/
theorem packet_allocation_room (fresh reserve gates edges cells original live controls p d field w : ℕ) :
    let outputs := edges*3+(count edges cells original live+((cells+(original+cells))+(controls+Total p d)))
    let dest := Allocation.dest fresh reserve gates outputs field
    let start := packetBase dest edges cells original live controls
    Allocation.stop fresh reserve gates outputs field w < 2^w →
      start+2^p < 2^w ∧ 2^d ≤ 2^w ∧ start+Total p d < 2^w := by
  intro outputs dest start stop
  have limit : dest+outputs < 2^w := by
    change dest+outputs+_+_ < _ at stop
    omega
  have span : start + Total p d = dest+outputs := by
    dsimp only [start,outputs,packetBase,controlsBase,bases,count]
    omega
  change start+2^p < _ ∧ 2^d ≤ _ ∧ start+((2^p+2^p)+(2^d+2^d)) < _
  change start+((2^p+2^p)+(2^d+2^d))=dest+outputs at span
  have publicPositive : 0 < (2:ℕ)^p := by positivity
  have descriptorPositive : 0 < (2:ℕ)^d := by positivity
  omega

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI
end
end
