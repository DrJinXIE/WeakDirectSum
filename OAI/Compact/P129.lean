module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G052
public import OAI.Grouped.G038
public import OAI.Grouped.G054
public import OAI.Grouped.G045
public import OAI.Fused.W0076
public import OAI.Grouped.G035
public import OAI.Grouped.G040
public import OAI.Grouped.G053
public import OAI.Fused.W0087
public import OAI.Grouped.G046
public import OAI.Fused.W0078
public import OAI.Fused.W0088
public import OAI.Compact.P119
public import OAI.Grouped.G037
public import OAI.Grouped.G025
public import OAI.Grouped.G033
public import OAI.Grouped.G048
public import OAI.Grouped.G055
public import OAI.Grouped.G051
public import OAI.Fused.B0342x1
public import OAI.Grouped.G009
public import OAI.Grouped.G034
public import OAI.Compact.P120
public import OAI.Grouped.G049
public import OAI.Fused.W0086
public import OAI.Grouped.G047
public import OAI.Grouped.G039
public import OAI.Grouped.G031
public import OAI.Fused.W0069
public import OAI.Grouped.G041
public import OAI.Grouped.G056
public import OAI.Fused.W0091

@[expose] public section

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryMeasuredMachine
section


/-! # Counting the gate lists and literal count pins of the enriched history machine -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {O : ℕ → Type} [∀ t, Fintype (O t)] {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)]
    {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop}

/-- The compiler's local cost receipts, measured on precisely the frames in
the enriched machine. All rounds, including the final rounded row directory,
use the reserved processor word width. -/
structure LocalSizes (A a B b J j : ℕ) (M : Machine deep good V (fun _ _ => 60*logWidth r n)) : Prop where
  subdivision : ∀ t ht, (M t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (SelectedSchedule.interiors S) A a
    (fan S) (S.high (offset S start t)) (60*logWidth r n) (SelectedSchedule.boundary S start t)
  terminal : ∀ t ht, (M t ht).post.size ≤ finishCost B b (offset S start t) (60*logWidth r n)
    (SelectedSchedule.boundary S start (t+1))
  round : ∀ t ht i (hi : i<S.rounds),
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)
    ((M t ht).step i hi).size + (2*S.fanIn+4) ≤ W
  counts : ∀ t (_ : t<T) i (_ : i<S.rounds), Fintype.card (Count S start t (fun _ => 60*logWidth r n) i) ≤
    rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j ((SelectedSchedule.before S start t i).parallel S.fanIn)

variable (S) (A a B b J j Q : ℕ)

set_option maxHeartbeats 900000 in
/-- The same compiled enriched circuit used in the acceptance and tensor
theorems and its whole public guess bank jointly satisfy the strict 0.92
bound. Its inputs are the raw cost receipts of the actual row compilers. -/
theorem eventually_machine_history {p x : ℕ} (scale : EpochScales S p x) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      let T := epochs scale.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) (P : Type) [Fintype P] (bits : P → ℕ)
        (O : ℕ → Type) [∀ t, Fintype (O t)] (V : ℕ → ℕ → Type) [∀ t i, Fintype (V t i)]
        (good : ∀ t, State S start P bits (SelectedSchedule.boundary S start) O t → Prop)
        (M : Machine deep good V (fun _ _ => 60*logWidth r n)),
        LocalSizes (r:=r) (n:=n) A a B b J j M →
        ∀ {σ : Type} [Fintype σ] (f : Frame σ (O 0)), f.size≤2 →
          ((Q*(compile M.steps T le_rfl (repeatLeaf (fan S) f T)).size+
            Fintype.card (Slot (fan S) (Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
            r*(n:ℝ)^(92/100:ℝ) := by
  obtain ⟨H,h,hboundary⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (SelectedSchedule.interiors S)
    A a B b (fan S)
  let C := 3+H+J
  let exp := max h j
  obtain ⟨ω,hω,work⟩ := SelectedSchedule.eventually_schedule_history S scale C exp Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [work,SelectedSchedule.eventually_boundaries S scale,eventually_ge_atTop 1] with n bounds rows hn
  intro r hr hr' T start deep P _ bits O _ V _ good M cost σ _ f hf
  let L := logWidth r n
  let tiles := CoverScale.sites (Cube D) start
  have hL : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  have promote {X k : ℕ} (s : Shape) (hX : X≤C) (hk : k≤exp) :
      rowWork X tiles L k s ≤ rowWork C tiles L exp s :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) (Nat.pow_le_pow_right hL hk)
  apply bounds r hr hr' σ O V (fun t => Count S start t (fun _ => 60*L)) f
    (fun t ht => (M t ht).step) (fun t ht => (M t ht).pre) (fun t ht => (M t ht).post)
  constructor
  · have hn' : 1 ≤ (SelectedSchedule.bottom (D:=D) start).volume tiles := by dsimp [Shape.volume]; omega
    have hc := Nat.le_mul_of_pos_right C hn'
    exact (show f.size+1≤C by dsimp [C]; omega).trans (hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)))
  · intro t ht
    have depth : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    let s := SelectedSchedule.boundary S start t
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 t ht.le) depth le_rfl).1
    exact (cost.subdivision t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht
    have depth : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    let s := SelectedSchedule.boundary S start (t+1)
    have hraw := (hboundary (r:=r) (n:=n) (z:=start+1) s hr hn ((rows r hr).1 (t+1) ht) depth le_rfl).2
    exact (cost.terminal t ht).trans (hraw.trans (promote s (by dsimp [C]; omega) (le_max_left ..)))
  · intro t ht i hi
    have up := promote ((SelectedSchedule.before S start t i).parallel S.fanIn)
      (show J≤C by dsimp [C]; omega) (le_max_right h j)
    exact ⟨(cost.round t ht i hi).trans up,(cost.counts t ht i hi).trans up⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryNormalizedGridBirth
section


/-! # The wired verifier's physical birth records at the compiled grid boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (copies dB : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "O" => Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w
local notation "degree" => Fintype.card (Direction axes)
local notation "H" => seedChannelWidth n r axes d
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "expanded" => baseMass degree cap H copies dB

/-- The actual birth fields, with the grouped grid's channel row numbers and block ordinals. -/
noncomputable def seedBirthFields : Bool → RecordData N :=
  W.seedFields position code siteID edgeID portID (groupedGridRows G axes d order position copies).edge
    (Equiv.refl _).toEmbedding copies dB

set_option maxHeartbeats 1500000 in
/-- Install the true wired verifier's grouped seed and its sparse and expanded physical
birth fields. The same two-gate frame works for every private witness, descriptor
code, fine row numbering, factor table and input. -/
theorem exists_seed_birth_frame (σ : Type) [Fintype σ] (fit : GridHosts.tileCount axes d ≤ 2^w)
    (small : copies*H < 2^w) (budget : ℕ → ℕ) (mass : expanded ≤ 1+budget 0) :
    ∃ base : Frame σ (O 0), base.size ≤ 2 ∧
    ∀ {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D axes d order state)
      (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
      {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
      (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
      (table : (N).Tables K) (x : σ → Bool),
      let fields := seedBirthFields W position code siteID edgeID portID copies dB
      let bottom := seedState S G d order position copies table (base.eval x)
      Good budget 0 bottom ∧ SiteCap bottom.route (fields false) false (seedPublicBase degree) ∧
        SiteCap bottom.route (fields true) true expanded := by
  let channels := (groupedGridRows G axes d order position copies).edge
  let groups := (Equiv.refl (Fin (GridHosts.tileCount axes d))).toEmbedding
  obtain ⟨base,cost,ready⟩ := exists_seed_frame S G d order position copies σ fit small
  refine ⟨base,cost,?_⟩
  intro g len state W code ns ne np siteID edgeID portID table x fields bottom
  constructor
  · apply ready table x budget (fields true).prior (fields true).payload
    intro v
    have h := (W.seedFields_cell position code siteID edgeID portID channels groups copies dB v).2.trans mass
    exact (seed_localRecords G axes d order position copies true (fields true).prior (fields true).payload v).ge.trans
      (Nat.le_of_add_le_add_left h)
  · let native := seedRoutes S G d order position copies table
    let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
    let ht := W.seedFields_siteCap position code siteID edgeID portID channels groups copies dB table native coord
      (seed_origin S G d order position copies table)
    let tested (f : Fintype (Fin (GridHosts.tileCount axes d))) :=
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields false) false (seedPublicBase degree) ∧
      @SiteCap D K _ _ f _ _ _ _ bottom.pack bottom.route (fields true) true expanded
    exact (congrArg tested (Subsingleton.elim (portFintype (k := fan S) (P := Fin (GridHosts.tileCount axes d)) (b := 0))
      (Fin.fintype (GridHosts.tileCount axes d)))).mpr ht

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0098
section


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskRetainedRanks
section
/-! # Task marker ranks on the native geometry and control returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry CellPacketGeometry.LiveWords ParseBatchSort VPVNP.VerifierNetwork
open Packing Packing.CellAddressCircuit GeometryFrameEncoding
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM RoutingISA.SignedTaskArena

variable {X Y V Z H E I Orig Pins : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
    [Fintype E] [Fintype I] [Fintype Pins]
variable {s m n C d k w J P W active reserve v sites cells q : ℕ}
    (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (controls : Fin v → Fin (2^w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H) (hist : Frame (X ⊕ Y) (V ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active ≤ reserve) (x : X → Bool) (word : Fin reserve → Bool)
variable (T : Template E I Orig sites cells) (up : Frame Pins (Base sites k w E I))
    (anchors : Frame Pins (Fin sites × Fin q)) (baseOwner : Fin sites → Fin cells) (pin : Orig → T.Fields)
    (pad : sites < 2^q) (feed : Frame ((Z ⊕ Bool) ⊕ H) Pins) (hdr preceding bundleBits : ℕ)
variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {reg after : RoutingISA.Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "wordBase" => packetBase dest m C J P v
local notation3 "packet" => (T.orderedFrame up anchors baseOwner pin pad wordBase hdr).subst feed

/-- The actual native return of the joined terminal emitter supplies the
numeric task bounds at the published descriptor inverse addresses. The
word-sorted and descriptor-sorted banks occupy different ranges in that
one physical output. -/
theorem packet_return_taskRanks (width : w≤W) (wide : 2^T.chunkDepth ≤ 2^w)
    (run : GeometryReturn pub mac reg mem fresh dest clock
      (emittedWords hist ord fit (emitter F hk old ports (privateControls F old controls packet) sewn keep) x word)
      es after result) :
    (GeometryDirectories.published wordBase T.publicDepth T.chunkDepth cells T.chunkLabels.length
      (RoutingOutputs.controlsBase dest m C J P) preceding bundleBits).MarkerBounds cells (readings result) := by
  let input := branch hist ord fit x word
  let words := (packet_return hk old ports keep hist ord fit x word F controls packet sewn width run).2
  apply T.publishedTaskRanks up anchors baseOwner pin pad wordBase hdr _ preceding bundleBits
    (feed.eval (Sum.elim (sewn.eval input) (keep.eval input))) wide
  intro i
  exact (words i).trans (congrArg value (funext fun j => Frame.subst_eval ..))

/-- The saved index and advice words end before both the 37-word controller
and the actual inverse descriptor bank written by this terminal emitter. -/
theorem packet_reader_floor (floor fresh profile gates words digit m C J P controls p d cells chunks preceding bundleBits : ℕ)
    (before : floor ≤ fresh) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d cells chunks ctl preceding bundleBits
    floor ≤ ctl ∧ floor ≤ dir.sorted := by
  intro origin ctl dir
  have freshOutput : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have controlsAfter : origin ≤ ctl := by dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]; omega
  have low := before.trans (freshOutput.trans controlsAfter)
  exact ⟨low, (low.trans (Nat.le_add_right ctl controls)).trans (Nat.le_add_right _ (2^p+2^p))⟩

/-- The native output count places the entire descriptor inverse array after
the controller and before the cube header at the end of reconstruction. -/
theorem packet_descriptor_room {fresh profile gates words digit W m C J P controls p d : ℕ}
    (head geomCells chunks preceding bundleBits : ℕ) (frame : head+112 ≤ fresh) (fixed : 37 ≤ controls)
    (emitted : m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d))) ≤ words) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d geomCells chunks ctl preceding bundleBits
    head+112 ≤ dir.sorted ∧ ctl+37 ≤ dir.sorted ∧ dir.sorted+2*dir.padded ≤ GeometryAdvice.Allocation.stop fresh profile gates words digit W := by
  intro origin ctl dir
  have first : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have originCtl : origin ≤ ctl := by
    dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]
    omega
  have afterCtl : ctl+37 ≤ dir.sorted := by
    change ctl+37 ≤ ctl+controls+(2^p+2^p)
    exact (Nat.add_le_add_left fixed ctl).trans (Nat.le_add_right ..)
  refine ⟨frame.trans (first.trans (originCtl.trans ((Nat.le_add_right ..).trans afterCtl))),afterCtl,?_⟩
  have finish : dir.sorted+2*dir.padded = origin+
      (m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d)))) := by
    dsimp only [dir,GeometryDirectories.published,packetBase,descriptorBank,ctl,RoutingOutputs.controlsBase,
      RoutingOutputs.bases,RoutingOutputs.count,Total]
    ring
  rw [finish]
  apply (Nat.add_le_add_left emitted origin).trans
  change origin+words ≤ origin+words+_+_
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator VPVNP.BurstRAM Packing

/-- The actual private-slot writes and the compacted seven-word demand rows
preserve the inverse bank, which follows all original and live pair slots. -/
theorem GeometryDirectories.MarkerBounds.after_directory {g : GeometryDirectories} {cells width frame origin edges C next gap : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory width}
    (ranks : g.MarkerBounds cells (readings profile))
    (slots : (RoutingOutputs.privateLayout frame origin edges C D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (before : RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites) ≤ g.sorted) :
    g.MarkerBounds cells (readings (Directory.ISA.publish placed frame next (D.directory pp lp))) := by
  let ctl := RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites)
  change ctl ≤ g.sorted at before
  have used := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  apply ranks.retained le_rfl
  intro a lower _
  have addr : a = ctl+(a-ctl) := by omega
  rw [addr]
  exact congrArg Fin.val (PackedHistoryCircuit.directoryPublished_control (live := D.teams*D.sites)
    (D.directory pp lp) slots low (by omega) (a-ctl))

variable {g : GeometryDirectories} {cells count w : ℕ} (t : Layout)
    {team frame offsets ctl live ports bundles b : ℕ} (owner : Fin bundles → Fin t.cube.cells)
    (header : Fin bundles → BottomReports.BundleHeader)
local notation3 "opening" => t.openInputs team frame offsets ctl live ports bundles b owner header

/-- Ownership, host scatter, the compact bundle writer and the actual cell
control writer preserve the earlier inverse descriptor rank columns. -/
theorem Layout.open_return_markerBounds {initial written : ℕ → ℕ} {input output : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs endRegs : Bank w} {es : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame)
    (retention : CubeAllocation.HostRetention t.cube frame initial written (readings input))
    (place : OpenSuffix.Placement opening t.cube t.before frame (readings input))
    (ready : OpenSuffix.Ready opening frame (readings input) w)
    (run : Runs pub mac OpenSuffix.code regs input es endRegs output)
    (ranks : g.MarkerBounds cells initial) (size : count ≤ cells)
    (lo : frame+112 ≤ g.sorted+g.padded) (hi : g.sorted+2*g.padded ≤ t.cube.header.header) :
    g.MarkerBounds count (readings output) := by
  have real : OpenSuffix.Ready opening (pub 0).val (readings input) w := base ▸ ready
  have image := ((OpenSuffix.run opening real).sound run).2
  change readings output= (opening).image (pub 0).val (readings input) at image
  have upper := t.open_table_order.1
  apply ranks.retained size
  intro a low high
  rw [image,base,t.open_image_low owner header place a (by omega) (by omega)]
  exact retention.lower a (high.trans_le hi) (by omega) (by omega)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentTaskReportPublication
section
/-! # Physical task-source geometry of every returned native report tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open Packing Packing.RoutingOutputs GeometryAdvice DiagonalTallyAllocation

variable {a : SignedTaskArena.Layout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description fresh profile gates outputs bits J A descriptorColumn : ℕ}

local notation "frame" => readings pub 0
local notation "origin" => Allocation.dest fresh profile gates outputs bits
local notation "offsets" => Bases.ends (bases origin a.cube.cables a.cube.cells J)
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A
local notation "dir" => GeometryDirectories.mk a.p.sorted a.p.padded a.p.stops a.p.bundlePayload a.p.bundleInverse

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (cells : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (full : ∀ c : Fin banks.cells, readings m (offsets+2*a.cube.cables+c.val)≤banks.stride)
    (blank : ∀ c : Fin banks.cells, readings m (a.before.tailWidths+c.val)=0) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  have ext := reportReturnEquiv_task_extents alloc seed mac reg tape offsets cells stride
    (by omega) (by omega) counts full blank
  exact task_geometry_of_publication a _ start cap total cube sorted r.markers r.ranks ext

/-- At each tape's genuine native report return, the geometry columns,
descriptor inverse and report extent publication give the exact task source
certificate used by the subsequent fragment and task builder. -/
theorem reportReturn_task_geometry_owned
    (alloc : ReportAllocation a.before a.after banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (tape : ReportTape cs)
    (start : frame+112 ≤ fresh) (cap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w)
    (sorted : a.p.sorted=ctl+37+descriptorColumn)
    (ranks : (dir).MarkerBounds a.cube.cells (readings m))
    (frameAt : l.frame=frame) (bank : banks.bankStart=a.cube.cellBank)
    (stride : banks.stride=a.cube.cellStride)
    (counts : ∀ r∈cs, readings m (offsets+2*a.cube.cables+r.number)=r.supplied)
    (team : ℕ) (roster : ∀ c<a.cube.cells, readings m (a.cube.hostDirectory+2*c)=team → ∃ r∈cs,r.number=c) :
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame offsets ctl (readings (reportReturnEquiv seed mac reg tape).val.2.2) (some team) := by
  have low : frame+112 ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have endGeom : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have hBank := a.open_table_order.1
  have ends : frame+112 ≤ offsets ∧ offsets+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have r := alloc.reportReturn_markerBounds seed mac reg tape dir ranks le_rfl
    (by change l.frame+35 < a.p.sorted+a.p.padded; omega)
    (by change a.p.sorted+2*a.p.padded ≤ banks.bankStart; omega)
  obtain ⟨_,_,_,_,_,_,power,powers,group,owner,pairs,hosts,_⟩ := a.cube.group_order
  have first := a.cube.group_order.1
  have hostEnd := a.open_table_order.2.1
  have ext := reportReturnEquiv_owned_extents alloc seed mac reg tape offsets team stride (by omega) (by omega)
    (by omega) (by omega) counts roster
  exact task_geometry_of_publication_at a _ (some team) start cap total cube sorted r.markers r.ranks ext

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedSelected
section
/-! # Realizing the physical processor on every sufficiently large input length -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}

private theorem transfer_width {X : Type} {f g : Fintype X} {n m : ℕ}
    (h : @Fintype.card X f*n ≤ m) : @Fintype.card X g*n ≤ m :=
  (Subsingleton.elim f g) ▸ h

set_option maxHeartbeats 1500000 in
/-- On the physical processor ranges, every epoch is compiled from its actual
receipts. The global record, word and row bounds are discharged at the
calibrated cover depths, uniformly for every processor count and free port list. -/
theorem eventually_compiled (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) :
    ∃ A a₀ B b C p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        let w := 60*logWidth r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w, ∀ t (ht : t<T),
          let d := offset S start t
          (R.machine t ht).pre.size ≤ startCost (Fintype.card (Cube D)) (interiors S) A a₀ (fan S)
            (S.high d) w (boundaryShape S start t) ∧
          (R.machine t ht).post.size ≤ finishCost B b d w (boundaryShape S start (t+1)) ∧
          ∀ i : Fin S.rounds, ((R.machine t ht).step i.val i.isLt).size+(2*S.fanIn+4)+
            Fintype.card (Shortening.PublicDenseReceipt.Words
              (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level d (i.val+1))) e.count w) ≤
            rowWork C (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn) := by
  obtain ⟨A,a₀,B,b,assemble⟩ := Boundary.epoch_of_nodes S
  obtain ⟨C,p,make⟩ := eventually_epoch_nodes.{u,0} S hm scales
  refine ⟨A,a₀,B,b,C,p,?_⟩
  filter_upwards [make,eventually_offsets S scales,eventually_record_words S scales,
    eventually_ranges S scales (fun _ => 0) (fun _ => 0)] with n compile room records ranges
  intro r hr base hbase P fp bits T start w
  have deep : S.floor+1+S.drop*T ≤ start := (room r hr).1
  choose node nodeRun nodeCost using fun (t : ℕ) (ht : t<T) =>
    compile r hr t ht (P := Port (fan S) P t) (bits := Adaptive.width bits (fan S) t)
  have build (t : ℕ) (ht : t<T) := by
    let d := offset S start t
    let v := fun j => (before S start t j).sites
    let edges := fun j => (before S start t j).edges
    obtain ⟨level,leaves,runs⟩ := physical d (levels S deep ht).1
    obtain ⟨startFits,endFits⟩ := boundary_fits S ((ranges r hr).2 t ht)
    exact assemble deep ht level leaves runs (boundaryShape S start) (boundaryBudget S base)
      v edges (innerCap S base t) w rfl rfl rfl startFits endFits (inner_zero S base t).symm.le
      (boundary_next S base t).le P bits (node t ht) (fun _ => (2*n*r)^2) (nodeRun t ht)
      (fun i => transfer_width (X := Cube D → Deck (S.level d i.val+1))
        (records r hr base hbase t ht i.val i.isLt.le)) (inner_next S base t)
  choose atLevel costs using build
  let R : Compiled bits deep (boundaryBudget S base) (innerCap S base) w := ⟨node,atLevel⟩
  refine ⟨deep,R,fun t ht => ⟨(costs t ht).1,(costs t ht).2,?_⟩⟩
  intro i
  rw [R.node_size]
  exact nodeCost t ht i

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryRealizedSchedule
section
/-! # The full realized Boolean history on the calibrated site schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual gate and guess size of the concrete calibrated machine, including
subdivision, all selected source frames, terminal motion and the repeated grid
initializer. The schedule chooses all these gate lists before the child's
field tables and before any histogram word is supplied. -/
def WithinHistoryBudget {P : Type} [Fintype P] (bits : P → ℕ) {r n start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (base Q : ℕ)
    (R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n)) : Prop :=
  ∀ {σ : Type} [Fintype σ]
    (f : Frame σ (Boundary.Pins S start (boundaryShape S start) (60*logWidth r n) 0)), f.size≤2 →
    ((Q*(compile R.machine.steps T le_rfl (repeatLeaf (fan S) f T)).size+
      Fintype.card (Slot (fan S) (Machine.Guess S start (fun _ _ => 60*logWidth r n)) T) : ℕ) : ℝ) <
      r*(n:ℝ)^(92/100:ℝ)

set_option maxHeartbeats 1100000 in
/-- Every sufficiently large admissible processor obtains a concrete machine.
Its gate estimate uses the actual measured boundary and source frames supplied
by compilation, and every count pin is charged once at its own node. -/
theorem eventually_realized_sizes (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine ∧
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,source⟩ := eventually_compiled S hm scales physical
  obtain ⟨ω,hω,work⟩ := Machine.eventually_machine_history S A a₀ B b J j Q scales
  refine ⟨A,a₀,B,b,J,j,ω,hω,?_⟩
  filter_upwards [source,work] with n comp bound
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base small P bits
  refine ⟨deep,R,?_⟩
  let w := 60*logWidth r n
  have localSize : Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine := by
    constructor
    · exact fun t ht => (raw t ht).1
    · exact fun t ht => (raw t ht).2.1
    · intro t ht i hi
      exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
    · intro t ht i hi
      let z : Fin S.rounds := ⟨i,hi⟩
      have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
        (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
        (fun _ => w) z)).symm
      exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 z))
  refine ⟨localSize,?_⟩
  intro σ inst f hf
  exact bound r hr room deep P bits (Boundary.Pins S start (boundaryShape S start) w)
    (fun t => S.source.StatePins S.last (S.high (offset S start t))
      (fun j => (before S start t j).sites) (fun j => (before S start t j).edges) w)
    (Boundary.Good (S:=S) (start:=start) (shape:=boundaryShape S start) (bits:=bits) (w:=w) (boundaryBudget S base))
    R.machine localSize f hf

set_option maxHeartbeats 1100000 in
/-- The calibrated compiler realizes the full physical histogram circuit at every sufficiently large processor length. -/
theorem eventually_realized_history (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d) (Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,haveR⟩ := eventually_realized_sizes S hm scales physical Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [haveR] with n result
  intro r hr room base small P fp bits T start
  obtain ⟨deep,R,_,bound⟩ := result r hr room base small P bits
  exact ⟨deep,R,bound⟩

/-- A concrete calibrated schedule exists before the epoch parameters, batch
length, processor count and all input/output fields. At every sufficiently
large admissible size its actual enriched history meets the strict rate. -/
theorem exists_realized_schedule (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ {a x : ℕ} (scales : EpochScales S a x) (Q : ℕ),
      ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
        ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) → ∀ (P : Type) [Fintype P] (bits : P → ℕ),
          let T := epochs scales.τ n
          let start := CoverScale.initialDepth (Cube D) r n
          ∃ deep : S.floor+1+S.drop*T ≤ start,
          ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
            WithinHistoryBudget S (n:=n) (r:=r) bits deep base Q R := by
  obtain ⟨S,physical⟩ := exists_enriched_executions.{max 1 u,u} e hm
  exact ⟨S,fun scales Q => eventually_realized_history S hm scales physical Q⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkGeometryCosts
section
/-! # Geometric cost receipts on the actual selected processor rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {r n start T : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
variable (R : Compiled bits deep budget cap (60*logWidth r n))

/-- The actual geometric gate lists, child guards and count pins of one chosen processor
obey a single uniform bound per reserved site, cable and tile. -/
structure Compiled.GeometryRows (A p : ℕ) : Prop where
  pre : ∀ t ht, (R.atLevel t ht).pre.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start t)
  post : ∀ t ht, (R.atLevel t ht).post.size ≤ rowWork A (CoverScale.sites (Cube D) start)
    (logWidth r n) p (boundaryShape S start (t+1))
  nodes : ∀ t ht (i : Fin S.rounds),
    (R.nodes t ht i).size+(2*S.fanIn+4)+Fintype.card (Count S start t (fun _ => 60*logWidth r n) i.val) ≤
      rowWork A (CoverScale.sites (Cube D) start) (logWidth r n) p ((before S start t i).parallel S.fanIn)

/-- Increase the common cost coefficient or degree, preserving a per-row upper bound. -/
theorem rowWork_mono {A B p q V L : ℕ} (s : Shape) (hl : 1 ≤ L) (coef : A ≤ B) (exp : p ≤ q) :
    rowWork A V L p s ≤ rowWork B V L q s :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ coef) (Nat.pow_le_pow_right hl exp)

/-- The processor word range absorbs both geometric boundary polynomials. The
same constants apply to every previously selected compilation with these local receipts. -/
theorem eventually_geometryRows_of_localSizes (S : SiteSchedule e) {a x : ℕ} (scales : EpochScales S a x)
    (A a₀ B b J j : ℕ) :
    ∃ F u : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let T := epochs scales.τ n
      let start := CoverScale.initialDepth (Cube D) r n
      ∀ (deep : S.floor+1+S.drop*T ≤ start) {P : Type} [Fintype P] {bits : P → ℕ}
        {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} (R : Compiled bits deep budget cap (60*logWidth r n)),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j R.machine → R.GeometryRows (r:=r) (n:=n) F u := by
  obtain ⟨H,h,bound⟩ := boundary_costs (Cube D) 60 (Fintype.card (Cube D)) (interiors S) A a₀ B b (fan S)
  refine ⟨H+2*J,max h j,?_⟩
  filter_upwards [eventually_boundaries S scales,eventually_ge_atTop 1] with n rows hn
  intro r hr T start deep P _ bits budget cap R raw
  have hL : 1 ≤ logWidth r n := by
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  constructor
  · intro t ht
    have hd : S.high (offset S start t) ≤ start+1 := by
      rw [(levels S deep ht).2.2]
      dsimp [EnrichedOuter.depth]
      omega
    have geom := (bound (z:=start+1) (boundaryShape S start t) hr hn ((rows r hr).1 t ht.le) hd le_rfl).1
    exact (raw.subdivision t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht
    have hd : offset S start t ≤ start+1 := by dsimp [offset,EnrichedOuter.depth]; omega
    have geom := (bound (z:=start+1) (boundaryShape S start (t+1)) hr hn ((rows r hr).1 (t+1) ht) hd le_rfl).2
    exact (raw.terminal t ht).trans (geom.trans (rowWork_mono _ hL (by omega) (le_max_left ..)))
  · intro t ht i
    have gates := raw.round t ht i.val i.isLt
    rw [R.node_size t ht i] at gates
    let sub := (before S start t i).parallel S.fanIn
    let W := rowWork J (CoverScale.sites (Cube D) start) (logWidth r n) j sub
    have add := Nat.add_le_add gates (raw.counts t ht i.val i.isLt)
    have twice : W+W = rowWork (2*J) (CoverScale.sites (Cube D) start) (logWidth r n) j sub := by
      unfold W rowWork; ring
    exact add.trans (twice.le.trans (rowWork_mono sub hL (by omega) (le_max_right ..)))

/-- All calibrated processors have a single selected compilation realizing the geometric
semantics and uniform rectangular costs. Its gate bounds can be reused when emitting
additional width columns from these same named nodes. -/
theorem eventually_compiled_geometryRows (S : SiteSchedule e) (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{1,0} d) :
    ∃ A p : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      ∀ base : ℕ, 1+base ≤ TeamScales.width n (1/2:ℝ) →
      ∀ (P : Type) [Fintype P] (bits : P → ℕ),
        let T := epochs scales.τ n
        let start := CoverScale.initialDepth (Cube D) r n
        ∃ deep : S.floor+1+S.drop*T ≤ start,
        ∃ R : Compiled bits deep (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
          R.GeometryRows (n:=n) (r:=r) A p := by
  obtain ⟨A,a₀,B,b,J,j,make⟩ := eventually_compiled S hm scales physical
  obtain ⟨F,u,measure⟩ := eventually_geometryRows_of_localSizes S scales A a₀ B b J j
  refine ⟨F,u,?_⟩
  filter_upwards [make,measure] with n comp cost
  intro r hr base hbase P _ bits T start
  obtain ⟨deep,R,raw⟩ := comp r hr base hbase P bits
  refine ⟨deep,R,cost r hr deep R ?_⟩
  refine ⟨fun t ht => (raw t ht).1,fun t ht => (raw t ht).2.1,?_,?_⟩
  · intro t ht i hi
    exact (Nat.le_add_right _ _).trans ((raw t ht).2.2 ⟨i,hi⟩)
  · intro t ht i hi
    have pins := (Fintype.card_congr (Physical.pinEquiv (I := Cube D) (e := e)
      (B := fun i => (S.source.pattern i).bins.Bin) (depth := S.level (offset S start t))
      (fun _ => 60*logWidth r n) ⟨i,hi⟩)).symm
    exact pins.le.trans ((Nat.le_add_left _ _).trans ((raw t ht).2.2 ⟨i,hi⟩))

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySeedPlan
section
/-! # The complete geometric history on the actual repeated private grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The realized geometry circuit uses the actual grouped seed port type,
real channel width and immutable tape length on the chosen bottom cover. -/
structure SeedPlan (n r d T copies headerFactor Q : ℕ) where
  /-- Every selected epoch is above the preparation cutoff. -/
  deep : S.floor+1+S.drop*T ≤ d+1
  /-- Concrete compiled sparse histories for the repeated physical grouped grid. -/
  compiled : Compiled (fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d) deep
    (boundaryBudget S (initialMass (D:=D) n r d copies headerFactor))
    (innerCap S (initialMass (D:=D) n r d copies headerFactor)) (60*logWidth r n)
  /-- Exact initial grid identifiers fit in the common processor word. -/
  fits : GridHosts.tileCount axes d ≤ 2^(60*logWidth r n)
  /-- Every repeated channel width fits in that word. -/
  small : copies*DeckGrid.seedChannelWidth n r axes d < 2^(60*logWidth r n)
  /-- The complete concrete gate list and literal profile bits fit the execution budget. -/
  within : WithinHistoryBudget S (r:=r) (n:=n) _ deep (initialMass (D:=D) n r d copies headerFactor) Q compiled

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_measured_seed (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ A a₀ B b J j : ℕ, ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      ∃ plan : SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q,
          Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j plan.compiled.machine := by
  obtain ⟨A,a₀,B,b,J,j,u,hu,realized⟩ := eventually_realized_sizes S hm scales physical Q
  obtain ⟨v,hv,words⟩ := eventually_initial_words S scales headerFactor
  refine ⟨A,a₀,B,b,J,j,min u v,lt_min hu hv,?_⟩
  filter_upwards [realized,words,eventually_ge_atTop 1] with n haveR fit hn
  intro r hr room
  let start := CoverScale.initialDepth (Cube D) r n
  let d := start-1
  let T := epochs scales.τ n
  let copies := TeamScales.width n scales.α
  let base := initialMass (D:=D) n r d copies headerFactor
  have depth_eq : d+1=start := by
    have hs : 1 ≤ start := Nat.succ_pos _
    dsimp only [d]; omega
  have stretch (i : ℝ) (hi : min u v ≤ i) : (r:ℝ)≤2^((n:ℝ)^i) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) hi))
  obtain ⟨hbase,tiles,edges⟩ := fit r hr (stretch v (min_le_right ..))
  let bits := fun _ : Fin (GridHosts.tileCount axes d) => copies*GridHosts.inputBlockWidth r n axes d
  obtain ⟨deep,R,localSize,budget⟩ := haveR r hr (stretch u (min_le_left ..)) base hbase _ bits
  have machine : ∃ h : S.floor+1+S.drop*T ≤ d+1,
      ∃ C : Compiled bits h (boundaryBudget S base) (innerCap S base) (60*logWidth r n),
        Machine.LocalSizes (r:=r) (n:=n) A a₀ B b J j C.machine ∧ WithinHistoryBudget S (r:=r) (n:=n) bits h base Q C := by
    rw [depth_eq]
    exact ⟨deep,R,localSize,budget⟩
  obtain ⟨h,C,localC,hC⟩ := machine
  exact ⟨⟨h,C,tiles,edges,hC⟩,localC⟩

/-- All geometry programs and their word fits are realized on the true bottom
grid at the selected cover depth. The global seed budget follows from the
publicly padded one-copy tape and physical channel lengths on that grid. -/
theorem eventually_seed_plan (hm : 0 < m) {a x : ℕ} (scales : EpochScales S a x)
    (physical : ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{max 1 u,u} d)
    (headerFactor Q : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ)≤2^((n:ℝ)^ω) →
      Nonempty (SeedPlan S n r (CoverScale.initialDepth (Cube D) r n-1) (epochs scales.τ n)
        (TeamScales.width n scales.α) headerFactor Q) := by
  obtain ⟨A,a₀,B,b,J,j,ω,hω,run⟩ := eventually_measured_seed S hm scales physical headerFactor Q
  refine ⟨ω,hω,?_⟩
  filter_upwards [run] with n h
  intro r hr room
  obtain ⟨plan,_⟩ := h r hr room
  exact ⟨plan⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySeedExecution
section
/-! # Accepted physical histories of the actual repeated verifier grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Shortening.Adaptive BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Packing.PhysicalEpochs
open Packing.DeckGrid Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams t pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r t pins link inner n Edge)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (Direction axes)
local notation "W" => 60*logWidth r n
local notation "tileWidth" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "budget" => boundaryBudget S mass
local notation "cap" => seedBoxCapacity n r axes d degree
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation "outerPins" => Boundary.Pins S (d+1) (boundaryShape S (d+1)) W
local notation "proc" => Compiled.machine (SeedPlan.compiled plan)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- A single seed initializer and a single sparse history circuit work
simultaneously for every private verifier, row assignment and coefficient
table. Their accepted profile words are in bijection with the genuine
physical branches, with exactly the assigned terminal words and tensor sum. -/
theorem execute :
    ∃ f : Frame σ (outerPins 0), f.size≤2 ∧
      ((Q*(compile (proc).steps T le_rfl (repeatLeaf (fan S) f T)).size+
        Fintype.card (Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) ∧
      ∀ {g : ℕ} {len : Fin n} {state : Fin g} (privateInput : WiredWitness G len D axes d order state)
        (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
        (siteID : (privateInput.routedFine position).Site ↪ Fin ns)
        (edgeID : (privateInput.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
        (table : (seedBundle G axes d order position copies).Tables K) (x : σ → Bool),
        let a := Boundary.seedState S G d order position copies table (f.eval x)
        let fields := Boundary.seedBirthFields privateInput position tag siteID edgeID portID copies dB
        ∃ h : Boundary.Good budget 0 a,
          let leaf : Admissible (Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
              (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget) 0 := ⟨a,h⟩
          let history := packHistory leaf (proc).epoch T
          SiteCap a.route (fields false) false (seedPublicBase degree) ∧ SiteCap a.route (fields true) true mass ∧
          (∃ code : history.Index ≃ {y : Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => W)) T → Bool //
              flag (proc).steps T le_rfl (repeatLeaf (fan S) f T) x y = true},
            ∀ q, output (proc).steps T le_rfl (repeatLeaf (fan S) f T) x (code q).val = (history.term q).val.words) ∧
          ∀ y, (parallelPacks (fun _ : Fin ((fan S)^T) => a.pack)).tensor y =
            ∑ q, (flattenPack T (history.term q).val.pack).tensor y := by
  have hmass : mass ≤ 1+budget 0 := by rw [boundary_zero]; omega
  obtain ⟨f,cost,prepare⟩ := Boundary.exists_seed_birth_frame (d:=d) (G:=G) (order:=order) (w:=W)
    S position copies dB σ plan.fits plan.small budget hmass
  refine ⟨f,cost,plan.within f cost,?_⟩
  intro g len state privateInput tag ns ne np siteID edgeID portID table x a fields
  obtain ⟨ready,sparse,expanded⟩ := prepare privateInput tag siteID edgeID portID table x
  refine ⟨ready,?_⟩
  intro leaf history
  have initial : f.eval x = leaf.val.words := rfl
  let rep := Machine.represents (good := Boundary.Good (S:=S) (start:=d+1) (w:=W) (shape:=boundaryShape S (d+1))
    (bits:=fun _ : Fin (GridHosts.tileCount axes d) => copies*tileWidth) budget)
  let code := acceptedOuterBounded (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial
  refine ⟨sparse,expanded,⟨code,?_⟩,fun y => (proc).repeated_tensor leaf T le_rfl y⟩
  intro q
  exact acceptedOuterBounded_state (proc).epoch (fun _ _ => True) (proc).closed ⟨leaf,trivial⟩ (proc).profileCodec
    rep (proc).steps (proc).profileCorrect f x initial q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSeedRouteHeader
section
/-! # Route capacity of the real sparse seed profile and cube declaration

The seed compiler counts every guess bit on the actual repeated grid. A length-only
reserved profile puts those bits in their native tree order and fills unused positions
with zeros. The independent finite reference packet supplies the word-width and
team-subtotal bounds needed by the joint route header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch Packing Shortening Diagonal EnrichedOuter TeamScales
open VPVNP VPVNP.VerifierNetwork TeamContraction TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {n r d T copies headerFactor Q : ℕ}

/-- The physical bit positions that are actually counted by the seed compiler. -/
abbrev SeedSlot (S : SiteSchedule e) (n r d T : ℕ) :=
  Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n)) T

/-- All seed choices fit the actual sublinear sparse history bound, independent
of the private field data used by any later history. -/
theorem profile_card_lt (plan : SeedPlan S n r d T copies headerFactor Q) :
    (Fintype.card (SeedSlot S n r d T) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let f : Frame Unit (Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0) :=
    Frame.initial (fun _ => ())
  have small : f.size ≤ 2 := by simp [f]
  exact (Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _) |>.trans_lt (plan.within f small)

/-- A uniform reserved profile length depending only on the external length and processor count. -/
noncomputable def profileReserve (r n : ℕ) : ℕ := ⌊(r:ℝ)*(n:ℝ)^(92/100:ℝ)⌋₊

/-- The real child-then-root tree enumeration fits the uniform profile reservation. -/
theorem profile_order_fits (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j)) :
    broadcastWidth (fan S) widths T ≤ profileReserve r n := by
  have card : Fintype.card (SeedSlot S n r d T) = broadcastWidth (fan S) widths T :=
    (Fintype.card_congr (broadcastOrder (fan S) widths order T)).trans (Fintype.card_fin _)
  rw [← card]
  exact Nat.le_floor (plan.profile_card_lt.le)

/-- The physical seed flags, including private-input-dependent acceptance, are
preserved exactly by the zero-padded encoding used in the header. -/
theorem profile_valid (plan : SeedPlan S n r d T copies headerFactor Q) (widths : ℕ → ℕ)
    (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (ok : (SeedSlot S n r d T → Bool) → Prop) (passed : ok bits) :
    let live := broadcastOrder (fan S) widths order T
    validProfile live (plan.profile_order_fits widths order) ok
      (paddedProfile (reserve := profileReserve r n) live bits) :=
  ((acceptedPadded (broadcastOrder (fan S) widths order T) (plan.profile_order_fits widths order) ok) ⟨bits,passed⟩).property

/-- Every complete real seed header, including all padded profile positions, the
binary cube declaration and the true team subtotal array, fits the link bound.
The enumeration and padding are the ones consumed by the native profile RAM. -/
theorem header_capacity (plan : SeedPlan S n r d T copies headerFactor Q) {α : ℝ} {a w pin teams dim tally cap rest : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w)
    (widths : ℕ → ℕ) (order : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (bits : SeedSlot S n r d T → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    let live := broadcastOrder (fan S) widths order T
    let profile := paddedProfile (reserve := profileReserve r n) live bits
    validProfile live (plan.profile_order_fits widths order) (fun _ => True) profile ∧
      ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  intro live profile
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  have bound : (profileReserve r n : ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity)
  exact ⟨plan.profile_valid widths order bits (fun _ => True) trivial,
    fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims⟩

/-- For a larger profile used by the selected geometry program, the serialized
input-reference words alone pay for every reserved Boolean profile position. -/
theorem header_capacity_of_geometry {α : ℝ} {a w pin teams dim tally cap rest reserve k o b W : ℕ}
    (fits : BorderVNP.Cube.RouteRecords.HeaderFitsAt α a n) (hr : 1 ≤ r)
    (packet : ReferencePacket w pin) (room : packet.bits.length+rest+1+teams*(dim*tally) ≤ r)
    (capFit : cap < 2^w) (word : 1 ≤ W)
    (geometry : GeometryAdviceRate.packetWords k reserve o b*W ≤ r*width n (95/100:ℝ))
    (profile : Fin reserve → Bool) (raw : BorderVNP.Cube.Physical.Broadcast a (BorderVNP.Cube.alphabet α n) cap)
    (claims : Fin teams → Fin dim → ℕ) :
    ((BorderVNP.Cube.RouteRecords.emittedHeader profile raw tally claims 0).length : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have charged : reserve ≤ r*width n (95/100:ℝ) := by
    have includeBits : reserve ≤ GeometryAdviceRate.packetWords k reserve o b := by unfold GeometryAdviceRate.packetWords; omega
    exact (includeBits.trans (Nat.le_mul_of_pos_right _ word)).trans geometry
  have scale : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := by
    rw [Nat.cast_mul,show (19/20:ℝ) = 95/100 by norm_num]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
  have bound := ((Nat.cast_le (α := ℝ)).mpr charged).trans scale
  have room' := BorderVNP.Cube.RouteRecords.header_room_of_packet packet room
  exact fits (extra := 0) hr (by simpa using bound) capFit room'.1 room'.2 profile raw claims

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter TeamScales Crossing Epoch TeamContraction.ProcessorSlots
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ}

/-- The actual simultaneous epoch calibration, rounded packet count, and common
processor word admit every genuine seed profile and compact cube declaration,
with the reference packet and the transmitted team subtotals in their real widths. -/
theorem JointSchedule.eventually_seed_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ((s.τ:ℝ)/5) r n : ℕ) →
      let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
      ∀ {d T copies headerFactor batch pin dim tally rest : ℕ}
        (_plan : SeedPlan S n r d T copies headerFactor batch)
        (packet : ReferencePacket (b.physical.word n) pin),
        packet.bits.length+rest+1+R*(dim*tally) ≤ r →
        ∀ (widths : ℕ → ℕ)
          (order : ∀ k, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) k ≃ Fin (widths k))
          (bits : SeedPlan.SeedSlot S n r d T → Bool)
          (select : Packet cube.pred symbols blocks → Selector cube.pred cube.copies cube.h)
          (claims : Fin R → Fin dim → ℕ),
          let nativeOrder := broadcastOrder (fan S) widths order T
          let profile := paddedProfile (reserve := SeedPlan.profileReserve r n) nativeOrder bits
          ((RouteRecords.emittedHeader profile (broadcast cube.b cube.width select) tally claims 0).length : ℝ) ≤
            r*(n:ℝ)^(24/25:ℝ) := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1] with n room cap hn
  intro r R symbols W wire blocks d T copies headerFactor batch pin dim tally rest plan packet packetRoom widths order bits select claims
  have words : declarationCap cube.pred symbols blocks cube.b cube.h cube.width+1 < 2^b.physical.word n := (cap W wire).2
  exact (plan.header_capacity room.1 hn (stretch_one ..) packet packetRoom (Nat.lt_of_succ_lt words) widths order bits
    (broadcast cube.b cube.width select) claims).2

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCommonRouteHeader
section
/-! # A single physically parsed broadcast width before choosing a terminal history

The public volume, block count and declaration bound depend only on the
calibrated length. The reference packet controls the number of true tally
coordinates for each chart. All evaluation branches use the same positive
header format and the unit branch has the same physical width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.RouteRecords TeamContraction.ProcessorSlots

/-- The encoded branch and the raw native parse use exactly the same full
header width. The three parsed fields exhaust the transmitted positions after the branch bit. -/
theorem emitted_length {a d cap teams dim reserve : ℕ} (profile : Fin reserve → Bool)
    (raw : Broadcast a d cap) (tally : ℕ) (claims : Fin teams → Fin dim → ℕ) :
    (emittedHeader profile raw tally claims 0).length = width reserve a d cap teams dim tally := by
  rw [emittedHeader_length,width]
  omega

/-- At an admitted length, the public width of the raw input header is bounded
before any encoded word, branch selector or subtotal has been chosen. -/
theorem width_le_of_packet {α : ℝ} {a n r teams dim tally w pin cap reserve rest : ℕ}
    (fit : HeaderFitsAt α a n) (hr : 1 ≤ r) (profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ))
    (p : ReferencePacket w pin) (room : p.bits.length+rest+1+teams*(dim*tally) ≤ r) (capFit : cap < 2^w) :
    (width reserve a (alphabet α n) cap teams dim tally : ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) := by
  have bound := header_room_of_packet p room
  let raw : Broadcast a (alphabet α n) cap := ⟨fun _ => false,fun _ _ _ => false⟩
  let bits : Fin reserve → Bool := fun _ => false
  let claim : Fin teams → Fin dim → ℕ := fun _ _ => 0
  rw [← emitted_length bits raw tally claim]
  exact fit (extra := 0) hr (by simpa using profile) capFit bound.1 bound.2 bits raw claim

end TeamContraction.JointHeader.PositiveFields

namespace Diagonal

open Filter TeamScales Crossing Branch VPVNP VPVNP.BurstRAM
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.JointHeader TeamContraction.ProcessorSlots _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

open scoped Classical

universe u
variable {D m : ℕ} [NeZero D] {F : Type u} [Field F] {e : PaidIdentity F D m} {S : SiteSchedule e}
variable {extra E dlog Q A B j : ℕ} {ι : Type} [Fintype ι] {aux : ι → F} {q : ℕ}

set_option maxRecDepth 4000 in
/-- Choose the same calibrated packet reservation for all physical terminal
histories and then bound the full positive header of every actual field
reader. The threshold is chosen before the ground field, curve and payload. -/
theorem JointSchedule.eventually_common_route_header {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let T := f (adviceScale b.σ b.ρ n)
      let R := b.physical.teamsPred n+1
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      let cap := declarationCap cube.pred symbols blocks cube.b cube.h cube.width
      let reserve := SeedPlan.profileReserve r n
      let tally := b.physical.tally n
      cap+1 < 2^b.physical.word n ∧
      ∀ {l size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))} {common : CommonField e aux q l size ord}
        (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart R r (b.physical.multBits n) tally (b.physical.word n) (T+6)),
        reader.charge ≤ c*(T+1)^k →
        let dim := pairedTableParameters (l+1) size+Fintype.card (e.Entry ⊕ ι)
        let len := PositiveFields.width reserve cube.pred symbols cap R dim tally
        0 < len ∧ (len:ℝ) ≤ r*(n:ℝ)^(24/25:ℝ) ∧
          ∀ bits : List Bool, bits.length = len → bits.head? = some true →
            ∃! p : PositiveFields reserve cube.pred symbols cap R dim tally, p.bits = bits := by
  filter_upwards [s.eventually_routed_headers,b.eventually_declaration_room cube,eventually_ge_atTop 1,
    b.physical.eventually_nativePackets (G := e) (aux := aux) (q := q) f hf c k 1] with n header decl hn native
  intro r T R symbols X blocks cap reserve tally
  have word : cap+1 < 2^b.physical.word n := (decl X le_rfl).2
  refine ⟨word,?_⟩
  intro l size ord common chart prime alg reader charge dim len
  let packet := reader.nativePacket 0 0 0 0 0 (fun _ => 0)
  have budget := native chart reader charge 0 0 0 0 0 (fun _ => 0)
  change 1*(packet.bits.length+jointBudget packet.bits.length (b.physical.word n)+reader.charge+1+R*(dim*tally)) < r at budget
  have enough : packet.bits.length+(jointBudget packet.bits.length (b.physical.word n)+reader.charge)+1+R*(dim*tally) ≤ r := by omega
  have profile : (reserve:ℝ) ≤ r*(n:ℝ)^(19/20:ℝ) := by
    exact (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*(n:ℝ)^(92/100:ℝ))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)) (by positivity))
  exact ⟨by dsimp only [len,PositiveFields.width]; omega,
    PositiveFields.width_le_of_packet header.1 (stretch_one ..) profile packet enough (Nat.lt_of_succ_lt word),
    fun bits size tag => PositiveFields.unique_parse bits size tag⟩

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenTapeNamed
section
/-! # Immutable rows on the actual named histogram successor

The public slot of every retained site is its child slot plus the stride of the
child rectangle. The same integer is read from the true saved directory after
its edge-only dense reorder. Every inserted seed site lies beyond that retained
rectangle and begins with an empty inherited tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Shortening Shortening.Adaptive Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel
open PackedHistoryCircuit PackedHistoryCircuit.Normalized Epoch Epoch.Round Diagonal.ExternalSew Diagonal.CellEntries
open VPVNP.VerifierNetwork (Frame)

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {last high : ℕ}
variable {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type*}
variable {keep : ∀ t, path.NamedAt last high V E w P bits k Extra t → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, path.Node last high V E w k i}
variable (run : path.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
variable (hist : (run.program.stage i c).Index e)
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B)
variable {d d' : ℕ} (oldRoom : V i.val ≤ 2^d) (newRoom : k*V i.val ≤ 2^d')
variable (f : Frame (Fin k × Pins R B d) (Fin k × Pins R B d'))
variable (carry : Carries (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f) (x : Fin k × Pins R B d → Bool)
variable (states : ∀ j : Fin k, (c j).val.placed.pack.layout.Site → Site)
variable (image : ∀ j, S.Image (fun z => x (j,z)) ((c j).val.names.sites.trans Fin.valEmbedding) (states j))

omit [Fintype R] [Fintype B] in
include image in
theorem live_old (j : Fin k) (a : R) (ha : a ∈ S.rows) (enabled : x (j,.inl (a,.inl ())) = true) :
    ∃ u, owner (fun z => x (j,z)) a = ((Fin.castLEEmb oldRoom) u).val := by
  obtain ⟨v,hv⟩ := (image j).owners a ha enabled
  exact ⟨(c j).val.names.sites v,hv⟩

set_option maxHeartbeats 1600000 in
include carry image in
/-- At a retained site of the saved named state, the actual carried public array
contains every old record once, in the same physical order. -/
theorem retained_named (j : Fin k) (v : (c j).val.placed.pack.layout.Site) :
    let a := run.program.advance i c hist
    let store := (normalizedStage e (run.program.stage i c) hist).trans
      (Retains.store (namesStorage run.program run.saveNames i c hist))
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (store.site ⟨j,v⟩)).val =
      (states j v).rows.map marked := by
  intro a store
  have names := RowTrace.namedSuccessor_site run i c hist j v
  have key : (a.val.names.sites (store.site ⟨j,v⟩)).val =
      ((Fin.castLEEmb newRoom) (flat j ((c j).val.names.sites v))).val := by
    rw [names]
    change j.val*V i.val + ((c j).val.names.sites v).val = ((c j).val.names.sites v).val + V i.val*j.val
    ac_rfl
  rw [key,S.parallel_at,parallel_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image) j ((c j).val.names.sites v)]
  exact (image j).records v

set_option maxHeartbeats 1600000 in
include carry image in
/-- A seed-bank site in the saved dense result receives only newly emitted rows.
The carried old rectangles contain no live row with that site's key. -/
theorem seed_named (z : ((Cube D → Deck (path.asPath.depth last high (i.val+1)+1)) × (path.pattern i).bins.Bin))
    (v : TemplateSite e) :
    let a := run.program.advance i c hist
    let st := namesStorage run.program run.saveNames i c hist
    (S.parallel k).atSite ((f.eval x) ∘ parallelPin) (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = [] := by
  intro a st
  obtain ⟨_,seed,eqn⟩ := run.site_numbers i c
  have key := OAI.Computability.BorderVNP.Diagonal.ExternalSew.RowTrace.storedSiteName ((run.program.stage i c).result e hist) a.val.placed (run.directory i c hist)
    a.val.names (run.stored i c hist) (run.saved_names i c hist) (.inr ⟨z,v⟩)
  change (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val = ((run.directory i c hist).sites (.inr ⟨z,v⟩)).val at key
  have bound : k*V i.val ≤ (a.val.names.sites (st.site (.inr ⟨z,v⟩))).val := by
    rw [key,eqn hist (.inr ⟨z,v⟩)]
    exact Nat.le_add_right _ _
  rw [S.parallel_at]
  apply fresh_rows S (Fin.castLEEmb oldRoom) (Fin.castLEEmb newRoom) f carry x
    (live_old i c S oldRoom x states image)
  intro j u
  have fit := (flat j u).isLt
  change (flat j u).val ≠ _
  omega

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedOuterCompiledFieldRows
section
/-! # The compiled outer epoch supplies its complete physical row receipt

The subdivision frame's leaf names and the terminal frame's flattened return
names agree with the actual intrinsic private-program replay. Both are read
from the same completed compilation that generated the geometric pack and
histogram frames.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Diagonal.ExternalSew Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Catalog Adaptive PublicCapacity
open Packing.Inherited
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

theorem cable_heq {D n m s t a b : ℕ} {K P : Type} {bits : P → ℕ}
    {p : PlacedPack D P bits K (Cube D) a} {p' : PlacedPack D P bits K (Cube D) b}
    (dir : Directory p s n) (dir' : Directory p' t m)
    (hl : a=b) (hs : s=t) (hm : n=m) (hp : HEq p p') (hd : HEq dir dir') : HEq dir.cables dir'.cables := by
  subst b; subst t; subst m
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hd
  rfl

theorem same_val {X : Type*} {n m : ℕ} (f : X ↪ Fin n) (g : X ↪ Fin m) (hn : n=m) (he : HEq f g)
    (z : X) : (f z).val = (g z).val := by
  subst m
  obtain rfl := eq_of_heq he
  rfl

theorem installed_cable_heq {D d j : ℕ} {P K : Type} [CommSemiring K] {bits : P → ℕ} {L h : ℝ}
    (hh : 0<h) (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hh)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (lev : j=d)
    (hp : init.pack=p) (hr : HEq init.routes r) {s : Shape} (row : Rows s p.layout)
    (dummy : Fin s.edges → p.layout.Site) :
    let orig := RowTrace.sameRows (congrArg Pack.layout hp.symm) row
    let leaf := RowTrace.sameRows (congrArg (fun p => p.pack.layout) init.realizes.symm) (orig.siteRoutes init.routes h)
    HEq leaf.edge (RouteRows.initialDirectory p r row dummy hh).cables := by
  subst d; subst p
  obtain rfl := eq_of_heq hr
  rcases init with ⟨pack,route,realizes⟩
  subst z
  rfl

theorem returned_edge {D n m : ℕ} {K P : Type} {bits : P → ℕ}
    {p : Pack D P bits K} (outer : Shape) (shape : outer = ⟨n,m⟩) (rows : Rows ⟨n,m⟩ p.layout) (z : p.layout.Edge) :
    ((returnedRows (p := p) shape rows).edge z).val = (rows.edge z).val := by
  subst outer
  rfl

variable {D m start T t w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (port : Port (fan S) P t ↪ Fin np)
    (seeds : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

local notation3 "dir₀" => A.program.privateSiteRows port seeds
local notation3 "layout₀" => A.program.modelRows port seeds
local notation3 "next₀" => Flat.portRows S.rounds (Parallel.nestedPorts S.fanIn port S.rounds)

/-- The literal geometric compilation discharges every epoch field-row premise.
The next exterior directory uses the actual flattened child-and-port names. -/
noncomputable def Compilation.fieldRows : A.epoch.FieldRows dir₀ port next₀ where
  layout := layout₀
  inputCap c := (A.input c).edgeWidth
  inputRows c i z := by
    let run := (A.returned c).run
    let inp := A.input c
    let placed := (run.flat i).val.placed
    let rootDir := (run.flat i).val.names
    let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows (c i).val.dummy S.radius_pos
    have hnames : HEq rootDir raw := by
      dsimp only [rootDir,run]
      rw [(A.returned c).leaves]
      exact inp.names i
    have hl := S.start_level (offset S start t)
    have hphys := RouteRows.actual_initial S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i)
    have h₁ := cable_heq rootDir raw hl inp.siteWidth inp.edgeWidth hphys hnames
    have h₂ := installed_cable_heq S.radius_pos placed (run.initialSites i) (c i).val.pack
      (routes deep ht c i) hl (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy
    exact same_val rootDir.cables (A.epoch.installedFieldRows c i).edge inp.edgeWidth (h₁.trans h₂.symm) z
  outputCap := congrArg Shape.edges endShape
  outputRows c q z := by
    change (((A.returned c).rows q).edge z).val = _
    rw [(A.returned c).rows_eq q]
    exact returned_edge (p := flattenPack S.rounds (A.epoch.F.terminal (A.epoch.run c).flat q).pack)
      (shape (t+1)) endShape (Terminal.boundaryRows ((A.returned c).run.root q).val.names).flatten z
  inputPortCap := rfl
  inputPorts _ := rfl
  outputPortCap := rfl
  outputPorts _ := rfl

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0101
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedReportPacketMemory
section
/-! # The published original cell packet at each actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : RoutingISA.Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A public packet occupies the same addresses in any later RAM that
preserves its ordinary and reserved descriptor interval. -/
theorem CellMemory.at_checkpoint {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    {old newMem : ℕ → ℕ} (memory : CellMemory cell geometry last old)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi)
    (keep : ∀ addr, lo≤addr → addr<hi → newMem addr=old addr) :
    CellMemory cell geometry last newMem := by
  have retain (a : ℕ) (xs : List ℕ) (h₁ : lo≤a) (h₂ : a+xs.length≤hi) (stored : WordsAt old a xs) :
      WordsAt newMem a xs := by
    intro i
    exact (keep (a+i.val) (h₁.trans (Nat.le_add_right ..)) ((Nat.add_lt_add_left i.isLt a).trans_le h₂)).trans (stored i)
  have limits := memory.endAddress
  refine ⟨retain _ _ descriptors.1 (by have := descriptors.2; omega) memory.prefixDescriptors,
    retain _ _ words.1 words.2 memory.prefixWords,retain _ _ geom.1 geom.2 memory.geometry,?_,?_,limits⟩
  · apply (keep _ geom.1 ?_).trans memory.count
    have endAt := geom.2
    simp only [List.length_append,fieldList,List.length_cons] at endAt
    omega
  · apply retain _ _ (descriptors.1.trans (Nat.le_add_right ..)) _ memory.tail
    change cell.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks cell)).length+12≤hi
    exact limits ▸ descriptors.2


/-- Reading the original published packet through the count/use guesser gives
the same descriptor, public payload, geometry count and four reserved triples.
The proof applies to every native report return, including arbitrary count guesses. -/
theorem CellMemory.report_return {O : Type} {cell : Placed O} {geometry last lo hi : ℕ}
    (memory : CellMemory cell geometry last (readings m))
    (allocation : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (r : Returns prepareCellReports pub mac s m)
    (envelope : l.frame+35<lo ∧ hi≤banks.bankStart)
    (descriptors : lo≤cell.descriptorBase ∧ last≤hi)
    (words : lo≤cell.publicBase ∧ cell.publicBase+((Supplement.prefixParts cell).flatMap Part.publicBuffer).length≤hi)
    (geom : lo≤geometry ∧ geometry+(fieldList record cell.rows++fieldList vector cell.reports).length≤hi) :
    CellMemory cell geometry last (readings r.val.2.2) := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have image := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at image
  have keep (addr : ℕ) (lower : lo≤addr) (upper : addr<hi) : readings r.val.2.2 addr=readings m addr := by
    rw [image]
    exact (allocation.tape _ _).prepare_geometry_word _ addr (upper.trans_le envelope.2) (by have := envelope.1; omega)
  exact memory.at_checkpoint descriptors words geom keep

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedGlobalSparseLaunch
section
/-! # Physical signed report rows in the global call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA FragmentRows SparseExterior DiagonalTallyAllocation Diagonal.ExternalSew.Fragments

/-- The signed scanner has already written the exact bit tail and tail width.
Appending these returned words to the routed physical spans constructs the
live row consumed by the sparse exterior encoder. -/
noncomputable def ReportCell.BindingReadback.sparseRow {w i : ℕ} {orig : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor} (readback : report.BindingReadback cursor (readings orig))
    (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (cell : report.number < a.fragments.cells) (sameWidth : a.before.tailWidths=l.tailWidths)
    (bank : readings orig (f.host.cells+2*report.number+1)=report.external)
    (placed : report.external=a.cube.cellBank+report.number*a.cube.cellStride)
    (width : readings orig (f.supplied+report.number)=report.supplied)
    (full : report.supplied+report.tailWidth≤a.cube.cellStride)
    (six : readings orig (a.before.six+6*i)=report.number ∧ readings orig (a.before.six+6*i+2)=report.supplied)
    (ordered : Ordered report.supplied 0 (spans (f.stream (readings orig)) data report.number))
    (sources : ∀ z ∈ spans (f.stream (readings orig)) data report.number, z.Reads orig)
    (extent : (encode report.supplied report.bits 0 (spans (f.stream (readings orig)) data report.number)).length≤a.fragments.stride) :
    SparseCell a f orig data i := by
  refine ⟨⟨report.number,cell⟩,report.bits,bank.trans placed,?_,six.1,six.2.trans width.symm,?_,?_,sources,?_,?_⟩
  · simpa only [width,ReportCell.bits_length] using full
  · simpa only [sameWidth,ReportCell.bits_length] using readback.width
  · simpa only [width] using ordered
  · intro j hj
    change readings orig (readings orig (f.host.cells+2*report.number+1)+readings orig (f.supplied+report.number)+j) = _
    rw [bank,width]
    have read := readback.bits (⟨j,by simpa using hj⟩ : Fin (report.bits.map Bool.toNat).length)
    simpa only [List.getElem_map] using read
  · simpa only [width] using extent

end DiagonalTallyCellReports

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena SparseExterior TypedTaskBuilder
open Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)

variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)

/-- Label the actual compact received rows by their global cells. Values
outside this team's owner scan never enter a call on that processor. -/
noncomputable def SparseEmission.globalCells : ℕ → SparseExterior.Owned :=
  Function.extend (fun i : Fin num => idx i.val) (fun i => (rows i).owned (fit:=fit) (cells:=cells))
    (fun c => ⟨c,0,0,⟨0,[],[]⟩⟩)

/-- Looking up a compact task by its genuine global cell recovers its physical sparse row. -/
theorem SparseEmission.globalCells_at (i : Fin num) :
    e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
      rows (idx i.val) = (rows i).owned (fit:=fit) (cells:=cells) := by
  apply Function.Injective.extend_apply
  apply StrictMono.injective
  intro j k lt
  exact global_strict (R).toLayout (readings e.output) lt k.isLt

local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e rows

include ownerOrder in
/-- The actual bucket bounds, dense bank and received report imply all five
per-cell word/area obligations of the signed argument producer at each
global cell assigned to this team, including on nonpassing reports. -/
theorem SparseEmission.globalCells_bounds (c : ℕ) (hc : c < (R).cells) (belongs : (R).owner (readings e.output) c=(R).team) :
    let z := field c
    z.global=c ∧ z.field.bytes.length≤a.fragments.stride ∧ z.first+z.field.spans.length≤a.fragments.capacity ∧
      z.dense+z.field.width+z.field.tail.length≤a.fragments.start ∧
      ∀ r ∈ z.field.spans, r.source+r.bits.length≤a.fragments.start := by
  let i := (R).before (readings e.output) c
  have hi : i<num := (R).toLayout.before_strict (readings e.output) hc belongs
  let j : Fin num := ⟨i,hi⟩
  have atCell : idx j.val=c := global_at (R).toLayout (readings e.output) hc belongs
  have atRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j
  rw [atCell] at atRow
  simp only [atRow]
  let row := rows j
  have src := owned_bank_bounds a f (readings orig) row.number data row.tail row.bank row.full row.ordered
  exact ⟨(ownerOrder j).trans atCell,row.extent,e.triples_bound data row.number,src.2,src.1⟩

include ownerOrder in
/-- At every compact task the sparse writer starts on the real post-patch
memory with precisely the record indexed by the global call directory. -/
theorem SparseEmission.globalCells_initial {Site : Type} {u v k : ℕ}
    (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (placement : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) :
    ∀ i < num, (field (idx i)).Initial (batchLayout a frame ctl num) i patch.memory := by
  intro i hi
  let j : Fin num := ⟨i,hi⟩
  change (field (idx j.val)).Initial _ _ _
  rw [e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact e.initial_in_patch patch placement geo high hi (rows j) (ownerOrder j)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparseReportSources
section
/-! # The actual signed fragment rows in the native report and cell clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- Read the occupied source stream, packet width, sorted intervals and sampled tail on the
unique compact row of a global cell. The tail can contain any guess that reached the writer. -/
theorem SparseEmission.reportFields (length : Fin a.cube.cells → ℕ)
    (counts : ∀ i, (rows i).tail.length=length (rows i).number)
    (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    let z := (owned c.val).field
    z.spans=spans (f.stream (readings orig)) data c.val ∧ Ordered z.width 0 z.spans ∧ z.width<2^w ∧ z.tail.length=length c := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  dsimp only
  rw [cellRow]
  refine ⟨?_,(rows i).ordered,((orig (f.supplied+(rows i).number.val)).isLt),?_⟩
  · change spans _ _ (rows i).number.val=_
    rw [number]
  · exact (counts i).trans (congrArg length number)

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch

variable {Site E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows team frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B description : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

include ownerOrder in
set_option maxHeartbeats 1800000 in
/-- The returning fragment emitter and actual seven-word sparse producer supply all
cell counts, clocks' indexed source arrays, report widths and sorted spans. The
remaining inputs are the selected network's crossing and delivery bounds, its
public count fields, and the native scanner's occupied binding and bundle rows. -/
noncomputable def SparseReportSources.ofEmitted
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (located : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I Site ns (arena.cube.cells+1)) (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (L : ReportLayout) (rs : Fin arena.cube.cells → ReportCell L) (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(rs (rows j).number).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (digits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (hidden : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (sent : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin (rs c).bundles.length => j.1) (fun _ => description) recv incoming)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=team → extra c.val=bindingRows (rs c).bundles (cursor c))
    (bundles : ∀ c, owner c=team → bundleInputs w L description (rs c).bundles (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    SparseReportSources Site E I P a D label recv incoming assigned team description p d R H B src f bank rows₀ mem := by
  have reads (c : Fin arena.cube.cells) (hc : owner c=team) := e.reportFields rows ownerOrder (fun j => (rs j).tailWidth) rowTail c
    ((owners c).trans hc)
  have ownerTable := roster.compressed pub built arena rows₀ mem places geom extra fp image rfl le_rfl
  have countFit : src.layout.count=(rows₀).before mem (rows₀).cells := by rw [roster.layout]; exact roster.count
  exact ⟨z,bits,N,host,ne,np,nc,edge,port,ord,cables,located,pairBound,cells,places,geom,extra,rfl,rfl,roster.count,countFit,
    data,fun c h => (reads c h).1,fun c h => (reads c h).2.1,fun c h => (reads c h).2.2.1,
    ns,template,site,arg,emit,shape,pubRoom,descRoom,L,rs,cursor,base,source,counts,digits,fun c h => (reads c h).2.2.2,
    hidden,sent,congrArg CellDispatch.Frame.count ownerTable.frame,body,owners,bind,bundles,marked,ownedRows,typed⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedMeasuredField
section
/-! # Measured native fields of an arbitrary owned signed call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- At each true global owned cell the physical compressed field reads the
scanner's supplied-width scalar and the actual selected report tail. Each
span has a positive bit extent before any private generator has run. -/
theorem SparseEmission.measuredField (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    ∃ i : Fin num, (rows i).number=c ∧
    let field := (owned c.val).field
    field.width=readings orig (f.supplied+c.val) ∧ field.tail=(rows i).tail ∧
      Ordered field.width 0 field.spans ∧ ∀ span∈field.spans, 0<span.bits.length := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  refine ⟨i,number,?_⟩
  dsimp only
  rw [cellRow]
  refine ⟨?_,rfl,(rows i).ordered,fun s hs => stream_positive _ _ _ _ _ _ _ hs⟩
  change readings orig (f.supplied+(rows i).number.val)=_
  rw [number]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSparsePreparedReports
section
/-! # The charged report scanner on the selected global source-cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA


/-- Changing the sampled digits of a report assignment preserves every input
condition at the scanner entry, even when the new digits will fail in the cell. -/
theorem PreparedReportInput.of_same {w description : ℕ} {L : ReportLayout} {pub : Arg → Word w}
    {m : Memory w} {cs ds : List (ReportCell L)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (same : eraseReportBits cs=eraseReportBits ds) :
    PreparedReportInput pub m ds q description := by
  have count : cs.length=ds.length := by
    simpa only [eraseReportBits,tapeCells_length] using congrArg List.length same
  refine ⟨seed.framePointer,seed.first,count ▸ seed.seeded,seed.frameRoom,seed.controlRoom,count ▸ seed.headerRoom,
    seed.rawRoom,?_⟩
  intro tape
  have words : tapeCells tape 0 cs=tapeCells tape 0 ds := by
    simpa only [eraseReportBits,redecode] using congrArg (tapeCells tape 0) same
  exact words ▸ seed.inputs tape

/-- The erasure used by the native report scanner ignores an independently
chosen input tape and offset at every cell of the selected list. -/
theorem eraseReportBits_localTapes {α : Type*} {L : ReportLayout} (indices : List α) (source : α → ReportCell L)
    (tape : α → ℕ → Bool) (start : α → ℕ) :
    eraseReportBits (indices.map fun i => (source i).withTape (tape i) (start i)) =
      eraseReportBits (indices.map source) := by
  have aux (p : ℕ) : tapeCells (fun _ => false) p (indices.map fun i => (source i).withTape (tape i) (start i)) =
      tapeCells (fun _ => false) p (indices.map source) := by
    induction indices generalizing p with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,tapeCells,redecodeCell,ReportCell.withTape_tailWidth,ih]
  exact aux 0

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Read the arrays of the same sparse submission after transporting its
existential witness across a reached prefix. The native scanner's rows retain
both their candidate values and their original allocation shapes. -/
structure SparseReportSources.LocalReadback (geometry : ℕ → ℕ) (places : ℕ → CellPacket.Placed Site)
    (extra : ℕ → List CellSparse.Record) (submitted : ℕ → SparseExterior.Owned) {layout : ReportLayout}
    (atCell : Fin a.cells → ReportCell layout) (original sampled : List (ReportCell layout)) : Prop where
  /-- The selected scanner's native count and use field layout. -/
  layoutEq : S.layout=layout
  /-- Global placed sparse packets, before compaction by owner. -/
  placedEq : S.places=places
  /-- Addresses of the original public geometry. -/
  geometryEq : S.geometry=geometry
  /-- Exact emitted supplemental records. -/
  extraEq : S.extra=extra
  /-- Raw physical field proposal at every owned global ordinal. -/
  cellsEq : S.cells=submitted
  /-- All sampled report digits on the underlying uncompressed cell array. -/
  reportsEq : HEq S.reports atCell
  /-- The local scanner enumerates the same candidate sequence as the typed packets. -/
  sampledEq : HEq (S.reportRows (team:=team)) sampled
  /-- The original report allocation is valid on this exact selected array. -/
  same : HEq (eraseReportBits original) (eraseReportBits (S.reportRows (team:=team)))

/-- The charged scanner sees the increasing global-cell list produced by its
actual owner scan. Only the entries retained in this team enter the list. -/
theorem SparseReportSources.reportRows_scan (atCell : ℕ → ReportCell S.layout) (who : ℕ → ℕ)
    (names : ∀ c : Fin a.cells, who c.val=owner c)
    (rows : ∀ c, owner c=team.val → S.reports c=atCell c.val) :
    S.reportRows=((List.range a.cells).filter (fun c => decide (who c=team.val))).map atCell := by
  let ord := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  let ids := List.ofFn fun i : Fin (l.before mem l.cells) => globalCell l.toLayout mem i.val
  have same : S.reportRows=ids.map atCell := by
    simp only [SparseReportSources.reportRows,ids,List.map_ofFn,Function.comp_def]
    apply congrArg List.ofFn
    funext i
    exact (rows (ord i).val (ord i).property).trans (congrArg atCell
      (SparseExterior.programOrder_val l mem owner team.val S.cellCount S.teamID S.owners i))
  apply same.trans
  apply congrArg (List.map atCell)
  apply (globalCell_prefix l.toLayout mem l.cells le_rfl).trans
  rw [S.cellCount]
  apply List.filter_congr
  intro c hc
  have bound : c<a.cells := List.mem_range.mp hc
  rw [S.teamID,show l.owner mem c=who c from (S.owners ⟨c,bound⟩).trans (names ⟨c,bound⟩).symm]

/-- If the cell list of the charged native scan is a sampled version of the
returned physical source list, it uses that source's actual scanner input. -/
theorem SparseReportSources.preparedReports {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (cs : List (ReportCell S.layout)) (seed : PreparedReportInput pub buf cs q description)
    (picked : ∀ c, owner c=team.val → S.reports c=source c.val)
    (same : eraseReportBits cs=eraseReportBits (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source)) :
    PreparedReportInput pub buf S.reportRows q description := by
  apply seed.of_same
  rw [S.reportRows_scan source who names picked]
  exact same

/-- On a genuine sampled cell list the four controls and all its candidate-
dependent inputs are those of the source scan, in its original global order. -/
theorem SparseReportSources.preparedAtLocalTapes {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (seed : PreparedReportInput pub buf (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source) q description)
    (tape : ℕ → ℕ → Bool) (start : ℕ → ℕ)
    (picked : ∀ c, owner c=team.val → S.reports c=(source c.val).withTape (tape c.val) (start c.val)) :
    PreparedReportInput pub buf S.reportRows q description := by
  exact S.preparedReports (fun i => (source i).withTape (tape i) (start i)) who names _ seed picked
    (eraseReportBits_localTapes _ source tape start).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalLocalSparseReportLaunch
section
/-! # The sparse and report clocks on one actual native report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch
open Packing.BundleDirectory DiagonalTallyCellReports.ReportDirectory

variable {E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {r : ℕ} (u : Fin (r+1)) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows u.val frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows u.val frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (dir : Packing.Directory.Layout)
    (places : ℕ → Placed (Fin dir.entries)) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows u.val frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=u.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

variable {J : ℕ} (L : ReportLayout) (home : Fin J → Fin arena.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (tape : ℕ → Bool) (position : ℕ → ℕ)
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "sample" => fun c : Fin arena.cube.cells => (baseRow c.val).withTape tape (position c.val)

include ownerOrder in
omit [Fintype A] in
set_option maxHeartbeats 1800000 in
/-- On this particular native report proposal, the physical private-entry table
pays for the placed opaque boxes and the source report rows. The same increasing
global owner scan supplies the scanner input, for all sampled count and use
bits and the corresponding per-cell tape positions. -/
theorem SparseReportSources.localLaunch
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row bank)=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin arena.cube.cells => places c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (arena.cube.cells+1))
    (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(baseRow (rows j).number.val).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=u.val → extra c.val=bindingRows (((sample) c).bundles) (cursor c))
    (bundles : ∀ c, owner c=u.val → bundleInputs w L dir.description (((sample) c).bundles) (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=u.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    {buf : Memory w} {q : ReportCursor}
    (seed : PreparedReportInput pub buf
      (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) q dir.description) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a D label recv incoming assigned u.val dir.description p d R H B src f bank rows₀ mem,
      S.LocalReadback (team:=u) geom places extra cells (sample)
        (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits)
        (((List.range arena.cube.cells).filter (fun c => decide ((rows₀).owner mem c=u.val))).map
          (fun c => (baseRow c).withTape tape (position c))) ∧
      PreparedReportInput pub buf (S.reportRows (team:=u)) q dir.description := by
  let hidden := dir.privateBitDelivery pp lp _ boxRows.entry Fin.valEmbedding recv incoming located boxRows.received literal descriptionFits
  have groupCount (c : Fin arena.cube.cells) : (((sample) c).bundles).length=(sourceRows home c.val).length := by
    simp only [ReportCell.withTape,tapeBundles_length,sourceCell,List.length_map]
  let reports := dir.reportBitDelivery pp lp home _ groupCount bundleEntry sentTo recv incoming located literal descriptionFits
  have tails (j) : (rows j).tail.length=(((sample) (rows j).number).tailWidth) :=
    (rowTail j).trans (ReportCell.withTape_tailWidth ..).symm
  let S := SparseReportSources.ofEmitted e rows ownerOrder pub built places geom extra D label recv incoming assigned
    src roster fp image ownedRows typed N host edge port ord cables (physicalRows ▸ located) pairBound template site arg emit
    shape pubRoom descRoom L (sample) cursor base source tails counts fieldDigits hidden reports body owners bind bundles marked
  let atCell := fun c => (baseRow c).withTape tape (position c)
  have scanned := S.reportRows_scan (team:=u) atCell ((rows₀).owner mem) owners (fun _ _ => rfl)
  have shape : eraseReportBits (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) =
      eraseReportBits (S.reportRows (team:=u)) := by
    rw [scanned]
    exact (eraseReportBits_localTapes _ baseRow (fun _ => tape) position).symm
  refine ⟨S,⟨rfl,rfl,rfl,rfl,rfl,heq_of_eq rfl,heq_of_eq scanned,heq_of_eq shape⟩,?_⟩
  exact S.preparedAtLocalTapes (team:=u) baseRow ((rows₀).owner mem) owners seed (fun _ => tape) position (fun _ _ => rfl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedReportOwner
section
/-! # The actual numbered processor of each reported original power slot -/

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
noncomputable local instance filteredReportTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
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

/-- The actual final cell receiving the original named sidecar, obtained by
tracking this source tile through all selected public compression stages. -/
noncomputable def originalReportCell (j : Fin N) : Fin C :=
  cell ((enrichedOuterHosts M bottom q).site ⟨(origin j).1,Eq.mpr (congrArg Network.Site installed) (origin j).2⟩)

/-- The numbered tally and the actual native source map assign this occurrence
to the same processor on the current path, including selector-dependent labels. -/
theorem numbered_report_owner (i : Fin copies) (u : Fin (fan₀^T) × WeightSites (k+1) _ r (Fin.last k)) :
    let j := numberedOriginalReportSlots count param (i,u)
    let words := (tag₀).words.number batch₀ param scalar
    routedPowerOwner (numberTables param scalar (tag₀).tags) words label owners path j =
      owners (label (originalReportCell (cell := cell) p fit position free count M bottom installed q origin
        (W.weightRow position origin u)) (chosen cb cs path.2.2.2.1)) := by
  let old := originalReportSlots fan₀ T copies (Nat.clog 2 (r*(2*k+1)+1)) (i,u)
  let base₀ := base (Gadget := Gadget) p fit W position bottom installed
  let source := GridPlacement.cell position W.route (W.routedPowerSite position u.2)
  have named : origin (W.weightRow position origin u) = (u.1,source) := origin.apply_symm_apply _
  have where₀ : (base₀ (z u.1)).words.site ((i,()),u.2) = Eq.mpr (congrArg Network.Site installed) source :=
    (Tracked.castLayout_power_site installed.symm (W.bundle position copies (z u.1)) ((i,()),u.2)).trans
      (congrArg (Eq.mpr (congrArg Network.Site installed)) (W.bundle_power_site position (z u.1) i u.2))
  have here := enrichedSewn_power_owner (SewnTape.wiring p fit free pins) axes gridDepth order position count M bottom installed
    y hy pos base₀ hg q z (cell := cell) path label owners old
  have idx := (portEquiv fan₀ (Fin copies × Unit) T).apply_symm_apply (u.1,i,())
  change pathOwner label owners path (.inl ((tag₀).words.site ((numberSlot batch₀ param).symm (numberSlot batch₀ param old)))) = _
  rw [Equiv.symm_apply_apply]
  let process (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :=
    owners (label (cell v) (chosen cb cs path.2.2.2.1))
  let kept := (enrichedOuterHosts M bottom q).site
  let address (b : Fin (fan₀^T) × (Fin copies × Unit)) :=
    process (kept ⟨b.1,(base₀ (z b.1)).words.site (b.2,u.2)⟩)
  let original (b : Fin (fan₀^T) × (Fin axes → Deck (gridDepth+2))) :=
    process (kept ⟨b.1,Eq.mpr (congrArg Network.Site installed) b.2⟩)
  have where' := congrArg (fun v : bottom.val.pack.layout.Site => process (kept ⟨u.1,v⟩)) where₀
  exact here.trans ((congrArg address idx).trans (where'.trans (congrArg original named).symm))


end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubePrimitiveScales
section
/-! # Scaled operands of the selected cube's native memory allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

/-- The rounded alphabet, exterior volume and block count used by the native
header installation have positive size. Its million-scaled team budget fits
the actual arithmetic word. -/
theorem JointSchedule.eventually_cube_primitives {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      let X := R*exterior ξ r n
      let blocks := blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1))
      1 ≤ symbols ∧ symbols ≤ n ∧ R ≤ n ∧ 1 ≤ X ∧ X ≤ (r*n+1)^2 ∧
        0 < blocks ∧ 1000000 < 2^b.physical.word n ∧ 1000000*X < 2^b.physical.word n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 1000000 2,eventually_ge_atTop 1]
    with n lengths room hn
  intro r R ξ symbols X blocks
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have τpos : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xpos : 0 < 1-ξ := by dsimp only [ξ]; linarith only [s.alpha_small,s.tau_small]
  have sy : 0 < symbols := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _)
  have sb : symbols ≤ n := Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le one
    (by linarith only [s.alpha_small] : 3*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have teams : R ≤ n := by
    have bounded := lengths.teams.2.trans ((Real.rpow_le_rpow_of_exponent_le one
      (by linarith only [s.alpha_small] : 2*(s.α:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
    exact_mod_cast bounded
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
      (by dsimp only [ξ]; linarith only [τpos] : 1-ξ ≤ 1))
    simpa [TeamScales.width] using upper
  have lanePos : 1 ≤ TeamScales.width n (1-ξ) := Nat.le_floor (by simpa using Real.one_le_rpow one xpos.le)
  have hr := stretch_one b.ρ n
  have xp : 0 < X := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hr lanePos)
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have size : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (teams.trans nn) ((Nat.mul_le_mul_left r lane).trans (Nat.le_succ _))
  have blockPos : 0 < blocks := Nat.ceil_pos.mpr (div_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.mul_pos cube.block_pos (pow_pos (pow_pos sy _) _))))
  have million := (Nat.mul_le_mul_left 1000000 size).trans_lt room.2.2.1
  exact ⟨sy,sb,teams,xp,size,blockPos,(Nat.le_mul_of_pos_right _ xp).trans_lt million,million⟩

/-- The actual fixed cube allocates at least one endpoint bit in each packet
bank, including a packet whose selector or supply width is zero. -/
theorem FixedCube.packet_bank_pos {K : Type*} [Field K] (cube : FixedCube K) :
    0 < Cube.Tally.bankWidth cube.pred cube.b cube.h cube.copies cube.width := by
  have ends : 0 < Fintype.card (Cube.Ends cube.pred)*(cube.h*cube.b) :=
    Nat.mul_pos Fintype.card_pos cube.block_pos
  unfold Cube.Tally.bankWidth Cube.Tally.supplyBase
  omega

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeSelectedWorkspace
section
/-! # The selected native cube allocation on the real rounded terminal arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open GeometryAdvice

/-- The demand stream is reserved before the geometry packet. Its candidate
count therefore fits the already checked geometry end, including empty rows. -/
theorem candidates_le_geometry_stop (dir : Packing.Directory.Layout) (next profile gates outputs width w : ℕ) :
    dir.candidates ≤ Allocation.stop (next+7*dir.candidates) profile gates outputs width w := by
  dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp]
  omega

/-- Primitive arrays of the concrete arena. The native router has one possible
row per candidate and one per strict symbol pair. The cell stride covers all
supplied bits, the report interval and the opaque descriptions. -/
def selectedSizes (base symbols traffic cells cables candidates teams r n profile : ℕ) : Sizes :=
  ⟨base,symbols,traffic,cells,cables,candidates+symbols.choose 2,teams,3*(r*n)^2+1,profile⟩

theorem selectedSizes_bound {base symbols traffic cells cables candidates teams r n profile : ℕ}
    (hr : 1 ≤ r) (baseFit : base ≤ 2*r*n) (sy : symbols ≤ n) (volume : traffic ≤ (r*n+1)^2)
    (cs : cells ≤ r*n) (es : cables ≤ r*n) (cand : candidates ≤ base) (team : teams ≤ n) :
    (selectedSizes base symbols traffic cells cables candidates teams r n profile).Le (4*(r*n+1)^2) := by
  have rn : n ≤ r*n := Nat.le_mul_of_pos_left _ hr
  have sq : r*n ≤ (r*n+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  have pair : symbols.choose 2 ≤ (r*n+1)^2 := by
    rw [Nat.choose_two_right,pow_two]
    apply (Nat.div_le_self _ _).trans
    exact Nat.mul_le_mul ((sy.trans rn).trans (Nat.le_succ _)) ((Nat.sub_le symbols 1).trans ((sy.trans rn).trans (Nat.le_succ _)))
  have stride : (r*n)^2 ≤ (r*n+1)^2 := Nat.pow_le_pow_left (Nat.le_succ (r*n)) 2
  have pos : 1 ≤ (r*n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [selectedSizes,Sizes.Le]
  rw [Nat.mul_assoc] at baseFit
  omega

end RoutingISA.CubeArena

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- On the actual terminal cell and cable counts, one address word accommodates
the entire selected arena. The only placement input is the end of the concrete
geometry workspace, bounded by the selected cover workspace theorem. The row
extent covers the true compact directory for every placement. -/
theorem JointSchedule.eventually_selected_cube_workspace {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        0 < arena.header.d ∧ 0 < arena.header.blocks ∧ 1000000 < 2^w ∧ 1000000*X < 2^w ∧
          arena.stop < 2^w ∧ ∀ pp lp, (dir.directory pp lp).length+symbols.choose 2 ≤ arena.maxRows := by
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    eventually_selected_word cube.pred cube.b cube.h cube.copies cube.width 4 2 E,eventually_ge_atTop 1]
    with n scalars geometry selected hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  refine ⟨scalars.1,scalars.2.2.2.2.2.1,scalars.2.2.2.2.2.2.1,scalars.2.2.2.2.2.2.2,
    ?_,fun pp lp => Nat.add_le_add_right (dir.directory_length_le pp lp) _⟩
  exact selected r sizes hr tuple

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCubeHistogramRoom
section
/-! # Word room for every candidate histogram on the selected geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing Cover Packing PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule RoutingISA.CubeArena _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ}

set_option maxRecDepth 4000 in
/-- Uniform accumulator room for all raw in-range declarations, including candidates that the
capacity or subsequent row checks reject. The independent data budget is the three live source
fields of the literal directory. -/
theorem JointSchedule.eventually_selected_histogram_room {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) dlog Q A B j) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := R*exterior ((s.τ:ℝ)/5) r n
      let symbols := Cube.alphabet s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      ∀ (dir : Directory.Layout) (next profile gates outputs width : ℕ),
        let base := GeometryAdvice.Allocation.stop (next+7*dir.candidates) profile gates outputs width w
        base ≤ 2*r*n →
        let sizes := selectedSizes base symbols X cells cables dir.candidates R r n profile
        let arena := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        1000000*(arena.stop+3*R*(r*n))+2*arena.stop < 2^w := by
  obtain ⟨e,fit⟩ := uniform_exponent cube.pred cube.b cube.h cube.copies cube.width
  let degree := max (2*e) 2
  let factor := 1000002*6^e+3000000
  filter_upwards [b.eventually_cube_primitives cube,eventually_compiled_dimensions S s,
    b.eventually_word_capacity factor degree,eventually_ge_atTop 1] with n scalars geometry words hn
  intro r R w X symbols start V T cells cables dir next profile gates outputs width base baseFit sizes arena
  have hr := stretch_one b.ρ n
  have bounds := geometry r hr
  have small := bounds.2.2.1
  have teams := (b.sizes hn).1
  change R = TeamScales.teams s.α s.τ (S.fanIn^S.rounds) n at teams
  rw [← teams] at small
  change routingRows (boundary S start T) cells ((S.fanIn^S.rounds)^T*V) (R*V) ≤ r*n at small
  unfold routingRows CellAddressCircuit.count at small
  have cellFit : cells ≤ r*n := by omega
  have cableFit : cables ≤ r*n := by dsimp only [cables]; omega
  have tuple : sizes.Le (4*(r*n+1)^2) :=
    selectedSizes_bound hr baseFit scalars.2.1 scalars.2.2.2.2.1 cellFit cableFit
      (candidates_le_geometry_stop dir next profile gates outputs width w) scalars.2.2.1
  let z := r*n+1
  have zz : 1 ≤ z^2 := Nat.one_le_pow _ _ (by omega)
  have six : 4*z^2+2 ≤ 6*z^2 := by omega
  have ar : arena.stop ≤ 6^e*z^(2*e) := by
    have p := (fit _ sizes tuple).trans (Nat.pow_le_pow_left six e)
    simpa only [mul_pow,← pow_mul] using p
  have roomE : z^(2*e) ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_left ..)
  have roomD : z^2 ≤ z^degree := Nat.pow_le_pow_right (by dsimp only [z]; omega) (le_max_right ..)
  have rb : R ≤ z := (scalars.2.2.1).trans ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _))
  have product : R*(r*n) ≤ z^2 := by rw [pow_two]; exact Nat.mul_le_mul rb (Nat.le_succ _)
  have stop := ar.trans (Nat.mul_le_mul_left _ roomE)
  have data := product.trans roomD
  apply lt_of_le_of_lt _ words.2.2.1
  dsimp only [factor]
  rw [Nat.add_mul]
  calc
    _ = 1000002*arena.stop+3000000*(R*(r*n)) := by ring
    _ ≤ 1000002*(6^e*z^degree)+3000000*z^degree := Nat.add_le_add (Nat.mul_le_mul_left _ stop) (Nat.mul_le_mul_left _ data)
    _ = _ := by ring

end Diagonal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedEpochTags
section
/-! # Private birth observations after one entire compiled enriched epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Diagonal.CellEntries Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Site.Programs PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

universe u

variable {D m start T exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E] [Fintype P]
    [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (F : Epoch.{u} deep ht good V w) (rows : F.F.SiteRows) {oldCap newCap : ℕ}
    (oldPort : Port (fan S) P t ↪ Fin oldCap) (nextPort : Port (fan S) P (t+1) ↪ Fin newCap)
    (layout : F.FieldRows rows oldPort nextPort)
    (y : e.Entry → E) (hy : ∀ p : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry p = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y p = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)


include layout in
/-- All retained private tapes in the active outer epoch implement the
specialized tag on every local input, while enforcing precisely the original
independent choices at its retained child hosts. -/
theorem privatePrograms_tagModels (tag : ∀ j : Fin (fan S), @Tracked _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp ((c j).val.pack.layout))
    (pred : ∀ j : Fin (fan S), (c j).val.pack.layout.Site → (ℕ → Bool) → Prop)
    (prior : ∀ j, TagModels (c j).val.pack.layout (c j).val.rows.edge oldPort (old j) (@Tracked.tags _ _ _ (Port (fan S) Team t) Param Gadget (Replay.batchFinite (fan S) Team t) inferInstance exp _ (tag j)) num (pred j)) (q : F.F.Hist (F.run c).flat) :
    TagModels (F.term c q).val.pack.layout (F.term c q).val.rows.edge nextPort
      (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num
      (carryPred (enrichedEpochHosts (F.run c) F.saveNames q).site (fun v => pred v.1 v.2)) := by
  let : Fintype (Port (fan S) Team t) := Replay.batchFinite (fan S) Team t
  let : Fintype (Port (fan S) Team (t+1)) := Replay.batchFinite (fan S) Team (t+1)
  let run := F.run c
  let initial := F.installedPrivatePrograms rows c old
  let input i := EnrichedSiteReplay.installed run i (tag i)
  let kept i := enrichedInstalledHosts run.flat run.initialSites run.originalPack i
  let p i := carryPred (kept i).site (pred i)
  have model := F.F.flatPrivatePrograms_tagModels F.saveNames rows layout.layout y hy pos num run.flat initial input p
    (F.installedPrivatePrograms_tagModels rows oldPort nextPort layout c old num tag pred prior) q
  let keep := normalizedHosts F.F (namesStorage F.F F.saveNames) run.flat q
  have joint : carryPred keep.site (fun v => p v.1 v.2) =
      carryPred (enrichedEpochHosts run F.saveNames q).site (fun v => pred v.1 v.2) :=
    (congrArg (carryPred keep.site) (carryPred_parallel kept (fun v => pred v.1 v.2)).symm).trans
      (carryPred_trans (Retains.parallel kept).site keep.site (fun v => pred v.1 v.2))
  have changed := TagModels.changePrivate (instFintypeProd (Fin (fan S)) (Port (fan S) P t))
    (portFintype (k:=fan S) (P:=P) (b:=t+1)) (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q))
    (Flat.portRows S.rounds (rows.ports S.rounds)) (F.F.flatPrivatePrograms F.saveNames rows (num ∘ pos) run.flat initial q)
    (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ model
  have result := TagModels.renumber (F.term c q).val.pack.layout (layout.layout.edges S.rounds (run.root q)) (Flat.portRows S.rounds (rows.ports S.rounds))
    (F.privatePrograms rows c old (num ∘ pos) q) (@Tracked.tags _ _ _ (Port (fan S) Team (t+1)) Param Gadget (Replay.batchFinite (fan S) Team (t+1)) inferInstance exp _ (EnrichedOuterReplay.emit F y hy pos c tag q)) num _ changed
    (F.term c q).val.rows.edge nextPort layout.outputCap layout.outputPortCap (layout.outputRows c q) layout.outputPorts
  intro v
  exact (result v).congrPred fun g => Iff.of_eq (congrFun (congrFun joint v) (extendWork g))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end
end
