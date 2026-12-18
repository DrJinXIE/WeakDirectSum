module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
-- Local amalgamation of OpenAI/math sources. Original notices follow.
public import OAI.Grouped.G053
public import OAI.Grouped.G042
public import OAI.Fused.W0082
public import OAI.Grouped.G050
public import OAI.Grouped.G041
public import OAI.Grouped.G054
public import OAI.Grouped.G048
public import OAI.Grouped.G047
public import OAI.Grouped.G044
public import OAI.Grouped.G055
public import OAI.Grouped.G051
public import OAI.Grouped.G046
public import OAI.Compact.P120
public import OAI.Compact.P015
public import OAI.Fused.W0078
public import OAI.Grouped.G035
public import OAI.Grouped.G027

@[expose] public section

-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorOpenedHostWords
section
/-! # Real post-host supplied words across the remaining finite opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing BorderVNP.Cube


/-- The true bundle and control writer preserve each word from the host
scatter inside the selected cell deck, including both crossing endpoints
and the original free-port operands. -/
theorem Layout.opened_host_word (a : Layout) {w : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {regs : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112 ≤ a.cube.header.header)
    (opened : Returns OpenSuffix.code pub mac regs entry) (c : Fin a.cube.cells)
    (j : Fin a.cube.cellStride) :
    let k := a.cube.cellBank+c.val*a.cube.cellStride+j.val
    readings opened.val.2.2 k=OpenSuffix.hostImage (pub 0).val (readings entry) k := by
  intro k
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation H a.before past placed.ranges placed.bundles placed.four placed.six
  have below : k<a.cube.stop := by
    have limit := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at limit
    change a.cube.cellBank+c.val*a.cube.cellStride+j.val<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    have := j.isLt
    omega
  apply HostScatter.read_host_after_controls H ready opened.property k
  · exact Or.inl (below.trans_le deck.ranges)
  · exact Or.inl (below.trans_le deck.bundles)
  · have start := first.trans (OAI.Computability.BorderVNP.FiniteEvaluator.CubeAllocation.host_order a.cube).1
    have four := deck.four
    have six := deck.six
    simp only [CellControlRows.Layout.outputs,ready.controlBase]
    dsimp only [k] at *
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankWeightedHistory
section
/-! # Transporting a site's storage cost through an enriched outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Epoch.Round

/-- The chosen storage cost and the separate expanded work at each physical site. -/
def Site.Programs.weightedFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) (weight : Site → ℕ) : RecordData N :=
  ⟨fun v => weight (pr v).program,fun v => (pr v).program.expandedLoad⟩

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2300000
set_option maxRecDepth 3000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (weight : Site → ℕ) (F : ℕ) (ex : Bool)

local notation3 "Fields" => fun {Q : Type} [Fintype Q] {bw : Q → ℕ} {N : Network D Q bw} (pr : Site.Programs N) =>
  pr.weightedFields weight

/-- A capacity certificate on the exact installed program of one outer epoch. -/
abbrev StepCapacity : Prop := ∀ n hn (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) B,
  (∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) → ∀ q,
  SiteCap ((M n hn).term c q).val.route (Fields ((M n hn).privatePrograms (rows n hn) c old number q)) ex (F*B)

private theorem step_capacity (cert : M.StepCapacity rows number weight F ex) {n : ℕ} (hn : n<T)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B : ℕ)
    (hchild : ∀ j, SiteCap (c j).val.route (Fields (old j)) ex B) (q : (M.epoch n c).Index) :
    SiteCap ((M.epoch n c).term q).val.route (Fields (M.stepPrivatePrograms rows number hn c old q)) ex (F*B) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y)
      (h : ∀ j : y.Index, SiteCap (y.term j).val.route (Fields (f j)) ex (F*B)) :
      ∀ j : z.Index, SiteCap (z.term j).val.route (Fields ((Eq.mpr (congrArg family he) f) j)) ex (F*B) := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number) (cert n hn c old B hchild) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- The routed tile cap follows the same outer histogram ordinals as the actual
site programs, with one factor per completed epoch. -/
theorem historyPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (Fields (M.historyPrivatePrograms rows number bottom base n hn q)) ex (F^n*B) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hbase
  | succ n ih =>
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let pr := fun j => M.historyPrivatePrograms rows number bottom base n (Nat.le_of_succ_le hn) (q.1 j)
    rw [pow_succ',Nat.mul_assoc]
    exact M.step_capacity rows number weight F ex cert (Nat.lt_of_succ_le hn) child pr (F^n*B)
      (fun j => ih (Nat.le_of_succ_le hn) (q.1 j)) q.2

/-- Flattening the terminal ports preserves the storage cost on the exact returned site programs. -/
theorem terminalPrivatePrograms_weightedCap (cert : M.StepCapacity rows number weight F ex) (B : ℕ)
    (hbase : SiteCap bottom.val.route (Fields base) ex B) (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten (Fields pr) ex (F^T*B) := by
  intro state pr tile
  let fields := Fields (M.historyPrivatePrograms rows number bottom base T le_rfl q)
  have flat := SiteRoutes.flatten_records (k := fan S) (b := T) state.pack ex fields.prior fields.payload
    (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
  exact (congrArg (1+·) flat).le.trans (M.historyPrivatePrograms_weightedCap rows number weight F ex bottom base cert B hbase T le_rfl q tile)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicHistory
section
/-! # Public descriptor capacity through the actual enriched outer history

The genuine subdivided site programs pay for their newly installed ties and
relay rows. The normalized replay then follows the machine's original branch
ordinals, its chosen cable sorts, and its final routing. Only public fields,
guards, and references enter the resulting routed descriptor cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- The actual enriched terminal programs are bounded from their original child programs
in descriptor mode, including subdivision, both cable orders, and the final route. -/
theorem privatePrograms_bankCap (ex : Bool) (B : ℕ) (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields ex B)
    (q : E.F.Hist (E.run c).flat) :
    SiteCap (E.term c q).val.route (E.privatePrograms rows c old number q).bankFields ex (S.publicProgramFactor*B) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let init := 1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hfan⟩ 1)
  have start := E.installedPrivatePrograms_bank_within rows c old ex B hchild
  have raw := E.F.flatPrivatePrograms_bankRecords E.saveNames rows number (fun i => (S.source.pattern i).record)
    E.records ex init (by dsimp [init]; positivity) run.flat data leaf (fun _ _ => ⟨le_rfl,le_rfl⟩) start q (run.output.out q)
  let pr := E.privatePrograms rows c old number q
  let fields : RecordData (E.term c q).val.pack.layout := pr.bankFields
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _ (E.term c q).val.pack
    (E.term c q).val.route fields ex (S.publicProgramFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out q).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  exact (raw tile).trans_eq (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; dsimp only [init]; ring)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem stepCapacity (ex : Bool) : M.StepCapacity rows number Site.publicNodes S.publicProgramFactor ex :=
  fun n hn c old B cap => (M n hn).privatePrograms_bankCap (rows n hn) number c old ex B cap

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Both the descriptor and expanded modes have a fixed per-epoch multiplier
on the attained program, starting from its actual bottom public fields and work. -/
theorem historyPrivatePrograms_bankCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).bankFields ex (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_weightedCap rows number Site.publicNodes S.publicProgramFactor ex bottom base
    (M.stepCapacity rows number ex) B hbase n hn q

/-- Descriptor-mode cap on each actual selected outer program. Its prior counts the
public row words, guard words, and references printed by that program. -/
theorem historyPrivatePrograms_publicCap (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) :
    SiteCap ((packHistory bottom M.epoch n).term q).val.route
      (M.historyPrivatePrograms rows number bottom base n hn q).bankFields false (S.publicProgramFactor^n*B) :=
  M.historyPrivatePrograms_bankCap rows number bottom base false B hbase n hn q

/-- Sum of the genuinely printed public row words in an actual routed tile of the
terminal history, with the same original profile ordinal and bottom public budget. -/
theorem historyPrivatePrograms_publicWords (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom M.epoch n).Index) (tile) :
    let state := ((packHistory bottom M.epoch n).term q).val
    let pr := M.historyPrivatePrograms rows number bottom base n hn q
    1+testedWidth (fun v => (CellSparse.Packet.fieldList CellSparse.Packet.record (pr v).program.rows).length)
      (fun v => reduceMove (depth S start n) (state.route.origin v) = tile) ≤ S.publicProgramFactor^n*B := by
  intro state pr
  have fields := publicWords_le_localRecords state.pack.layout (fun v => (pr v).program) pr.bankFields.prior
    pr.bankFields.payload (fun _ => le_rfl) (fun v => reduceMove (depth S start n) (state.route.origin v) = tile)
  exact (Nat.add_le_add_left fields 1).trans (M.historyPrivatePrograms_publicCap rows number bottom base B hbase n hn q tile)

/-- Both budgets survive the genuine final flattening from nested copy ports to
their row-major flat numbers, for the returned physical programs. -/
theorem terminalPrivatePrograms_bankCap (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields ex B)
    (q : (packHistory bottom M.epoch T).Index) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let pr := M.terminalPrivatePrograms rows number bottom base q
    SiteCap state.route.flatten pr.bankFields ex (S.publicProgramFactor^T*B) :=
  M.terminalPrivatePrograms_weightedCap rows number Site.publicNodes S.publicProgramFactor ex bottom base
    (M.stepCapacity rows number ex) B hbase q

/-- The final cell's exact public directory load is bounded for any injective
integer numbering of the actual rounded host tiles, including vacant cells. -/
theorem terminalPrivatePrograms_publicLoad (B : ℕ) (hbase : SiteCap bottom.val.route base.bankFields false B)
    (q : (packHistory bottom M.epoch T).Index) (code : (Cube D → Deck (depth S start T+1)) ↪ ℕ) (c : ℕ) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let N := (flattenPack T state.pack).layout
    let pr := M.terminalPrivatePrograms rows number bottom base q
    let tile := fun v => reduceMove (depth S start T) (state.route.origin v)
    1+FinalCell.publicLoad N (fun v => code (tile v)) (fun v => (pr v).program) c ≤ S.publicProgramFactor^T*B := by
  intro state N pr tile
  have bound := M.terminalPrivatePrograms_bankCap rows number bottom base false B hbase q
  by_cases h : ∃ t, code t = c
  · obtain ⟨t,rfl⟩ := h
    simp only [FinalCell.publicLoad,Function.Embedding.apply_eq_iff_eq]
    have zeroPayload : localRecords N false (fun v => (pr v).program.publicNodes) (fun _ => 0) (fun v => tile v = t) =
        localRecords N false pr.bankFields.prior pr.bankFields.payload (fun v => tile v = t) := rfl
    rw [zeroPayload]
    exact bound t
  · have empty (v : N.Site) : code (tile v) ≠ c := fun eq => h ⟨_,eq⟩
    have hz : FinalCell.publicLoad N (fun v => code (tile v)) (fun v => (pr v).program) c = 0 := by
      simp [FinalCell.publicLoad,localRecords,testedWidth,empty]
    rw [hz,Nat.add_zero]
    exact (Nat.le_add_right 1 _).trans (bound 1)

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPrivateScalarHistory
section
/-! # Scalar fields on every attained outer site program

A fixed cover-neighborhood bound controls the old bin population even on empty
hooks. Every birth fits the current expanded tile budget and every retention
fits its site's new extent. The site extent is also charged to the expanded
tile of the actual returned route.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The number of nearby tile names needed by any one inner stage, fixed by the schedule. -/
noncomputable def SiteSchedule.populationFactor : ℕ :=
  ∑ i : Fin S.rounds, (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose

private theorem programFactor_pos : 0 < S.publicProgramFactor := by
  unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
  positivity

namespace EnrichedOuter

universe u

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape}
    {W : ℕ → Type} [∀ j, Fintype (W j)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start}

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w)

/-- The geometry certificate on the installed crossing stages of an enriched epoch. -/
abbrev Measures : Prop := ∀ i c, Nonempty ((E.F.stage i c).Measurements S.positiveFanIn S.saving S.tolerance
  (S.source.pattern i).mean (S.source.pattern i).motion)

variable (rows : E.F.SiteRows) (number : e.Entry → ℕ)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)

/-- All records in the actual program returned by this epoch meet the scalar invariant.
The bound L covers the full expanded epoch starting from the supplied child cap. -/
theorem privatePrograms_scalarBound (hm : 0 < m) (measured : E.Measures) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : E.F.Hist (E.run c).flat) :
    ∀ v, let s := (E.privatePrograms rows c old number q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let run := E.run c
  let leaf := E.installedPrivatePrograms rows c old
  let data := fun i => (leaf i).bankFields
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let init := 1040*subdiv*B
  let C := fun i => (S.source.pattern i).record
  let stages := (1+∑ i, loadMultiplier e*C i*S.fanIn)^S.rounds
  let f := stages*init
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (hchild ⟨0,fanPos⟩ 1)
  have hi : 0 < init := by dsimp [init,subdiv]; positivity
  have eq : (1+S.finalCap)*f = S.publicProgramFactor*B := by
    change (1+S.finalCap)*(stages*(1040*subdiv*B)) = 1040*((1+S.finalCap)*stages*subdiv)*B
    ring
  have hbig : f ≤ L := ((Nat.le_mul_of_pos_left f (show 0 < 1+S.finalCap by omega)).trans_eq eq).trans large
  have leafCap := E.installedPrivatePrograms_bank_within rows c old true B hchild
  have initial := nestedPrivatePrograms_forall (fun x => (E.view 0 x).pack) (fun s => s.ScalarBound (max U (max 1 s.size)))
    _ run.flat leaf (E.installedPrivatePrograms_scalarBound rows c old U hscalar)
  apply E.F.replayPrivatePrograms_scalarBound E.saveNames rows number hm C E.records init hi L S.populationFactor U hbig
    ?_ limit S.rounds le_rfl run.flat data leafCap _ initial q
  intro i states hist prior payload s cap a
  have N := measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving
  have found := N.choose_spec S.positiveFanIn (fun j => E.view i.val (states j)) s (measured i states).some hist prior payload L cap a
  have card : N.choose ≤ S.populationFactor := Finset.single_le_sum
    (f := fun j => (measured_population_cap (I := Cube D) (B := (S.source.pattern j).bins.Bin) e S.saving).choose)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact found.trans (Nat.mul_le_mul_right L card)

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
    (M : Machine.{0,u} deep good V w) (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)

private theorem step_scalarBound (hm : 0 < m) {n : ℕ} (hn : n<T) (measured : (M n hn).Measures)
    (c : Fin (fan S) → Admissible good n) (old : ∀ j, Site.Programs (c j).val.pack.layout) (B L U : ℕ)
    (large : S.publicProgramFactor*B ≤ L) (limit : birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hchild : ∀ j, SiteCap (c j).val.route (old j).bankFields true B)
    (hscalar : ∀ j v, let s := (old j v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (M.epoch n c).Index) :
    ∀ v, let s := (M.stepPrivatePrograms rows number hn c old q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  let family (z : ProfileSum (Admissible good (n+1))) := (j : z.Index) → Site.Programs (z.term j).val.pack.layout
  let Q := fun s : Site => s.ScalarBound (max U (max 1 s.size))
  have carry {z y : ProfileSum (Admissible good (n+1))} (he : z = y) (f : family y) (h : ∀ j v, Q (f j v).program) :
      ∀ j : z.Index, ∀ v, Q (((Eq.mpr (congrArg family he) f) j) v).program := by
    subst y
    exact h
  have he : M.epoch n c = (M n hn).choice c := dite_eq_left hn
  exact carry he ((M n hn).privatePrograms (rows n hn) c old number)
    ((M n hn).privatePrograms_scalarBound (rows n hn) number c old hm measured B L U large limit hchild hscalar) q

variable (bottom : Admissible good 0) (base : Site.Programs bottom.val.pack.layout)

/-- Uniform raw scalar bound through every attained outer epoch. The sole numerical
growth in the tile budget is the schedule's fixed exponential factor. -/
theorem historyPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (n : ℕ) (hn : n≤T) (q : (packHistory bottom M.epoch n).Index) :
    ∀ v, let s := (M.historyPrivatePrograms rows number bottom base n hn q v).program
         s.ScalarBound (max U (max 1 s.size)) := by
  induction n with
  | zero => exact hbase
  | succ n ih =>
    let hn' := Nat.le_of_succ_le hn
    let child := fun j => (packHistory bottom M.epoch n).term (q.1 j)
    let old := fun j => M.historyPrivatePrograms rows number bottom base n hn' (q.1 j)
    have large : S.publicProgramFactor*(S.publicProgramFactor^n*B) ≤ S.publicProgramFactor^T*B := by
      rw [←Nat.mul_assoc,←pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (programFactor_pos S) hn)
    exact M.step_scalarBound rows number hm (Nat.lt_of_succ_le hn) (measured _ _) child old (S.publicProgramFactor^n*B)
      (S.publicProgramFactor^T*B) U large limit
      (fun j => M.historyPrivatePrograms_bankCap rows number bottom base true B hcap n hn' (q.1 j)) (fun j => ih hn' (q.1 j)) q.2

/-- Every numerical word actually printed by a terminal program fits the maximum
of the scalar limit and its final expanded tile budget, before final cell relocation. -/
theorem terminalPrivatePrograms_scalarBound (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B)
    (limit : let L := S.publicProgramFactor^T*B
      birthScalarLimit e L (S.populationFactor*L) ≤ U)
    (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U (max 1 s.size))) (q : (packHistory bottom M.epoch T).Index) (v) :
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U (S.publicProgramFactor^T*B)) := by
  let state := ((packHistory bottom M.epoch T).term q).val
  let pr := M.historyPrivatePrograms rows number bottom base T le_rfl q
  let tile := fun u => reduceMove (depth S start T) (state.route.origin u)
  have h := M.historyPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap limit hbase T le_rfl q v
  have cap := M.historyPrivatePrograms_bankCap rows number bottom base true B hcap T le_rfl q (tile v)
  have loaded := payload_incoming_le state.pack.layout pr.bankFields.prior pr.bankFields.payload v (fun u => tile u = tile v) rfl
  have extent : (pr v).program.size ≤ pr.bankFields.payload v+incoming state.pack.layout v :=
    Nat.add_le_add (Nat.le_add_right _ _) (pr v).size.le
  have bound : max 1 (pr v).program.size ≤ S.publicProgramFactor^T*B :=
    max_le ((Nat.le_add_right 1 _).trans cap) (extent.trans (loaded.trans ((Nat.le_add_left _ 1).trans cap)))
  exact fun a ha => (h a ha).trans (max_le_max_left _ bound)

/-- A closed local scalar limit from the physical bottom word limit and the routed
expanded budget. Its coefficient is fixed before the number of outer epochs. -/
theorem terminalPrivatePrograms_localScalars_of_extent (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, let s := (base v).program
      s.ScalarBound (max U₀ (max 1 s.size)))
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) := by
  intro L C
  let U := max U₀ (C*(L+1))
  have budget : L+S.populationFactor*L+1 ≤ (S.populationFactor+2)*(L+1) := by ring_nf; omega
  have scaled : birthScalarLimit e L (S.populationFactor*L) ≤ C*(L+1) :=
    (birthScalarLimit_le e L (S.populationFactor*L)).trans
      ((Nat.mul_le_mul_left _ budget).trans_eq (by dsimp [C]; ring))
  have bound : L ≤ C*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp [C]; positivity))
  have h := M.terminalPrivatePrograms_scalarBound rows number bottom base hm measured B U hcap
    (scaled.trans (le_max_right ..)) (fun v a ha => (hbase v a ha).trans (max_le_max_right _ (le_max_left ..))) q v
  exact fun a ha => (h a ha).trans (max_le le_rfl (bound.trans (le_max_right ..)))

/-- A uniform scalar bound on the bottom itself suffices for the same terminal word limit. -/
theorem terminalPrivatePrograms_localScalars (hm : 0 < m) (measured : ∀ n hn, (M n hn).Measures) (B U₀ : ℕ)
    (hcap : SiteCap bottom.val.route base.bankFields true B) (hbase : ∀ v, (base v).program.ScalarBound U₀)
    (q : (packHistory bottom M.epoch T).Index) (v) :
    let L := S.publicProgramFactor^T*B
    let C := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    (M.terminalPrivatePrograms rows number bottom base q v).program.ScalarBound (max U₀ (C*(L+1))) :=
  M.terminalPrivatePrograms_localScalars_of_extent rows number bottom base hm measured B U₀ hcap
    (fun v a ha => (hbase v a ha).trans (le_max_left ..)) q v

end Machine
end EnrichedOuter
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorPinnedRawInput
section
/-! # Computing the raw finite schedule inputs from the reached publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {R r lit link inner n w nt ng o : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
    (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

local notation "wf" => Wiring.transferFrame G u header dst
local notation "pf" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "mc" => TeamSiteEvents.macros lib fuel

/-- The actual returning geometry processor retains the copied bit string,
all signed extension words, and the native team ID before private placement.
These are the inputs to the label-arena bound on the published table. -/
theorem FrontReceipt.geometry_boot {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {copy : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mc bank (processorMemory pf w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension copy pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(G.pinLayout u ib hb sb).count ≤ fresh) :
    BootPins pub wf extension copy z.val.2.2 := by
  obtain ⟨inputs,_,read⟩ := receipt.route_sources G u ext ib hb sb header dst pub bank lib ret fuel
    frameEnd indexStart liveStart endBank
  exact ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,read,receipt.headerAt⟩

end FiniteDiagonal

namespace RoutingISA.Evaluator

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs FiniteDiagonal

variable {W e s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame} (task : SignedTaskArena.Layout)
    (old : Fin 81 → Word W) (dir : Directory.Layout)
    (fresh gates outputs width off ell raw team subtotal : ℕ) (historyBits : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (R X origin next gap : ℕ) (start mid : Memory W)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network e P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables n task.cube.cells d k b σ) {x : σ → Bool}
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)

local notation3 (prettyPrint := false) "a" => SignedTaskArena.Layout.cube task
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "addr" => controlsBase origin (a).cables (a).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "q" => privateLayout frame origin (a).cables (a).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "t" => bases origin (a).cables (a).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (q).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (t).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "after" => Directory.ISA.publish mid frame next rows
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (a).cables (a).cells
local notation3 (prettyPrint := false) "extra" => signedProfileExtension task old dir origin (a).cables (a).cells raw team subtotal fresh historyBits.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (historyBits++DeclarationBits.spelling word) claims) pad

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- After the reached private table and seven-word publication, the header
addresses, chooser rows and the two physical cube-buffer operands meet the
scheduler input predicate even on an incorrect declaration. -/
theorem SlottedWriter.signed_pinned_input
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0<(a).cells)
    (block : ∀ key, bits (live key)=dir.block) (destinations : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pins : Pins.Layout} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter a dir pp lp pins pub mid next host id size)
    (beforeBoot : BootPins pub f extra copy start) (publishedBoot : BootPins pub f extra copy after)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (hdr : Header frame origin (a).cables (a).cells dir.entries (readings start))
    (demand : readings start (frame+8)=next) (pointer : readings start (frame+92)=addr)
    (controls : ∀ i : Fin 28, readings start (addr+i.val)=task.controls i.val)
    (prior : frame+112 ≤ next) (front : frame+112 ≤ f.dst) (copied : f.dst+(copy).length ≤ next)
    (span : next+7*dir.candidates ≤ origin) (endCables : origin+(a).cables*3 ≤ (a).publicBase)
    (placed : (q).Image (readings start) dir.entries (readings mid)) (fit : (q).Fits W (readings start))
    (dims : dir.teams≤2^W ∧ dir.processors≤2^W ∧ dir.fields≤2^W ∧ dir.literal<2^W ∧
      (a).cells≤2^W ∧ (a).cellStride≤2^W) (count : (rows).length<2^W)
    (shape : (a).header=geometryInputs fresh historyBits.length gates outputs width W (a).header.d (a).n (a).header.blocks (a).b (a).h (a).s)
    (secondary : addr+10 < (a).header.header) (two : 2 ≤ (a).header.d)
    (replay : (a).ReplayRoom W frame) (teamCount : f.teams=R+1) (teamArena : (a).teams=R+1)
    (budget : (prev 0).val=X) (million : 1000000 < 2^W) (scaled : 1000000*X*(R+1) < 2^W)
    (processors : 0 < dir.processors) (payload : 0 < dir.block) (fieldsMax : dir.fields≤2)
    (rawSpace : 1000000*((a).stop+3*dir.teams*(dir.processors*dir.literal))+2*(a).stop < 2^W)
    (records : (rows).length+(a).header.d.choose 2 ≤ (a).maxRows)
    (envelope : LabelIndex.wordEnvelope (a).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    SignedPrep.PinnedRawInput (ar := task.cube) (D := dir) («pp» := pp) («lp» := lp) (pub := pub)
      (slotted := mid) (base := next) f prev fresh gates outputs width off ell addr historyBits claims pad word R X := by
  have hlen := dir.directory_length_le pp lp
  have room : next+7*(rows).length ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hlen) next).trans span
  have geo : origin ≤ addr := by simp [controlsBase,bases]; omega
  have low : next ≤ origin := (Nat.le_add_right ..).trans span
  have numbers := slotted_row_words writer dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2
  have lab := labelPrefixFits_published a prev fresh historyBits.length gates outputs width off ell start mid beforeBoot
    N cell aux siteID edgeID portID F net ids small hk hb positive dir original live block destinations fields tails
    origin next gap img hdr demand prior copied (.inl (by omega)) endCables
    (by have h := replay.primary; omega) replay.alphabet replay.stopFit envelope placed fit room count numbers
  obtain ⟨_,_,_,_,cellCount⟩ := chooser_header (readings start) mid rows hdr demand (by omega) (by omega) placed count
  obtain ⟨ptr,ctrl⟩ := directoryPublished_controls dir pp lp (fun j => task.controls j.val) prior span placed pointer controls
  rw [ptr] at ctrl
  exact ⟨publishedBoot,shape,replay.primary,by omega,two,Nat.pos_of_mul_pos_right replay.payload,replay.positive,
    replay.stopFit,lab,cellCount,teamCount,teamArena,budget,million,scaled,secondary,
    ⟨ptr,(ctrl 9).trans task.consumer_words.2.2.1,(ctrl 10).trans task.consumer_words.2.2.2.1⟩,
    processors,payload,fieldsMax,rawSpace,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedCompilationRow
section
/-! # Numeric port rows across the actual compiled site epoch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover Epoch Epoch.Round Shortening Adaptive Packing Shortening.PublicCapacity
open PackedHistoryCircuit PackedHistoryCircuit.Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m start T t : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {V E cap budget : ℕ → ℕ} {w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ j : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn j}
    (A : Boundary.Compilation (bits := bits) deep ht budget V E cap w endShape nodes)
    (c : Fin (fan S) → Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
      (shape := shape) (w := w) budget) t)

set_option maxHeartbeats 1800000 in
/-- Reading the host row from the actual post-frame directory gives the
incoming child's row plus its static offsets through the inner rectangles.
The digits and rectangle sizes are independent of the chosen histogram. -/
theorem compiledEpoch_row (q : A.program.program.Hist ((A.returned c).run.flat))
    (i : Fin (fan S)) (p : Port (fan S) P t) :
    ((A.epoch.term c q).val.rows.site ((A.epoch.term c q).val.pack.layout.attach (i,p))).val =
      flatOffset (fun j (a : Fin S.fanIn) => a.val*V j) S.rounds i +
        ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val := by
  let returned := A.returned c
  let F := A.program.program
  let stride := fun j (a : Fin S.fanIn) => a.val*V j
  let read (j : ℕ) (a : Boundary.Inner S start t V E cap w P bits j) (p : Port S.fanIn (Port (fan S) P t) j) :=
    (a.val.names.sites (a.val.placed.pack.layout.attach p)).val
  have advance (j : ℕ) (hj : j < S.rounds) (child : Fin S.fanIn → Boundary.Inner S start t V E cap w P bits j)
      (hist : (F.system.choose j hj child).Index) (a : Fin S.fanIn) (port : Port S.fanIn (Port (fan S) P t) j) :
      read (j+1) ((F.system.choose j hj child).term hist) (a,port) = stride j a + read j (child a) port :=
    namedSuccessor_row A.program ⟨j,hj⟩ child hist a port
  have inside := assignedRows_flat F.system stride read advance S.rounds le_rfl returned.run.flat q (i,p)
  have leaf : read 0 (returned.run.flat i) p = ((c i).val.rows.site ((c i).val.pack.layout.attach p)).val :=
    (congrArg (fun a => read 0 (a i) p) returned.leaves).trans ((A.input c).originalSiteRow i p)
  exact (returned.rows_attach q (i,p)).trans (inside.trans (congrArg (flatOffset stride S.rounds i + ·) leaf))

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalEnrichedOriginalRowOuter
section
/-! # Terminal row of an original port in the actual compiled outer machine

The source compiler provides the site-row displacement at every combining
stage. Its inner and outer row-major copy numbers give a fixed public sum of
these displacements, while each true histogram selects its own physical
terminal pack. This applies to the machine's public transcript and to the
equivalent packing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter

open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
variable {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w : ℕ} (C : SelectedSchedule.Compiled bits deep budget cap w)

local notation "Admit" => Admissible (Boundary.Good (S := S) (start := start) (bits := bits)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget)

/-- Displacement of one of the outer node's input bundles, obtained from its
successive digits in the actual allocated inner rectangles. -/
noncomputable def compiledOffset (S : Normalized.SiteSchedule e) (start t : ℕ) (i : Fin (fan S)) :=
  flatOffset (fun j (a : Fin S.fanIn) => a.val*(SelectedSchedule.before S start t j).sites) S.rounds i

set_option maxHeartbeats 1400000 in
/-- The genuine compiled machine reads the row of an original port at the
sum of its public copy displacements and the row in the selected leaf. -/
theorem compiledFlat_row (n : ℕ) (hn : n ≤ T) (flat : Fin ((fan S)^n) → Admit 0)
    (q : (C.machine.system.histories n hn (leavesEquiv (fan S) _ n flat)).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := state C.machine.system n hn (leavesEquiv (fan S) _ n flat) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 +
        ((flat z.1).val.rows.site ((flat z.1).val.pack.layout.attach z.2)).val := by
  let read (n : ℕ) (s : Admit n) (p : Port (fan S) P n) := (s.val.rows.site (s.val.pack.layout.attach p)).val
  exact assignedRows_flat C.machine.system (compiledOffset S start) read
    (fun t ht c q i p => compiledEpoch_row (C.atLevel t ht) c q i p) n hn flat q z

/-- The physical row at a repeated bottom input, stated directly on the
actual finite system histogram used by the transcript checker. -/
theorem compiledRepeated_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) :
    ∀ q : (C.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index, ∀ z : Fin ((fan S)^n) × P,
    let root := state C.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  rw [← OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Machine.flat_repeat bottom n]
  exact compiledFlat_row C n hn (fun _ => bottom)

/-- The same numeric row in the packHistory index used for the physical
tensor and the terminal receiving-site injection. -/
theorem compiledPack_row (bottom : Admit 0) (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom C.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × P) :
    let root := (packHistory bottom C.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + (bottom.val.rows.site (bottom.val.pack.layout.attach z.2)).val := by
  let eqv := outerEquiv (T := T) bottom C.machine.epoch n hn
  have hx := compiledRepeated_row C bottom n hn
  rw [C.machine.system_eq] at hx
  have h := outerEquiv_state bottom C.machine.epoch n hn (eqv.symm q)
  change (packHistory bottom C.machine.epoch n).term (eqv (eqv.symm q)) = _ at h
  rw [eqv.apply_symm_apply] at h
  let read (s : Admit n) := (s.val.rows.site (s.val.pack.layout.attach ((portEquiv (fan S) P n).symm z))).val
  exact (congrArg read h).trans (hx (eqv.symm q) z)

section Grid

variable {tiles : ℕ} {portWidth : Fin tiles → ℕ}
variable (compiled : SelectedSchedule.Compiled portWidth deep budget cap w)
variable (bottom : Admissible (Boundary.Good (S := S) (start := start) (bits := portWidth)
  (shape := SelectedSchedule.boundaryShape S start) (w := w) budget) 0)
variable (order : ∀ p : Fin tiles, (bottom.val.rows.site (bottom.val.pack.layout.attach p)).val = p.val)
include order

/-- For the initial tile-indexed port bank, the within-bundle row is the
actual original tile ordinal. -/
theorem compiledRepeated_gridRow (n : ℕ) (hn : n ≤ T)
    (q : (compiled.machine.system.histories n hn (repeatLeaf (fan S) bottom n)).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := state compiled.machine.system n hn (repeatLeaf (fan S) bottom n) q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledRepeated_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

/-- Tile-indexed receiving row on the genuine selected pack history. -/
theorem compiledPack_gridRow (n : ℕ) (hn : n ≤ T) (q : (packHistory bottom compiled.machine.epoch n).Index)
    (z : Fin ((fan S)^n) × Fin tiles) :
    let root := (packHistory bottom compiled.machine.epoch n).term q
    (root.val.rows.site (root.val.pack.layout.attach ((portEquiv (fan S) (Fin tiles) n).symm z))).val =
      flatOffset (compiledOffset S start) n z.1 + z.2.val := by
  exact (compiledPack_row compiled bottom n hn q z).trans (congrArg (_ + ·) (order z.2))

end Grid
end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedTerminalDescriptionPayload
section
/-! # Compiled private selectors charge the payload of the actual retained box

The row used by the delivery directory and the original-site injection
used by the physical record bound agree on each complete packing history.
Its original description length is consequently paid at the same receiving
vertex that the native placement program reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Shortening Shortening.Adaptive Shortening.PublicCapacity Packing
open BorderVNP.Epoch BorderVNP.Epoch.Round Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Normalized EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e}
    {start T w : ℕ} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (dir : Directory.Layout) {pw : Fin dir.sites → ℕ}
    (compiled : SelectedSchedule.Compiled pw deep budget cap w)
    (bottom : Admissible (Boundary.Good (S:=S) (start:=start) (shape:=SelectedSchedule.boundaryShape S start)
      (w:=w) (bits:=pw) budget) 0)
    (count : dir.entries=(fan S)^T*dir.sites) (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)
    (initial : ∀ i, bottom.val.pack.layout.attach i = order i)
    (named : ∀ i, (bottom.val.rows.site (order i)).val = i.val)
    (q : (packHistory bottom compiled.machine.epoch T).Index)

local notation "sh" => SelectedSchedule.boundaryShape S start T
local notation "off" => flatOffset (compiledOffset S start) T

include initial named in
/-- The checked public slot for each original private description equals
the true stable site number of the physical retained-box injection. -/
theorem originalDescription_selector (positive : 0<(sh).sites) (j : Fin dir.entries) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    originalPins positive off ((finCongr count) j) = s.rows.site (old j) := by
  intro s old
  let z : Fin ((fan S)^T) × Fin dir.sites := finProdFinEquiv.symm ((finCongr count) j)
  let h := enrichedOuterHosts compiled.machine bottom q
  have id : s.rows.site ((flattenPack T s.pack).layout.attach z) = s.rows.site (old j) :=
    congrArg s.rows.site ((h.attach z).trans (congrArg (fun v => h.site ⟨z.1,v⟩) (initial z.2)))
  have row := compiledPack_gridRow compiled bottom (fun i => (congrArg (fun v => (bottom.val.rows.site v).val) (initial i)).trans (named i))
    T le_rfl q z
  have oi := originalPin_value positive off z _ row.symm
  rw [show finProdFinEquiv z = (finCongr count) j from finProdFinEquiv.apply_symm_apply _] at oi
  exact oi.trans id

include initial named in
/-- The native selector's identified receiver carries the charged original
description. This combines the schedule's true numeric lookup with the
preserved scalar fields of the same physical packing history. -/
theorem originalDescription_charged (positive : 0<(sh).sites) (base : RecordData bottom.val.pack.layout)
    (room : ∀ v, dir.description ≤ base.payload v) :
    let s := ((packHistory bottom compiled.machine.epoch T).term q).val
    let old := originalDescriptionRows compiled.machine bottom q dir count order
    (∀ j, originalPins positive off ((finCongr count) j) = s.rows.site (old j)) ∧
    ∀ j, dir.description ≤ (compiled.machine.historyFields bottom base T q).payload (old j) :=
  ⟨originalDescription_selector dir compiled bottom count order initial named q positive,
   originalDescriptionRows_payload compiled.machine bottom q dir count order base room⟩

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end
