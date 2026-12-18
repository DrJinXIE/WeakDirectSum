module
-- Split at an original section boundary. See NOTICE and audit/line-limits.md.
public import OAI.Grouped.G037First

@[expose] public section
-- CLEAN MODULE OAI.Compact.P097
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankSiteFactorCheck
section


/-! # Exact field factors checked by the emitted profile-site records

On the arbitrary three-block assignment in each owning cell, the actual
origin and terminal tapes accept exactly when their sewn field factor is one
and the allocated site words are the unique padded physical staging words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell BankPacket BankCircuit BankJoint CellSparse
open scoped Classical

private theorem finite_stages {D ns : ℕ} {C R P : Type} [Fintype R] [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → C) (aux : N.Site → ℕ) (W : CellBanks N cell aux)
    (siteID : N.Site ↪ Fin ns) (v : N.Site) (L : BankLayout R) (data : L.Data)
    (hcap : aux v = Fintype.card R * L.stride) :
    let c := cell v
    Stages L (fun t => W.read v (CellAddresses.siteBase N cell c siteID aux ⟨v,rfl⟩+t)) data ↔
      ∀ i : Fin (aux v), CellAddresses.siteWords N cell c siteID aux (W.staged c) ⟨v,rfl⟩ i =
        paddedBank L data i.val := by
  intro c
  have read (i : Fin (aux v)) := CellAddresses.site_at N cell c aux siteID (W.guessed c) (W.staged c)
    (W.supplied c) ⟨v,rfl⟩ i
  constructor
  · intro h i
    exact (read i).symm.trans (h (Fin.cast hcap i))
  · intro h i
    exact (read (Fin.cast hcap.symm i)).trans (h (Fin.cast hcap.symm i))

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
-- A module-specific name avoids a clash with the imported site layout.
noncomputable abbrev layoutForPackedBankSiteFactorCheck := (output e p bin perm positive first q).layout
variable (a : S)
variable {C : Type} (cell : (layoutForPackedBankSiteFactorCheck e p bin perm positive first q).Site → C)
variable (aux : (layoutForPackedBankSiteFactorCheck e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (layoutForPackedBankSiteFactorCheck e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedBankSiteFactorCheck e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (layoutForPackedBankSiteFactorCheck e p bin perm positive first q) cell aux) (boxes : List (List Factor))
variable (ext : Ports bits)

local notation3 "G₀" => layoutForPackedBankSiteFactorCheck e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "raw₀" => physicalRaw e p bin perm positive first q a cell aux siteID edgeID portID boxID
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "pack₀" => output e p bin perm positive first q
local notation3 "y₀" => W.wires edgeID portID

/-- The exact sparse origin check, its unique finite staging vector, and the
actual field factor of the same sewn site. -/
theorem physical_origin_iff
    (hcap : aux (v₀ (.inl ())) = Fintype.card (Fin D × Bool) * (originLayout (Fin D × Bool) j₀ e.count).stride) :
    let v := v₀ (.inl ())
    let y := y₀ v
    let data := fun u i k => finTwoEquiv (selectors e p bin perm positive first q a y u i k)
    (∀ r ∈ emitted e first raw₀ (.inl ()),r.Valid boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (originLayout (Fin D × Bool) j₀ e.count) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y data
  have ht := emitted_origin_accept e raw₀ first j₀ (q a).val (fun _ => rfl) boxes (W.read v)
  dsimp only at ht
  have hs := funext (origin_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W)
  let L := originLayout (Fin D × Bool) j₀ e.count
  let actual : L.Data := fun u i k => W.read v ((physicalPort m (originWords e raw₀) (.inl u)).atBit i k)
  have hd : actual = data := by
    funext u i k
    exact (finTwoEquiv.apply_symm_apply _).symm.trans
      (congrArg finTwoEquiv (congrFun (congrFun (congrFun hs u) i) k))
  rw [ht,hs]
  apply and_congr
  · change Stages L _ actual ↔ _
    rw [hd]
    exact finite_stages G₀ cell aux W siteID v L data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inl ()⟩) = 1
    rw [origin_factor e p bin perm positive first q a y ext]
    simp
    rfl

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)

/-- The emitted terminal tape and its actual incident hook equalities evaluate
the sewn field factor on its canonical cable bits, with exactly one possible
auxiliary word at every bit of the site's slab. -/
theorem physical_terminal_iff (t : Fin D × Bool)
    (hcap : aux (v₀ (.inr (.inl t))) = Fintype.card (Unit ⊕ Unit ⊕ Fin e.count) *
      (terminalLayout j₀ m (q a).val).stride) :
    let v := v₀ (.inr (.inl t))
    let y := y₀ v
    let gathered := (bundle p.layout bin perm m positive a).gather (cuts e p bin perm positive first q a y) t
    let data := terminalData (q a).val (selectors e p bin perm positive first q a y t)
      (feederBlocks e p bin perm positive first q a y t) gathered
    ((∀ r ∈ emitted e first raw₀ (.inr (.inl t)),r.Valid boxes (W.read v)) ∧
      ∀ d z src, let r := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,r.side) = t → (terminalHook e p bin perm positive first q a cell aux siteID edgeID portID binName d z src).Valid
          boxes (W.read v)) ↔
      (∀ i : Fin (aux v), CellAddresses.siteWords G₀ cell (cell v) siteID aux (W.staged (cell v)) ⟨v,rfl⟩ i =
        paddedBank (terminalLayout j₀ m (q a).val) data i.val) ∧ (G₀).read (pack₀).table y ext v = 1 := by
  intro v y gathered data
  have hhooks := terminal_hook_reads e p bin perm positive first q a cell aux siteID edgeID portID boxID W binName siteName t boxes
  dsimp only at hhooks
  rw [hhooks]
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ht := terminal_accept_iff m j₀ (q a).val x hx boxes (W.read v)
    (profileCounts_total e _ q a) gathered
  dsimp only at ht
  have hs := terminal_spoke e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  have hf := terminal_feeders e p bin perm positive first q a cell aux siteID edgeID portID boxID W t
  dsimp only at hs hf
  apply ht.trans
  dsimp only [x]
  rw [hs,hf]
  apply and_congr
  · exact finite_stages G₀ cell aux W siteID v _ data hcap
  · change _ ↔ (G₀).read (pack₀).table y ext (.inr ⟨a,.inr (.inl t)⟩) = 1
    rw [terminal_factor e p bin perm positive first q a y ext t]
    simp
    rfl

end Packing.BankSite

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0002
section


-- SOURCE OAI.Computability.BorderVNP.ShortenCompiledSourceTemplate
section
/-!
# Source-visible stage templates for the native physical allocator

The finite bin system, Hecke word length, compiled candidate ordering and
deviation coefficient are chosen before the input packs or quotient depth.
The motion frames and the quantitative stage calibration use exactly the
same coefficient. A decoded child tuple can use its own labels and actual
wire-selected samples and receive a receipt on that exact stable ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

universe u

variable {D m : ℕ} [NeZero D] {K : Type u} [Field K]

/-- A native source stage and its quantitative certificates. The compiled
motion coefficient used by the recurrence is the one actually certified
for the frame's returned samples. -/
structure SourceTemplate (e : PaidIdentity K D m) (h H ν : ℝ) (S : Finset (HyperbolicHost (Cube D))) where
  /-- Signed center and direction tolerance of this finite bin system. -/
  tolerance : ℝ
  /-- Actual finite relative bins and canonical lookup charts. -/
  bins : PreparedBins D S h tolerance
  /-- Prepared sample word length. -/
  word : ℕ
  /-- Lowest admissible output level. -/
  floor : ℕ
  /-- The compiled deck trace is defined at positive output depths. -/
  floor_pos : 0 < floor
  /-- Constant controlling the true mean's Euclidean norm. -/
  mean : ℝ
  /-- Nonnegativity required in the quantitative recurrence. -/
  mean_nonneg : 0 ≤ mean
  /-- The exact radius constant supplied by the native sample circuit. -/
  motion : ℕ
  /-- The uniform per-step factor for both types of site record. -/
  record : ℕ
  /-- Quantified physical circuit guarantee for this very word length and radius. -/
  compiled : PreparedBins.CompiledAt.{u} bins word motion
  /-- Install on the actual decoded labels, selected samples and stable row embedding.
  The returned step determines both measured rows and all outgoing site records. -/
  run_selected : ∀ d ≥ floor, ∀ {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*word)), (∀ i, Catalog.PlacedAt S h (child i)) →
      ∀ (L : PreparedBins.Labels bins (fun i => (child i).pack) (fun i => (child i).active)
        (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) word)
      (slot : (raw child).layout.Edge ↪ Fin rows), bins.SampleDeviation child L ω hk motion →
      ∃ s : Stage m bins.Bin d child, Nonempty (bins.DenseReceipt e child L ω slot s hk H ν mean motion record)

variable {e : PaidIdentity K D m} {h H ν : ℝ} {S : Finset (HyperbolicHost (Cube D))}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- The public source stage supplies a concrete sorted crossing for each
child tuple and row injection. One may alternatively invoke its
`run_selected` with labels and samples read from a shared upstream frame. -/
theorem realize (d : ℕ) (hd : src.floor ≤ d) {k rows : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (slot : (raw child).layout.Edge ↪ Fin rows) :
    ∃ (L : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
      (PreparedBins.childSites child))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word)
      (s : Stage m src.bins.Bin d child),
        Nonempty (src.bins.DenseReceipt e child L ω slot s hk H ν src.mean src.motion src.record) := by
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hd) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨L,ω,src.run_selected d hd hk child prep L ω slot hdev⟩

/-- Geometric stage view used by the recurrence. Its bin and its successor
catalog are the actual native data of this source template. -/
noncomputable def asTemplate : StageTemplate e (Cube D) h H ν S where
  Bin := src.bins.Bin
  nextSites := src.bins.successorSites src.word e
  word := src.word
  floor := src.floor
  meanFactor := src.mean
  motionFactor := src.motion
  nonneg := ⟨src.mean_nonneg,Nat.cast_nonneg _⟩
  run := by
    intro d hd k hk P bits child prep rows slot
    obtain ⟨L,ω,s,⟨receipt⟩⟩ := src.realize d hd hk child prep slot
    refine ⟨s,?_,?_,⟨receipt.measure⟩,receipt.closure⟩
    · rw [receipt.trace.realizes]; rfl
    · intro c; rw [receipt.trace.realizes]; rfl

end SourceTemplate

/-- All geometric, record and compiled-sample parameters come from the
same prepared finite bin system. -/
theorem sourceTemplate_of_bins (e : PaidIdentity K D m) {η θ : ℝ} (B : PreparedBins D S h η)
    (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ) (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    Nonempty (SourceTemplate e h H ν S) := by
  obtain ⟨n,l,C,u,hu,hl,run⟩ := (B.eventually_dense_receipts e hm hh hH ht hθ hsafe hη).exists
  obtain ⟨N,compiled⟩ := PreparedBins.exists_compiledAt.{u} B n
  exact ⟨{
    tolerance := η
    bins := B
    word := n
    floor := l
    floor_pos := hl
    mean := u
    mean_nonneg := hu
    motion := N
    record := C
    compiled := compiled
    run_selected := fun d hd {_ _} hk {_ _} child prep L ω slot dev =>
      run d hd hk child prep L ω slot N dev }⟩

/-- Source path retaining all true bin, motion frame and record interfaces. -/
abbrev SourcePath (b : ℕ) (e : PaidIdentity K D m) (h H ν : ℝ) :=
  Adaptive.PreparedPath b (SourceTemplate e h H ν) (fun _ src => src.bins.successorSites src.word e)

/-- Projecting the path into its geometric recurrence view retains exactly
the source bins and public samples at each index. -/
noncomputable def SourcePath.asPath {b : ℕ} (path : SourcePath b e h H ν) :
    StagePath b e (Cube D) h H ν :=
  ⟨path.catalog,fun i => (path.pattern i).asTemplate,path.next⟩

/-- A fixed short radius and a source-visible path for every finite round count
and every initial relative catalog, before the fan-in and quotient depth. -/
theorem exists_source_path (e : PaidIdentity K D m) (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ b (S : Finset (HyperbolicHost (Cube D))),
      ∃ path : SourcePath b e h H ν, path.catalog 0 = S := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro b S
  apply Adaptive.exists_prepared_path
  intro S'
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S'
  exact sourceTemplate_of_bins e B hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenSourceSelectedPath
section
/-!
# Installing the compiled choices of a whole source path

A selected stage records its actual decoded labels and frame-selected
samples. Choosing such data at every child tuple yields one program whose
input cable order, receipt, site record factor and stored histogram rows all
refer to those selections. The equality of scheduled depths is explicit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Cover Cover.Frame Hecke Shortening Shortening.Framed Packing
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

variable (src : SourceTemplate e h H ν S)

/-- Publicly decoded endpoint labels and the selected sample for every
child, with the deviation certificate supplied by the sample frame. -/
structure Selection (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*src.word)) (hk : 0 < k) where
  /-- The common label bank determined from the actual old endpoints. -/
  labels : PreparedBins.Labels src.bins (fun i => (child i).pack) (fun i => (child i).active)
    (PreparedBins.childSites child)
  /-- Frame-selected word, factor permutation and posttranslation of each child. -/
  sample : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) src.word
  /-- The true finite sample law gives this deviation for those exact labels. -/
  bound : src.bins.SampleDeviation child labels sample hk src.motion

/-- The very same public selection at an arithmetically equal scheduled
input level. Eliminating the level equality recovers the literal labels
and samples without any address permutation. -/
def SelectionAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) : Type := by
  subst old
  exact src.Selection child hk

/-- The physical receipt of a prescribed selection and row directory at
the scheduled input level. -/
def ReceiptAt (he : old = d+2*src.word) (child : Fin k → PlacedPack D P bits K (Cube D) old)
    (hk : 0 < k) (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child))
    (s : Stage m src.bins.Bin d child) : Prop := by
  subst old
  let selected : src.Selection child hk := sel
  exact Nonempty (src.bins.DenseReceipt e child selected.labels selected.sample dir.number s hk H ν
    src.mean src.motion src.record)

/-- Existence of public selections on every admissible tuple, by the actual
compiled radius chosen by the source template. -/
theorem exists_selectionAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
    Nonempty (src.SelectionAt he child hk) := by
  subst old
  obtain ⟨L⟩ := src.bins.exists_childLabels child (fun i => (prep i).sites) (fun i => (prep i).short)
  obtain ⟨ω,hdev⟩ := src.bins.physical_choice src.compiled (src.floor_pos.trans_le hf) hk child L
    (fun i => (prep i).midpoint)
  exact ⟨⟨L,ω,hdev⟩⟩

/-- Install precisely the selection supplied at the scheduled level and
the incoming directory, preserving its physical quantitative witnesses. -/
theorem installAt (he : old = d+2*src.word) (hf : src.floor ≤ d) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K (Cube D) old) (prep : ∀ i, Catalog.PlacedAt S h (child i))
    (sel : src.SelectionAt he child hk) (dir : CableSlots (raw child)) :
    ∃ s : Stage m src.bins.Bin d child,
      s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
      Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧
      (src.ReceiptAt he child hk sel dir s ∧ s.RecordFactor e src.record) ∧
      ∀ q : s.Index e, Catalog.PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  let selected : src.Selection child hk := sel
  obtain ⟨s,⟨R⟩⟩ := src.run_selected d hf hk child prep selected.labels selected.sample dir.number selected.bound
  refine ⟨s,?_,?_,⟨R.measure⟩,⟨⟨R⟩,R.records⟩,R.closure⟩
  · rw [R.trace.realizes]; rfl
  · intro x; rw [R.trace.realizes]; rfl

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ)

/-- Arithmetic depth agreement between the schedule and the source motion table. -/
theorem stepDepth (i : Fin b) :
    p.asPath.depth last high i.val = p.asPath.depth last high (i.val+1) + 2*(p.pattern i).word :=
  Adaptive.Levels.step_depth (fun j => (p.pattern j).word) _ _ i

variable (before : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
    CableSlots (raw fun j => (c j).val))
variable (after : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val)
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack)

set_option maxHeartbeats 1200000 in
/-- Choose the exact normalized program for a prescribed public selection
and both actual row directories. Its saved states and all returned receipts
are indexed by the same physical histogram. -/
theorem program_selected (hk : 0 < k) (hf : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (sel : ∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => (c j).val) hk) :
    ∃ F : p.asPath.ProgramAt P bits k last high,
      (∀ i c, (F.stage i c).rowCount = (before i c).rows ∧ ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val) ∧
      (∀ i c, Nonempty (Stage.Measurements (F.stage i c) hk H ν (p.pattern i).mean (p.pattern i).motion)) ∧
      (∀ (i : Fin b) (c : Fin k → p.asPath.State P bits k last high i.val), (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c)
        (before i c) (F.stage i c) ∧ (F.stage i c).RecordFactor e (p.pattern i).record) ∧
      ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number) := by
  refine p.asPath.exists_program_with last high before after hk (fun i c s =>
    (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => (c j).val) hk (sel i c) (before i c) s ∧
      s.RecordFactor e (p.pattern i).record) ?_
  intro i c
  exact (p.pattern i).installAt (p.stepDepth last high i) (hf i) hk (fun j => (c j).val)
    (fun j => (c j).property) (sel i c) (before i c)

end SourcePath
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay
section
/-!
# Replaying actual retained records through a publicly normalized program

Each chosen dense histogram produces its own sewn fields on the actual
first, sorted input. Its saved result has a second specified public row
injection. The latter preserves every per-tile record count. Recursion
down the attained profile index uses its very child selectors, so separate
occurrences of a leaf may carry distinct input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- The actual public destination row numbers and dense stored result at every histogram. -/
structure SaveNames where
  /-- Length of the actual public destination cable directory. -/
  capacity : ∀ (i : Fin b) (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Distinct actual physical cables have distinct directory rows. -/
  number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    ((F.stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q)
  /-- The saved physical state is precisely the sewn output reordered by these rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    view (i.val+1) (F.advance i c q) = ((F.stage i c).result e q).dense (number i c q)

/-- Transfer the sewn fields through the second public ordering at save time. -/
noncomputable def saveData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  transferData (S.stored i c q).symm
    ⟨(F.stage i c).resultPrior e q (fun j => (r j).prior),
      (F.stage i c).resultPayload e q (fun j => (r j).payload)⟩

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

/-- The actual ordinal in a normalized public profile tree above a flat input subarray. -/
abbrev FlatHist (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) :=
  (F.system.histories n hn (leavesEquiv k _ n flat)).Index

/-- Stored physical pack on the original history ordinal. -/
noncomputable def flatPack (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (q : F.FlatHist n hn flat) :=
  view n ((F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term q))

set_option maxHeartbeats 2000000 in
/-- Evaluate the sewn public and expanded record maps on the exact selected dense histogram,
then store them using that histogram's actual second row numbering. -/
noncomputable def replayRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveData S i c q.2 r

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords
section
/-!
# Original and returned site records for the normalized dense program

The initial equality subdivision installs records on the actual flat
leaves. Each true dense histogram replays its own normalized steps and
destination saves. Final site rounding and flat port labelling preserve the
per-tile cap with the same fixed factor as in the geometric epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Actual sewn fields carried by a true dense terminal histogram above the original site leaves. -/
noncomputable def siteRecords (S : F.SaveNames) {L δ : ℝ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (q : F.Hist flat) :
    RecordData (F.terminal flat q).pack.layout :=
  F.replayRecords S b le_rfl flat (fun i => (sites i).installedData (fields i)) q

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

/-- Every intermediate normalized physical state has the same bound, for every choice of
a subarray of the original site leaves and every actual public profile of that subtree. -/
theorem intermediateSiteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {L δ : ℝ} (H : ℕ) {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ b) (pick : Fin (k^n) → Fin (k^b)) (q : F.FlatHist n hn (flat ∘ pick)) :
    RecordsWithin (F.flatPack n hn (flat ∘ pick) q)
      (F.replayRecords S n hn (flat ∘ pick) (fun i => (sites (pick i)).installedData (fields (pick i))) q)
      ex (epochRecordFactor I L δ (fun i => C i*k) H*(1+M)) := by
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have hf : 0 < factor := Nat.add_pos_left (by decide) _
  have old := fun i => (sites (pick i)).installedData_within (fields (pick i)) ex M (hin (pick i))
  have replay := F.replayRecords_bound S C cert ex init hinit n hn (flat ∘ pick)
    (fun i => (sites (pick i)).installedData (fields (pick i))) old q
  intro t
  apply (replay t).trans
  calc
    factor^n*init ≤ factor^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf hn)
    _ ≤ (1+H)*(factor^b*init) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold epochRecordFactor; dsimp only [factor,init]; ring

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseExecution
section
/-!
# Public choices and stored histories of a site-to-site epoch

The prepared path retains each real bin system and its compiled selector.
An execution records the supplied input row order, the actual selected
motion, the stable output numbering, and the final site motion. Thus the
ports, charges, site routes and record counts all refer to one concrete
adaptive history, including its dense storage layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed constants and finite public tables before any absolute level or input pack is chosen. -/
structure SiteSchedule where
  /-- Site move budget at both epoch boundaries. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- All of the fixed routing generators fit the public move budget. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Common short scale of geodesic subdivision. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  /-- Radius used to prove the crossing saving. -/
  saving : ℝ
  /-- Relative endpoint tolerance used to prove the crossing saving. -/
  tolerance : ℝ
  /-- Number of physical combining rounds in the epoch. -/
  rounds : ℕ
  rounds_pos : 0 < rounds
  /-- Number of input packs at each combining node. -/
  fanIn : ℕ
  fanIn_two : 2 ≤ fanIn
  /-- Each finite bin system with the actual native selector and its calibrated deviation. -/
  source : SourcePath rounds e radius saving tolerance
  initial_catalog : source.catalog 0 = SiteRoutes.startingSites (Cube D) budget radius
  /-- Fixed word length reserved for the last site motion. -/
  last : ℕ
  /-- Number of candidate one-factor final motions. -/
  motions : ℕ
  /-- The final one-factor motion table. -/
  matrix : Fin motions → SL
  clears : ∀ i, Clears (matrix i) last
  hasMotion : Nonempty (Cube D → Fin motions)
  /-- Final local record multiplier. -/
  finalCap : ℕ
  /-- Coefficient converting geodesic length to final site width. -/
  finalWidth : ℝ
  /-- Coefficient converting geodesic midpoint concentration to site incidence. -/
  finalConcentration : ℝ
  /-- Minimal output offset for all preparations. -/
  floor : ℕ
  /-- Site incidence weight. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- Additive coefficient per tile in the input cover. -/
  error : ℝ
  error_pos : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- Positive number of packs at each combining node. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.fanIn_two

/-- Complete congruence level drop, including the final motion. -/
def drop := Levels.totalDrop (fun i => (S.source.pattern i).word) S.last

/-- Starting level when the final stored site routes use offset d+1. -/
def high (d : ℕ) := d+1+S.drop

/-- Scheduled level of stage j in this actual epoch. -/
noncomputable def level (d j : ℕ) := S.source.asPath.depth S.last (S.high d) j

/-- The last site rounding operates at the exact required congruence level. -/
theorem finish_level (d : ℕ) : S.level d S.rounds+1 = d+2+2*S.last := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last S.rounds+1 = _
  rw [Levels.finish]
  unfold high; omega

/-- Publicly tracked admissible states on the chosen sequence of levels. -/
abbrev State (d : ℕ) (P : Type) (bits : P → ℕ) (j : ℕ) :=
  S.source.asPath.State P bits S.fanIn S.last (S.high d) j

/-- The input row request at each actual child tuple. -/
abbrev InputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), CableSlots (raw fun j => (c j).val)

/-- The requested public storage rows at each particular attained profile. -/
abbrev OutputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val)
    (s : Stage m (S.source.pattern i).bins.Bin (S.level d (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack

/-- The actual decoded integral labels and the selected compiled whole-pack samples. -/
abbrev Selections (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val),
    (S.source.pattern i).SelectionAt (S.source.stepDepth S.last (S.high d) i) (fun j => (c j).val) S.positiveFanIn

/-- Apply one particular product motion to each site of a terminal pack. -/
noncomputable def terminalMove {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) (v : p.pack.layout.Site) :=
  productMotion (d+2) (Equiv.refl _) (fun i => S.clears (σ i)) (levelCast (S.finish_level d) (p.site v))

/-- The final publicly scored choice has no larger rounded width than any candidate. -/
def Minimizes {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) : Prop :=
  ∀ τ, terminalScore p.pack (S.terminalMove p σ) p.active ≤ terminalScore p.pack (S.terminalMove p τ) p.active

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

/-- The installed normalized program on prescribed physical input rows, storage
rows and compiled sample selections. All measurements use this one program. -/
structure SiteMachine (d : ℕ) (P : Type) (bits : P → ℕ) where
  /-- Sparse input rows actually used by the sorted allocator. -/
  before : S.InputRows d P bits
  /-- Sparse rows used when each output is stored. -/
  after : S.OutputRows d P bits
  /-- Labels and samples actually requested by the public computation. -/
  select : S.Selections d P bits
  /-- Actual adaptive program on those specific inputs and output profiles. -/
  F : S.source.asPath.ProgramAt P bits S.fanIn S.last (S.high d)
  names : ∀ i c, (F.stage i c).rowCount = (before i c).rows ∧
    ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val
  measured : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
    (S.source.pattern i).mean (S.source.pattern i).motion)
  receipt : ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), (S.source.pattern i).ReceiptAt (S.source.stepDepth S.last (S.high d) i)
    (fun j => (c j).val) S.positiveFanIn (select i c) (before i c) (F.stage i c)
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  stored : ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number)

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

/-- The actual destination directory consumed by record replay. -/
noncomputable def saveNames : M.F.SaveNames where
  capacity := fun i c q => (M.after i c (M.F.stage i c) q).rows
  number := fun i c q => (M.after i c (M.F.stage i c) q).number
  stored := M.stored

end SiteMachine

/-- One full normalized execution, including the particular minimizing terminal
motion, the true origin addresses, and the retained charged slots. -/
structure SiteExecution [Fintype P] (M : SiteMachine S d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) where
  /-- Actual subdivided leaf states, in row-major order. -/
  flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0
  /-- Original site pack and equality subdivision at every leaf. -/
  initialSites : ∀ i, InitialSites (flat i).val S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The public terminal selector in each true histogram. -/
  selected : M.F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ i, S.Minimizes (M.F.terminal flat i) (selected i)
  /-- Actual site routes and bounds on every attained terminal network. -/
  out : ∀ i : M.F.Hist flat, SiteOutput (M.F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (M.F.terminal flat i) (selected i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := M.F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (route j).potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : M.F.Hist flat, (flattenPack S.rounds (M.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

/-- Enumerate the true stored dense histograms at their finite output ordinals. -/
noncomputable def enum := (Fintype.equivFin (M.F.Hist run.flat)).symm

/-- Ordinary flat site packs with the calibrated potential and tensor sum, from these same histograms. -/
noncomputable def expansion : Shortening.SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (M.F.Hist run.flat)
  pack j := flattenPack S.rounds (M.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans
    (run.enum.sum_comp (fun i => (flattenPack S.rounds (M.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedSiteExecution
section
/-!
# Site executions on states retaining every public pin

The placement of a state is a projection of the stored public data. The
stage may examine all those data when choosing rows and motions. This
execution therefore uses the histogram of the actual program with its
complete state, even when two different pin arrays have identical geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (d : ℕ)

namespace SiteSchedule

/-- The absolute starting level and every source cutoff permit the actual
compiled preparation. -/
def FitsLevels : Prop :=
  S.level d 0 = S.high d ∧ ∀ i : Fin S.rounds, (S.source.pattern i).floor ≤ S.level d (i.val+1)

/-- The input subdivision, with its original routes, values and potentials,
is available for any choice of incoming public site networks. -/
def HasLeaves : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ f : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
    ∃ init : ∀ i, InitialSites (f i).val S.budget S.radius_pos,
      (∀ i, (init i).pack = input i) ∧ (∀ i, (init i).routes.potential S.weight = (route i).potential S.weight) ∧
      ∀ i, HEq (init i).routes (route i)

/-- The complete data of any public state are accessible to the program,
whose geometry is read through this projection. -/
abbrev GeometricView (P : Type) (bits : P → ℕ) (states : ℕ → Type u) :=
  ∀ j, states j → PlacedPack D (Port S.fanIn P j) (width bits S.fanIn j) K (Cube D) (S.level d j)

/-- The normalized program whose branching depends on the actual enriched
child data and saves its corresponding state on each individual branch. -/
abbrev EnrichedProgram {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    (view : S.GeometricView d P bits states) := Program (B := fun i => (S.source.pattern i).bins.Bin) e view

variable {S d} {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (σ : F.Hist flat → Cube D → Fin S.motions)

/-- The final sites at the prescribed motion, with exact retained addresses,
charged slots, integral moves, potential and free-label tensor. -/
structure EnrichedOutput [Fintype P] where
  /-- Routes assigned to each actual enriched terminal state. -/
  out : ∀ i, SiteOutput (F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (F.terminal flat i) (σ i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (initial j).routes.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks (fun j => (initial j).pack)).tensor x =
    ∑ i : F.Hist flat, (flattenPack S.rounds (F.terminal flat i).pack).tensor x

/-- The same fixed calibration works for every richer representation whose
actual stages satisfy the physical measurements and whose public saves
use their actual cable directories. -/
def RunsEnriched (S : SiteSchedule e) (d : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (view : S.GeometricView d P bits states)
    (F : S.EnrichedProgram d view),
    (∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a)) →
    (∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) →
    F.SaveNames →
    ∀ (flat : Fin (S.fanIn^S.rounds) → states 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
      (σ : F.Hist flat → Cube D → Fin S.motions), (∀ i, S.Minimizes (F.terminal flat i) (σ i)) →
      Nonempty (EnrichedOutput F flat initial σ)

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedSiteEpoch
section
/-!
# Uniform calibrated geometry on the complete public state

One fixed site schedule works on any public representation of the actual
input and successor networks. The inequalities and final tensor sum use
the same histogram as the representation's program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u v

variable {D m : ℕ} [NeZero D] {K : Type v} [Field K]

set_option maxHeartbeats 1600000 in
/-- One calibrated schedule for every admissible enriched-state program,
at every deep enough level, with its actual public terminal motions. -/
theorem exists_enriched_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, S.FitsLevels d ∧ S.HasLeaves d ∧ S.RunsEnriched.{u,v} d := by
  let I := Cube D
  obtain ⟨C,hC,setup⟩ := terminal_catalog_minimum
  obtain ⟨L,hL,hgen,final⟩ := setup I (1/4) (by norm_num)
  let A : ℝ := Fintype.card I*C
  obtain ⟨ν,hν,H,hH,cal⟩ := site_calibration (I := I) e hm
  obtain ⟨b,hb,coeff⟩ := cal L A hL.le (mul_nonneg (Nat.cast_nonneg _) hC)
  obtain ⟨h,hh,hs,prepare⟩ := exists_source_path e hm hH hν
  obtain ⟨source,hinit⟩ := prepare b (SiteRoutes.startingSites I L h)
  let path := source.asPath
  obtain ⟨V,hV,segment⟩ := finite_segments (path.catalog b).finite_toSet (2*h)
  obtain ⟨a,t,cap,Cout,u,clears,hout,ht,finish⟩ := final V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := coeff hh (fun i => (source.pattern i).bins.Bin)
    (fun i => (source.pattern i).mean) (fun i => ((source.pattern i).motion : ℝ)) Cout
    (fun i => (source.pattern i).mean_nonneg) (fun i => Nat.cast_nonneg _) hout
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let floor := max startFloor (∑ i, (source.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hs,H,ν,b,hb,k,hk2,source,hinit,a,t,u,clears,ht,cap,A,Cout,
    floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd
  let high := S.high d
  have hhigh : path.threshold a 1 ≤ high := by
    change S.drop + (1 + ∑ i, (source.pattern i).floor) ≤ d+1+S.drop
    have hf : (∑ i, (source.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨hstart,_,floors,vol⟩ := path.levels_at_start a high 1 hhigh
  refine ⟨⟨hstart,floors⟩,?_,?_⟩
  · intro P bits input route
    exact leaves (k := k) (bits := bits) weight a high hstart
      (by change startFloor ≤ d+1+S.drop+1; have := (le_max_left startFloor _).trans hd; omega)
      hinit input route
  · intro P fp bits states view F valid measured names flat initial σ hmin
    have canon (i : F.Hist flat) : (F.terminal flat i).canonical :=
      F.terminal_canonical hb (F.saved_canonical (fun j c q => ⟨names.capacity j c q,names.number j c q⟩)
        names.stored) flat i
    have fits (i : F.Hist flat) : FitsCatalog (F.terminal flat i) V (1/4) := by
      let state := (F.system.layer b).state ((F.system.histories b le_rfl (leavesEquiv k (states 0) b flat)).term i)
      change FitsCatalog (view b state) V (1/4)
      intro c
      obtain ⟨act,distinct⟩ := ((view b state).active_iff c.val).mp c.property
      have short := (valid state).short _ act
      exact ⟨short.trans (by change 2*h ≤ 1/4; linarith),
        segment _ _ _ ((valid state).sites _) ((valid state).sites _) distinct short⟩
    have finalData (i : F.Hist flat) :=
      finish (S.finish_level d) (F.terminal flat i) (canon i) (fits i) (σ i) (hmin i)
    choose out origins charges first using finalData
    let depth := path.depth a high
    have maxTile (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
      exact_mod_cast vol (i.val+1)
    obtain ⟨bound,tensor⟩ := round depth view F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
      maxTile measured flat initial out
    exact ⟨⟨out,origins,charges,first,bound,tensor⟩⟩

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenDenseSiteEpoch
section
/-!
# Site shortening on the actual public rows and chosen terminal motions

One schedule fixes the finite stage bins, compiled frame selectors, terminal
motion catalog, congruence drop, fan-in, potential weight and error term.
For every permitted absolute level, every specified row order and valid
compiled selection produces its own normalized program. Every minimizing
final motion yields a site execution of that same program with the exact
formal tensor and the bounds of (6.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

variable (S : SiteSchedule e) (d : ℕ) (P : Type) (bits : P → ℕ)

/-- The prepared public program installs precisely the requested source labels,
whole-pack samples, incoming slot order and saved outgoing slots. -/
def HasPrograms : Prop :=
  Nonempty (S.Selections d P bits) ∧
    ∀ (before : S.InputRows d P bits) (after : S.OutputRows d P bits) (sel : S.Selections d P bits),
      ∃ M : SiteMachine S d P bits, M.before = before ∧ M.after = after ∧ M.select = sel

variable {d P bits} [Fintype P]

/-- Each input tuple has its genuine subdivided leaves, and the site output may
use any specified true minimizing final motion on each attained histogram. -/
def RunsInputs (M : SiteMachine S d P bits) : Prop :=
  ∀ (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
      ∀ (σ : M.F.Hist flat → Cube D → Fin S.motions),
        (∀ i, S.Minimizes (M.F.terminal flat i) (σ i)) →
        ∃ run : SiteExecution S M input route, run.flat = flat ∧ HEq run.selected σ

omit [Fintype P] in
/-- The finite terminal score always has a minimizing product motion. -/
theorem exists_minimum (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) :
    ∃ σ, S.Minimizes p σ := by
  have := S.hasMotion
  let f := fun σ => terminalScore p.pack (S.terminalMove p σ) p.active
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨σ,fun τ => hs τ (Finset.mem_univ τ)⟩

/-- The specified public choices admit a complete physical execution for any
tuple of input packs, without postulating a successful terminal selector. -/
theorem RunsInputs.exists_run {M : SiteMachine S d P bits} (runs : S.RunsInputs M)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) :
    Nonempty (SiteExecution S M input route) := by
  obtain ⟨flat,exec⟩ := runs input route
  choose σ hσ using fun i : M.F.Hist flat => S.exists_minimum (M.F.terminal flat i)
  obtain ⟨run,_,_⟩ := exec σ hσ
  exact ⟨run⟩

end SiteSchedule

set_option maxHeartbeats 1300000 in
/-- Fully quantified public site epoch with a single finite schedule before
the absolute level, every network and every field entry. Its programs retain
the source selectors and use the dense slot order supplied by the caller. -/
theorem exists_site_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : SiteMachine S d P bits, S.RunsInputs M := by
  obtain ⟨S,hs⟩ := exists_enriched_executions e hm
  refine ⟨S,?_⟩
  intro d hd P fp bits
  obtain ⟨fits,leaves,enriched⟩ := hs d hd
  let source := S.source
  let high := S.high d
  have hk := S.positiveFanIn
  constructor
  · refine ⟨⟨fun i c => ?_⟩,?_⟩
    · exact ((source.pattern i).exists_selectionAt (source.stepDepth S.last high i) (fits.2 i) hk
        (fun j => (c j).val) (fun j => (c j).property)).some
    · intro before after sel
      obtain ⟨F,names,measure,receipt,stored⟩ := source.program_selected S.last high before after hk fits.2 sel
      exact ⟨⟨before,after,sel,F,names,measure,fun i c => (receipt i c).1,fun i c => (receipt i c).2,stored⟩,
        rfl,rfl,rfl⟩
  · intro M input route
    obtain ⟨flat,initial,orig,oldCost,oldRoutes⟩ := leaves input route
    refine ⟨flat,?_⟩
    intro σ hmin
    let view := fun j (p : S.State d P bits j) => p.val
    obtain ⟨out⟩ := enriched view M.F (fun p => p.property) M.measured M.saveNames flat initial σ hmin
    refine ⟨⟨flat,initial,orig,oldRoutes,σ,hmin,out.out,out.origins,out.charges,out.first,?_,?_⟩,rfl,HEq.rfl⟩
    · intro i
      rw [← funext oldCost]
      exact out.bound i
    · intro x
      rw [← funext orig]
      exact out.tensor x

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistoryNormalizedEpoch
section
/-! # Compiled count words of the normalized site execution

The native output ordinal enumerates a dense physical history. Projecting
the verifier states onto that machine identifies the same local choices,
in the same tree order, and the same densely stored terminal network.
The surrounding frames subdivide the actual inputs and place this root
on the sites of the specified execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Shortening Packing Catalog Adaptive Physical VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace Program

variable {k b : ℕ} {I P : Type} [Fintype I] {bits : P → ℕ} {A : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Normalized.Program (B := B) e view)
    (good : ∀ j, A j → Prop) (closed : Capacity.Closed F.system good)

/-- Use the genuine dense-input program on physically admissible states.
The sorted stage and its profile on every such child tuple are unchanged. -/
noncomputable def restrict : Normalized.Program (B := B) e
    (fun n (a : {a // good n a}) => view n a.val) where
  stage i c := F.stage i (Subtype.val ∘ c)
  advance i c q := ⟨F.advance i (Subtype.val ∘ c) q,closed i.val i.isLt _ (fun a => (c a).property) q⟩
  sound i c q := F.sound i (Subtype.val ∘ c) q

/-- The normalized bounded codec acts on the exact adaptive restriction. -/
theorem restrict_system : (F.restrict good closed).system = Capacity.restrict F.system good closed := rfl

end Program

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {M : SiteMachine S d P bits} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget} (run : SiteExecution S M input route)
    {A : ℕ → Type*} {R : System S.fanIn S.rounds A} (p : Projection R M.F.system)
    (leaf : Fin (S.fanIn^S.rounds) → A 0) (hleaf : ∀ i, p.physical 0 (leaf i) = run.flat i)

/-- Native output number of the dense epoch as the exact recursive history
of its verifier state. The correspondence at each node is supplied by the projection. -/
noncomputable def ordinal : Fin run.expansion.terms ≃ (flatChoice R leaf).Index :=
  run.enum.trans (p.flat leaf run.flat hleaf).index.symm

/-- The final network is exactly the stored physical network for this numbered
term, including its layout, tensor tables, site placement and charged segments. -/
theorem ordinal_root (q : Fin run.expansion.terms) :
    (p.physical S.rounds ((flatChoice R leaf).term (run.ordinal p leaf hleaf q))).val =
      M.F.terminal run.flat (run.enum q) := by
  let corr := p.flat leaf run.flat hleaf
  have h := corr.root (corr.index.symm (run.enum q))
  rw [corr.index.apply_symm_apply] at h
  exact congrArg Subtype.val h

/-- Actual fixed count fields of all branches in this physical output ordinal. -/
noncomputable def word {G : ℕ → Type} (C : Codec R G) (q : Fin run.expansion.terms) :
    Slot S.fanIn G S.rounds → Bool :=
  flatWord C leaf (run.ordinal p leaf hleaf q)

/-- Distinct native ordinals have distinct full profile words. -/
theorem word_injective {G : ℕ → Type} (C : Codec R G) :
    Function.Injective (run.word p leaf hleaf C) :=
  (flatWord_injective C leaf).comp (run.ordinal p leaf hleaf).injective

/-- The wrapped epoch accepts exactly these native count words. Its public
state represents the actual returned pack and integral site routes of that
same ordinal, after the supplied physical input and terminal transformations. -/
theorem correct {G W : ℕ → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (W i)] {X V : Type}
    [Fintype X] [Fintype V] (C : Codec R G) (rep : Represents A W) (step : Steps S.fanIn S.rounds W G)
    (ok : LocalCorrect C rep step) (pre : Frame X (Fin (S.fanIn^S.rounds) × W 0))
    (post : Frame (X ⊕ W S.rounds) V) (x : X → Bool)
    (result : (V → Bool) → (pack : Pack D (Fin (S.fanIn^S.rounds) × P) (fun z => bits z.2) K) →
      SiteRoutes pack (Cube D) (d+1) S.budget → Prop)
    (start : ∀ i, rep 0 (fun j => pre.eval x (i,j)) (leaf i))
    (finish : ∀ (i : M.F.Hist run.flat) z a, rep S.rounds z a →
      (p.physical S.rounds a).val = M.F.terminal run.flat i →
      result (post.eval (Sum.elim x z)) (flattenPack S.rounds (M.F.terminal run.flat i).pack)
        (run.out i).routes.flatten)
    (g : Slot S.fanIn G S.rounds → Bool) :
    let f := wrappedEpoch pre step post
    (f.eval (Sum.elim x g) (.inr ()) = true ↔ ∃ q, g = run.word p leaf hleaf C q) ∧
    ∀ q, g = run.word p leaf hleaf C q →
      result (fun j => f.eval (Sum.elim x g) (.inl j)) (run.expansion.pack q) (run.expansion.routes q) := by
  intro f
  let idx := run.ordinal p leaf hleaf
  have tree := flatEpoch_correct C rep step ok leaf (fun i j => pre.eval x (i,j)) start g
  constructor
  · rw [show f.eval (Sum.elim x g) (.inr ()) = _ from wrappedEpoch_flag pre step post x g,tree.1]
    constructor
    · rintro ⟨a,ha⟩
      refine ⟨idx.symm a,?_⟩
      change g = flatWord C leaf (idx (idx.symm a))
      rwa [idx.apply_symm_apply]
    · rintro ⟨q,hq⟩
      exact ⟨idx q,hq⟩
  · intro q hq
    rw [show (fun j => f.eval (Sum.elim x g) (.inl j)) = _ from wrappedEpoch_state pre step post x g]
    exact finish (run.enum q) _ _ (tree.2 (idx q) hq) (run.ordinal_root p leaf hleaf q)

variable (good : ∀ j, S.State d P bits j → Prop) (closed : Capacity.Closed M.F.system good)
    (bounded : ∀ i, good 0 (run.flat i)) {w : ℕ → ℕ}

/-- Canonical count word for the actual dense execution when only admissible
physical children satisfy the public count capacity. -/
noncomputable def boundedWord (room : (M.F.restrict good closed).Fits w) (q : Fin run.expansion.terms) :=
  run.word (Projection.capacity M.F.system good closed) (fun i => ⟨run.flat i,bounded i⟩) (fun _ => rfl)
    ((M.F.restrict good closed).codec room) q

/-- The bounded public count words still distinguish all original dense ordinals. -/
theorem boundedWord_injective (room : (M.F.restrict good closed).Fits w) :
    Function.Injective (run.boundedWord good closed bounded room) :=
  run.word_injective (Projection.capacity M.F.system good closed) _ _ ((M.F.restrict good closed).codec room)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedDenseFactory
section
/-! # Public packing factory for the actual sorted cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense



variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The level-specific sorted machine precedes each child tuple. Its run
keeps the actual directory, histograms and attained minimizing terminal move. -/
structure Programs where
  /-- Fixed public schedule with its true sorted rows and finite stage choices. -/
  machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
    PackedHistoryCircuit.Normalized.SiteMachine S d P bits
  /-- Same public machine evaluated at each legal child tuple. -/
  run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    PackedHistoryCircuit.Normalized.SiteExecution S (machine d hd P bits) input route

/-- The public program can use the specified row requests and selections
from the compiler. Subsequent quantitative and tagged proofs work on those
actual machines and their selected executions. -/
theorem exists_programs
    (cert : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits, S.RunsInputs M)
    (before : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.InputRows d P bits)
    (after : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.OutputRows d P bits)
    (sel : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Selections d P bits) :
    ∃ U : Programs S, ∀ d hd P (fp : Fintype P) bits,
      (@U.machine d hd P fp bits).before = @before d hd P fp bits ∧
      (@U.machine d hd P fp bits).after = @after d hd P fp bits ∧
      (@U.machine d hd P fp bits).select = @sel d hd P fp bits := by
  let choose := fun d hd P (fp : Fintype P) bits =>
    (@cert d hd P fp bits).1.2 (@before d hd P fp bits) (@after d hd P fp bits) (@sel d hd P fp bits)
  let U : Programs S := ⟨fun d hd P fp bits => (choose d hd P fp bits).choose,
    fun d hd P fp bits input route =>
      (PackedHistoryCircuit.Normalized.SiteSchedule.RunsInputs.exists_run S
        ((@cert d hd P fp bits).2 _) input route).some⟩
  exact ⟨U,fun d hd P fp bits => (choose d hd P fp bits).choose_spec⟩

end Dense

/-- Physical outer factory using the real normalized histogram expansion.
No change of scalar field or replacement of the sorted cable order occurs. -/
noncomputable def ofDenseSchedule {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    (program : Dense.Programs S) : Factory D K where
  L := S.budget
  hL := S.budget_pos
  generators := S.generators
  stages := S.rounds
  stages_pos := S.rounds_pos
  k := S.fanIn
  k_two := S.fanIn_two
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.weight_pos
  E := S.error
  E_pos := S.error_pos
  choose d hd _ _ _ input route := (program.run d hd _ _ input route).expansion

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileState
section


/-! # Intrinsic origin and terminal states at birth

A newly inserted profile site stores one concrete packet block. An origin
checks its spokes, while a terminal adds the one hook row per cable of its
oriented pool. A virtual singleton owner gives both blocks their physical
site-local addresses before they are carried into further combining steps.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedProfileState := (output e p bin perm positive first q).layout

/-- Work allocation used by the virtual address pass for newly inserted profile sites. -/
noncomputable def workAt : (layoutForPackedInheritedProfileState e p bin perm positive first q).Site → ℕ
  | .inl _ => 0
  | .inr ⟨a,v⟩ => BankCharges.volume e (blocks p.layout bin perm m a) (q a).val v

variable (a : S) {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileState e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileState e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Numeric profile operands installed by the site's virtual singleton cell. -/
noncomputable def raw := physicalRaw e p bin perm positive first q a id
  (workAt e p bin perm positive first q) siteID edgeID portID (fun _ => 0)

/-- One native origin block, with the selected first spoke and the fixed histogram. -/
noncomputable def originSite : Site :=
  let v := seedSite e p bin perm positive first q a (.inl ())
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inl ())
  ⟨workAt e p bin perm positive first q v,incoming (layoutForPackedInheritedProfileState e p bin perm positive first q) v,[],[tape]⟩

variable (binName : S → ℕ)

/-- Charged cables at the terminal, in the allocator's stable physical cable order. -/
noncomputable def eligible (d : Fin D) : List {z : p.layout.Edge // bin z = some (perm d a)} :=
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  letI := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  Finset.univ.sort

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
/-- The physical cable numbers strictly increase through the complete hook enumeration. -/
theorem eligible_increasing (d : Fin D) :
    (eligible p bin perm a d).Pairwise (fun u v => cableName p.layout u.val < cableName p.layout v.val) := by
  let key := fun z : {z : p.layout.Edge // bin z = some (perm d a)} => Fintype.equivFin p.layout.Edge z.val
  let _ := LinearOrder.lift' key ((Fintype.equivFin _).injective.comp Subtype.val_injective)
  exact (Finset.sortedLT_sort (Finset.univ : Finset {z : p.layout.Edge // bin z = some (perm d a)})).pairwise

omit [NeZero D] [Field K] [Fintype P] [Fintype S] in
private theorem mem_eligible (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) :
    z ∈ eligible p bin perm a d := by
  simp [eligible]

/-- For this orientation there is exactly one hook of each old matched cable at the terminal. -/
noncomputable def hookRows (t : Fin D × Bool) : List Record :=
  (eligible p bin perm a t.1).map fun z =>
    terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
      siteID edgeID portID binName t.1 z (decide (positive z.val = t.2))

/-- One native terminal block: selector, feeder and padding checks, followed by its
actual clipped hook rows in public old-cable order. -/
noncomputable def terminalSite (t : Fin D × Bool) : Site :=
  let v := seedSite e p bin perm positive first q a (.inr (.inl t))
  let tape := emitted e first (raw e p bin perm positive first q a siteID edgeID portID) (.inr (.inl t))
  ⟨workAt e p bin perm positive first q v,incoming (layoutForPackedInheritedProfileState e p bin perm positive first q) v,[],
    [tape ++ hookRows e p bin perm positive first q a siteID edgeID portID binName t]⟩

/-- The compact terminal hook block has one row per eligible old cable. -/
theorem hookRows_length (t : Fin D × Bool) :
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length =
      Fintype.card {z : p.layout.Edge // bin z = some (perm t.1 a)} := by
  simp [hookRows,eligible]

/-- Validity of this native per-terminal row list is precisely validity of the
physical hook rows whose decoded direction and sign select this terminal. -/
theorem hookRows_valid_iff (siteName : p.layout.Site → ℕ) (t : Fin D × Bool)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid boxes bank) ↔
      ∀ d z src, let row := endpointRecord p.layout bin perm m binName siteName positive a d z src
        (d,row.side) = t → (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
          siteID edgeID portID binName d z src).Valid boxes bank := by
  rcases t with ⟨d,side⟩
  simp only [hookRows,List.forall_mem_map,mem_eligible,true_implies]
  constructor
  · intro h d' z src he
    obtain rfl : d' = d := congrArg Prod.fst he
    have hv : (if src then positive z.val else !(positive z.val)) = side := congrArg Prod.snd he
    have hs : decide (positive z.val = side) = src := by
      cases src <;> cases hz : positive z.val <;> cases side <;> simp_all
    simpa only [hs] using h z
  · intro h z
    apply h d z (decide (positive z.val = side))
    refine Prod.ext ?_ ?_
    · rfl
    change (if decide (positive z.val = side) then positive z.val else !(positive z.val)) = side
    cases hz : positive z.val <;> cases side <;> decide

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedVirtualBank
section


/-! # Virtual singleton banks at newly inserted profile sites

An origin or a terminal has no self-loop, so its entire internal-guess block
is empty. Its unique site's work bits begin at zero, followed by the supplied
incidence words. These addresses and lookup semantics implement the finite
intrinsic site bank used by subsequent rounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

omit [Fintype P] in
/-- The one site's staging block in its own virtual cell has precisely its own work length. -/
theorem singleton_size : siteSize N id v aux = aux v := by
  let : Unique {u : N.Site // id u = v} := ⟨⟨⟨v,rfl⟩⟩,fun z => Subtype.ext z.property⟩
  exact Fintype.sum_unique (fun z : {u : N.Site // id u = v} => aux z.val)

omit [Fintype P] in
/-- In a virtual cell with no internal wire bits the site's work starts at zero. -/
theorem singleton_start (empty : guessedSize N id v = 0) :
    siteBase N id v siteID aux ⟨v,rfl⟩ = 0 := by
  rw [siteBase,empty,zero_add,CellSlabs.start]
  apply Finset.sum_eq_zero
  intro z _
  obtain rfl : z = ⟨v,rfl⟩ := Subtype.ext z.property
  simp

/-- Any incident cable's physical port follows the site's work block at its
stable incidence address, including the case that the cable width vanishes. -/
theorem singleton_wire (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (z : Incident N v) :
    wireBase N id v edgeID portID aux ⟨v,rfl⟩ z = aux v+wireStart N edgeID portID v z := by
  simp only [wireStart,wireBase,id_eq,noLoop z,dite_false,externalBase,singleton_size,add_zero]
  omega

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedVirtualBank := (output e p bin perm positive first q).layout
variable (a : S)

/-- A physical origin or terminal, excluding the paid one-copy sites. -/
def profileNode : Unit ⊕ (Fin D × Bool) → TemplateSite e
  | .inl u => .inl u
  | .inr t => .inr (.inl t)

omit [Fintype P] in
/-- Every wire incident to a new profile origin or terminal joins two distinct
sites, including selected hooks attached to an old self-loop. -/
theorem profile_noLoop (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    ∀ z : Incident (layoutForPackedInheritedVirtualBank e p bin perm positive first q) v,
      (layoutForPackedInheritedVirtualBank e p bin perm positive first q).src z.val ≠ (layoutForPackedInheritedVirtualBank e p bin perm positive first q).dst z.val := by
  intro v z h
  have hs := z.property.elim id (h.trans ·)
  obtain ⟨z,hz⟩ := z
  rcases z with z | z | ⟨s,z⟩
  · cases h
  · dsimp only [v,seedSite] at hs
    cases hs
  · have hf := bank_fields e p bin perm positive first q s z
    change (layoutForPackedInheritedVirtualBank e p bin perm positive first q).src (.inr (.inr ⟨s,z⟩)) = _ at hs h
    rw [hf.1,hf.2.1] at h
    rw [hf.1] at hs
    rcases z with t | ⟨u,t⟩ | ⟨u,c⟩
    · cases h
    · cases h
    · rcases r with ⟨⟩ | t <;> dsimp only [v,seedSite,profileNode,templateSrc] at hs <;> cases hs

omit [Fintype P] in
/-- The virtual internal block at a profile site is empty. -/
theorem profile_empty (r : Unit ⊕ (Fin D × Bool)) :
    let v := seedSite e p bin perm positive first q a (profileNode e r)
    guessedSize (layoutForPackedInheritedVirtualBank e p bin perm positive first q) id v = 0 := by
  intro v
  apply Finset.sum_eq_zero
  intro z _
  exact False.elim (profile_noLoop e p bin perm positive first q a r ⟨z.val,.inl z.property.1⟩
    (z.property.1.trans z.property.2.symm))

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedVirtualRead
section


/-! # Reading intrinsic site bits through a virtual physical cell

Slicing any finite prefix of a bit bank into the virtual cell's three regions
provides a concrete physical cell assignment. At a site without internal
wires, its canonical cable and work reads therefore recover precisely the
intrinsic input and work vectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Slice a bit stream at the actual local region boundaries of every virtual cell. -/
noncomputable def cellView (bank : ℕ → Bool) : CellBanks N id aux where
  guessed _ i := bank i.val
  staged c i := bank (guessedSize N id c+i.val)
  supplied c i := bank (guessedSize N id c+siteSize N id c aux+i.val)

/-- Slicing the bit stream and reassembling its three blocks agrees on its full allocated extent. -/
theorem view_read (bank : ℕ → Bool) {k : ℕ} (hk : k < aux v + incoming N v) :
    (cellView N aux bank).read v k = bank k := by
  let g := guessedSize N id v
  let a := siteSize N id v aux
  let n := suppliedSize N id v
  let W := cellView N aux bank
  have ht : k < g+a+n := by
    have h := singleton_size N v aux
    change k < aux v + (g+n) at hk
    change a = aux v at h
    omega
  change lookup (List.ofFn (W.guessed v) ++ (List.ofFn (W.staged v) ++ List.ofFn (W.supplied v))) k = _
  by_cases hg : k < g
  · exact lookup_prefix _ _ (⟨k,hg⟩ : Fin g)
  have hga : k = g+(k-g) := by omega
  rw [hga,lookup_after_prefix]
  by_cases ha : k-g < a
  · exact lookup_prefix _ _ (⟨k-g,ha⟩ : Fin a)
  have hab : k-g = a+(k-g-a) := by omega
  rw [hab,lookup_after_prefix]
  have hread := lookup_prefix (W.supplied v) [] (⟨k-g-a,by omega⟩ : Fin n)
  simpa only [List.append_nil,cellView,W,Nat.add_assoc] using hread

/-- On a virtual singleton without an internal wire, its staged word reads the initial prefix. -/
theorem view_stage (empty : guessedSize N id v = 0) (bank : ℕ → Bool) (i : Fin (aux v)) :
    siteWords N id v siteID aux ((cellView N aux bank).staged v) ⟨v,rfl⟩ i = bank i.val := by
  let W := cellView N aux bank
  have h := site_at N id v aux siteID (W.guessed v) (W.staged v) (W.supplied v) ⟨v,rfl⟩ i
  rw [singleton_start N v aux siteID empty,zero_add] at h
  exact h.symm.trans (view_read N v aux bank (i.isLt.trans_le (Nat.le_add_right _ _)))

/-- The virtual cell reads the physical cable on its canonical lane, after the work prefix. -/
theorem view_cable (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (bank : ℕ → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) :
    (cellView N aux bank).wires edgeID portID v z.val k =
      bank (aux v+(sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val) := by
  let W := cellView N aux bank
  let idx := sourceOrder N edgeID portID v (.inl ⟨z,k⟩)
  have h := assignment_at N id v edgeID portID aux (W.guessed v) (W.staged v) (W.supplied v) ⟨v,rfl⟩ z k
  rw [singleton_wire N v aux edgeID portID noLoop z,Nat.add_assoc,← wireOrdinal] at h
  exact h.symm.trans (view_read N v aux bank (Nat.add_lt_add_left idx.isLt _))

/-- A complete input to the physical site table reads only its own incident cable values. -/
theorem view_wires_eq (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (b c : ℕ → Bool) (h : ∀ i : Fin (incoming N v), b (aux v+i.val) = c (aux v+i.val)) :
    (cellView N aux b).wires edgeID portID v = (cellView N aux c).wires edgeID portID v := by
  funext z k
  by_cases hv : N.src z = v ∨ N.dst z = v
  · exact (view_cable N v aux edgeID portID noLoop b ⟨z,hv⟩ k).trans
      ((h _).trans (view_cable N v aux edgeID portID noLoop c ⟨z,hv⟩ k).symm)
  · have hn : ¬(N.src z = v ∧ N.dst z = v) := fun h => hv (.inl h.1)
    simp [CellBanks.wires,assignment,hv,hn]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedProfileRoom
section


/-! # Address bounds for the intrinsic profile birth packets

All occupied source ports are canonical virtual-cell incidence words, and the
site slab begins at zero. Terminal hook comparisons use one contiguous wire
and one clipped interval of the original terminal row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse CellAddresses
open scoped Classical

private theorem end_room {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (aux : N.Site → ℕ) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (noloop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (z : N.Edge) (src : Bool)
    (hv : incidentSite N z src = v) (k : Fin (N.width z)) :
    cableBase N id aux edgeID portID z src+k.val < aux v + incoming N v := by
  subst v
  let u := incidentWire N z src
  change wireBase N id (incidentSite N z src) edgeID portID aux ⟨incidentSite N z src,rfl⟩ u + k.val < _
  rw [singleton_wire N _ aux edgeID portID noloop u,Nat.add_assoc]
  exact Nat.add_lt_add_left ((wireOrdinal N edgeID portID _ u k).symm.trans_lt
    (sourceOrder N edgeID portID _ (.inl ⟨u,k⟩)).isLt) _

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (a : S)
noncomputable abbrev layoutForPackedInheritedProfileRoom := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (layoutForPackedInheritedProfileRoom e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (layoutForPackedInheritedProfileRoom e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => layoutForPackedInheritedProfileRoom e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID
local notation3 "tape₀" => terminalWords e raw₀

omit [Fintype P] in
/-- The work prefix begins at zero for every true profile origin or terminal. -/
theorem profile_start (r : Unit ⊕ (Fin D × Bool)) :
    let v := v₀ (profileNode e r)
    siteBase G₀ id v siteID work₀ ⟨v,rfl⟩ = 0 :=
  singleton_start G₀ _ work₀ siteID (profile_empty e p bin perm positive first q a r)

/-- The origin spoke lies in the complete intrinsic bank at the origin. -/
theorem origin_room (t : Fin D × Bool) (i : Fin j₀) (k : Fin (Nat.clog 2 e.count)) :
    (physicalPort m (originWords e raw₀) (.inl t)).atBit i k < (orig₀).size := by
  let v := v₀ (.inl ())
  let z : (G₀).Edge := .inr (.inr ⟨a,.inl t⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z true,Nat.clog 2 e.count,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inl ())) z true
    rfl (finProdFinEquiv (i,k))

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- The terminal's canonical selector lies in the intrinsic bank. -/
theorem terminal_spoke_room (t : Fin D × Bool) (i : Fin j₀) (k : Fin (Nat.clog 2 e.count)) :
    (physicalPort m (tape₀ t) (.inr (.inl ()))).atBit i k < (term₀ t).size := by
  let v := v₀ (.inr (.inl t))
  let z : (G₀).Edge := .inr (.inr ⟨a,.inl t⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z false,Nat.clog 2 e.count,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t)) z false
    rfl (finProdFinEquiv (i,k))

/-- Every compact feeder bit of this terminal lies in its intrinsic bank. -/
theorem terminal_feeder_room (t : Fin D × Bool) (f : Fin e.count) (i : Fin ((q a).val f)) (k : Fin m) :
    (physicalPort m (tape₀ t) (.inr (.inr (.inr f)))).atBit i k < (term₀ t).size := by
  let v := v₀ (.inr (.inl t))
  let z : (G₀).Edge := .inr (.inr ⟨a,.inr (.inl (f,t))⟩)
  change (⟨cableBase G₀ id work₀ edgeID portID z true,m,1⟩ : Port).atBit i k < _
  rw [lane_add]
  exact end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t)) z true
    rfl (finProdFinEquiv (i,k))

/-- At one terminal's selected old cable the clipped input comparisons access
only the finite original staging row and the true cable in the incoming array. -/
theorem hook_local (t : Fin D × Bool) (z : {z : p.layout.Edge // bin z = some (perm t.1 a)})
    (f g : ℕ → Bool) (same : ∀ i < (term₀ t).size, f i = g i) :
    let src := decide (positive z.val = t.2)
    let r := terminalHook e p bin perm positive first q a id work₀ siteID edgeID portID binName t.1 z src
    r.Valid [] f ↔ r.Valid [] g := by
  intro src r
  let v := v₀ (.inr (.inl t))
  let u := seedHook e p bin perm a t.1 z src
  let desc := descriptor p.layout bin perm m binName z (some (t.1,true))
  let L := terminalLayout j₀ m (q a).val
  let original := L.port (.inr (.inl ()))
  let dest := incidentSite G₀ u false
  let off := siteBase G₀ id dest siteID work₀ ⟨dest,rfl⟩
  let wire := cableBase G₀ id work₀ edgeID portID u false
  have hside : (if src then positive z.val else !(positive z.val)) = t.2 := by
    have pick (b s : Bool) : (if decide (b = s) then b else !b) = s := by cases b <;> cases s <;> decide
    exact pick _ _
  have hd : dest = v := (hook_fields e p bin perm positive first q binName a t.1 z src).2.1.trans <|
    congrArg (fun side => v₀ (.inr (.inl (t.1,side)))) hside
  have hzero : off = 0 := by
    have h := congrArg (fun w => siteBase G₀ id w siteID work₀ ⟨w,rfl⟩) hd
    exact h.trans (profile_start e p bin perm positive first q a siteID (.inr t))
  change (∀ copy < 1, ∀ k < desc.span,
    f ((desc.terminalPort ⟨off+original.base,0,1⟩).atBit copy k) = f ((⟨wire,0,1⟩ : Port).atBit copy k)) ↔
    ∀ copy < 1, ∀ k < desc.span,
    g ((desc.terminalPort ⟨off+original.base,0,1⟩).atBit copy k) = g ((⟨wire,0,1⟩ : Port).atBit copy k)
  apply forall_congr'; intro i
  apply imp_congr_right; intro hi
  obtain rfl : i = 0 := by omega
  apply forall_congr'; intro k
  apply imp_congr_right; intro hk
  let idx : Fin ((layout p.layout bin perm m).width (z.val,some (t.1,true))) :=
    ⟨k,hk.trans_eq (descriptor_width p.layout bin perm m binName z _).symm⟩
  let B := bundle p.layout bin perm m positive a
  let ord := B.order t.1 ⟨prefixEdge p.layout bin perm m a t.1 z,idx⟩
  have ord_eq := terminalPort_atBit p.layout bin perm m binName positive a t.1 z original 0 idx
  have stage_eq : (desc.terminalPort ⟨off+original.base,0,1⟩).atBit 0 k = original.atBit 0 ord := by
    rw [hzero,zero_add]
    simpa only [original,BankLayout.port,CutDescriptor.terminalPort,CutDescriptor.slice,Port.atBit,zero_mul,add_zero] using (show (desc.terminalPort original).atBit 0 k = original.atBit 0 ord from ord_eq)
  rw [stage_eq]
  have left := inputBit_lt m j₀ (q a).val ord
  have right := end_room G₀ v work₀ edgeID portID (profile_noLoop e p bin perm positive first q a (.inr t))
    u false hd (⟨k,hk.trans_eq (hook_fields e p bin perm positive first q binName a t.1 z src).2.2.symm⟩)
  have hs := same (original.atBit 0 ord) (left.trans_le (Nat.le_add_right (term₀ t).work _))
  have hw := same (wire+k) right
  simpa only [Port.atBit,zero_mul,add_zero,mul_one] using (congrArg₂ Eq hs hw).to_iff

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedBirthRaw
section


/-! # Intrinsic raw words shared by all new seed sites

The site-local packet starts with its own work region. Every named physical
source follows that region at its virtual-cell incidence address. Paid sites
reserve their two complete one-copy staging blocks, and origin and terminal
sites reserve their padded profile banks. All box IDs are local to the new site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The multiplicity word which allocates the work at a particular fixed seed site. -/
def workCount : TemplateSite e → Option (Fin e.count)
  | .inl _ | .inr (.inl _) => none
  | .inr (.inr ⟨a,_⟩) => some a

/-- Fixed number of work bits per occurrence at a new physical site. -/
noncomputable def workScale : TemplateSite e → ℕ
  | .inl _ => Fintype.card (Fin D × Bool)*(Fintype.card (Fin D × Bool)*Nat.clog 2 e.count)
  | .inr (.inl _) => Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count + 2*m)
  | .inr (.inr ⟨a,v⟩) => 2 * PaidBox.arity e a v

/-- Actual immutable site's local work length at the accepted multiplicities. -/
noncomputable def intrinsicWork (j : ℕ) (p : Fin e.count → ℕ) (v : TemplateSite e) : ℕ :=
  workScale e v * (workCount e v).elim j p

/-- Intrinsic work agrees with the whole padded bank at both profile site kinds. -/
theorem work_profile (j : ℕ) (p : Fin e.count → ℕ) (hp : ∑ i,p i = j) (r : Unit ⊕ (Fin D × Bool)) :
    intrinsicWork e j p (profileNode e r) = BankCharges.volume e j p (profileNode e r) := by
  rcases r with ⟨⟩ | t
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,originStride]
    ac_rfl
  · simp only [intrinsicWork,workScale,workCount,profileNode,BankCharges.volume,Option.elim,terminalStride j m p hp]
    ac_rfl

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedBirthRaw := (output e p bin perm positive first q).layout
variable (a : S) {ne np : ℕ} (edgeID : (layoutForPackedInheritedBirthRaw e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => layoutForPackedInheritedBirthRaw e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a

/-- The two possible endpoint starts in the immutable new incidence array. -/
noncomputable def newEnd (z : TemplateEdge e) (src : Bool) : ℕ :=
  let u : (G₀).Edge := .inr (.inr ⟨a,z⟩)
  if src then wireStart G₀ edgeID portID ((G₀).src u) ⟨u,.inl rfl⟩
  else wireStart G₀ edgeID portID ((G₀).dst u) ⟨u,.inr rfl⟩

/-- Complete immutable operands for the shared origin/terminal/paid packet emitters. -/
noncomputable def relativeRaw : Raw e → ℕ
  | .inl i => i.elim j₀ (q a).val
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => 0
  | .inr ⟨v,some (some r)⟩ => (reference e v r).elim 0 fun u =>
    intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u.1 u.2

/-- A real physical input uses the immutable work prefix and the true stable endpoint start. -/
theorem relative_raw_ref (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (src : Bool)
    (h : reference e v r = some (u,src)) :
    relativeRaw e p bin perm positive first q a edgeID portID (.inr ⟨v,some (some r)⟩) =
      intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src := by
  simp [relativeRaw,h]

variable {ns : ℕ} (siteID : (layoutForPackedInheritedBirthRaw e p bin perm positive first q).Site ↪ Fin ns)

/-- On the origin or terminal's own prepared pins, the intrinsic raw operand
vector is precisely the one used by its proved birth state. -/
theorem relative_profile_words (r : Unit ⊕ (Fin D × Bool)) :
    let v := profileNode e r
    let trueRaw := raw e p bin perm positive first q a siteID edgeID portID
    let rel := relativeRaw e p bin perm positive first q a edgeID portID
    ∀ i : Operands e v, word e rel (pin e v i) = word e trueRaw (pin e v i) := by
  intro v trueRaw rel
  have hoff : trueRaw (.inr ⟨v,none⟩) = 0 := profile_start e p bin perm positive first q a siteID r
  have href (b : Bases e v) : rel (.inr ⟨v,some (some b)⟩) = trueRaw (.inr ⟨v,some (some b)⟩) := by
    cases hr : reference e v b with
    | none => simp [rel,trueRaw,relativeRaw,raw,physicalRaw,hr]
    | some pair =>
      obtain ⟨u,src⟩ := pair
      let z : (G₀).Edge := .inr (.inr ⟨a,u⟩)
      let endSite := incidentSite G₀ z src
      let fine := seedSite e p bin perm positive first q a v
      have hsite : endSite = fine := reference_site e p bin perm positive first q a v b u src hr
      have hn : ∀ z : Incident G₀ endSite, (G₀).src z.val ≠ (G₀).dst z.val :=
        hsite.symm ▸ profile_noLoop e p bin perm positive first q a r
      have hh := singleton_wire G₀ endSite (workAt e p bin perm positive first q) edgeID portID hn (incidentWire G₀ z src)
      have workeq : intrinsicWork e j₀ (q a).val v = workAt e p bin perm positive first q endSite :=
        (work_profile e j₀ (q a).val (profileCounts_total e _ q a) r).trans
          (congrArg (workAt e p bin perm positive first q) hsite).symm
      simp only [rel,trueRaw,raw,physicalRaw,relativeRaw,hr,Option.elim_some]
      change intrinsicWork e j₀ (q a).val v + newEnd e p bin perm positive first q a edgeID portID u src =
        cableBase G₀ id (workAt e p bin perm positive first q) edgeID portID z src
      rw [workeq]
      apply Eq.trans _ hh.symm
      cases src <;> rfl
  rcases r with ⟨⟩ | t <;> intro i <;> rcases i with _ | h | b
  all_goals first | exact hoff.symm | rfl | exact href _

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedBirthAdjust
section


/-! # Shared word circuit for intrinsic work prefixes

The immutable seed packet reads its multiplicities and canonical virtual
endpoints. Its location fields use zero offsets and zero local box IDs.
Every occupied endpoint obtains one site-work addition, with a fixed scale
determined by the paid template. Absent fields share the zero expression.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening.StaticRows BankJoint ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Intrinsic arithmetic at one pin of the complete shared paid-site directory. -/
noncomputable def adjust : Raw e → WidthExpr (Raw e)
  | .inl i => .field (.inl i)
  | .inr ⟨_,none⟩ | .inr ⟨_,some none⟩ => .const 0
  | .inr ⟨v,some (some b)⟩ =>
    match reference e v b with
    | none => .const 0
    | some _ => .binary .add (PoolCircuit.scaleExpr (.inl (workCount e v)) (workScale e v))
        (.field (.inr ⟨v,some (some b)⟩))

/-- Once the final nonnegative operand fits, the repeated scaling and its final addition fit too. -/
theorem adjust_fits (w : ℕ) (source : Raw e → ℕ) (h : ∀ i, source i < 2^w) (r : Raw e)
    (hout : (adjust e r).eval source < 2^w) : (adjust e r).Fits w source := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact h _
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases he : reference e v b with
    | none => simp [adjust,he,WidthExpr.Fits]
    | some u =>
      simp only [adjust,he,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval] at hout
      simp only [adjust,he,WidthExpr.Fits,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval]
      exact ⟨PoolCircuit.scale_fits w source _ _ (h _) (by omega),h _,hout⟩

/-- Static cost coefficient of all relative address computations at one seed. -/
noncomputable def adjustNodes := ∑ r : Raw e, (adjust e r).nodes

/-- The common adjustment frame returns all origin, terminal and paid-site
relative operands from one shared source, for every fitting input setting. -/
theorem exists_adjustFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ source.size + 1 +
      Fintype.card S * (adjustNodes e * (100*(w+1)^2)) ∧
      ∀ x s r, let raw := fun i => value (fun j => source.eval x (s,i,j))
        (adjust e r).eval raw < 2^w → value (fun j => f.eval x (s,r,j)) = (adjust e r).eval raw := by
  let leaf (z : S × Raw e) := ((adjust e z.2).frame w).subst
    (Frame.initial (fun i : Raw e × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let picks (i : S × Raw e × Fin w) : Σ _ : S × Raw e, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select picks).subst source,?_,?_⟩
  · have hl (z : S × Raw e) : (leaf z).size ≤ (adjust e z.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (adjust e z.2).frame_size w
    have ht := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
    have hsum : (∑ z : S × Raw e, (adjust e z.2).nodes*(100*(w+1)^2)) =
        Fintype.card S * (adjustNodes e*(100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        adjustNodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [hsum] at ht
    simp only [Frame.subst_size,Frame.select_size]
    omega
  · intro x s r raw hout
    let localBits := fun i : Raw e × Fin w => source.eval x (s,i)
    have hval : (fun j => ((joint.select picks).subst source).eval x (s,r,j)) = ((adjust e r).frame w).eval localBits := by
      funext j
      simp [picks,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hval]
    exact (adjust e r).frame_value w localBits (adjust_fits e w raw (fun _ => value_lt _) r hout)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedBirthRawFrame
section


/-! # One shared executable intrinsic operand frame for every seed

The two live histogram inputs and the virtual endpoint address views supply
the complete immutable site fields. The circuit is chosen before the represented
combining step, works on all accepted branches, and uses no physical constants
from the current contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork Word CellAddressCircuit CellAddressPhysical

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n s k u C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

private noncomputable def zeroIDs : Frame σ (Fin (siteCapacity e s n) × Fin w) :=
  (zero (σ := σ)).select (fun _ => ())

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev layoutForPackedInheritedBirthRawFrame := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u)
variable (cell : (layoutForPackedInheritedBirthRawFrame e p bin perm positive first q).Site → Fin C) (aux : (layoutForPackedInheritedBirthRawFrame e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => layoutForPackedInheritedBirthRawFrame e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
variable {x : σ → Bool} (rep : Represents (layoutForPackedInheritedBirthRawFrame e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (layoutForPackedInheritedBirthRawFrame e p bin perm positive first q) v < 2^w)

include rep room in
private theorem source_adjust (a : S)
    (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val)
    (r : Raw e) :
    let base := rawWord e seed s k counts (Views.frame F) (zeroIDs (s := s) (n := n) e) x a
    (adjust e r).eval base = relativeRaw e p bin perm positive first q a eID portID r := by
  intro base
  have hc (i : Option (Fin e.count)) : base (.inl i) = i.elim (blocks p.layout bin perm m a) (q a).val := hcount i
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact hc i
  · rfl
  · rfl
  · cases hr : reference e v b with
    | none => simp [adjust,relativeRaw,hr,WidthExpr.eval]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have he : base (.inr ⟨v,some (some b)⟩) = newEnd e p bin perm positive first q a eID portID z src := by
        cases src
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inr (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.dest_value F G₀ cell aux sID eID portID rep room _
        · simp only [base,rawWord,hr]
          change value (fun j => (Views.frame F).eval x (.inl (.inl (.inl (edgeSlot e k (seed a) z))),j)) = _
          rw [edgeSlot_actual e p bin perm positive first q oldEdge seed]
          exact Views.source_value F G₀ cell aux sID eID portID rep room _
      simp only [adjust,hr,WidthExpr.eval,Op.apply,PoolCircuit.scale_eval,hc,he,relativeRaw,Option.elim_some,
        intrinsicWork]

omit rep room in
private theorem relative_fit (a : S) (hcount : ∀ i, value (fun j => counts.eval x (a,i,j)) =
    i.elim (blocks p.layout bin perm m a) (q a).val)
    (fit : ∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
      incoming G₀ (seedSite e p bin perm positive first q a v) < 2^w) (r : Raw e) :
    relativeRaw e p bin perm positive first q a eID portID r < 2^w := by
  rcases r with i | ⟨v,(_ | _ | b)⟩
  · exact (hcount i).symm.trans_lt (value_lt _)
  · exact Nat.two_pow_pos _
  · exact Nat.two_pow_pos _
  · cases hr : reference e v b with
    | none => simp [relativeRaw,hr]
    | some pair =>
      obtain ⟨z,src⟩ := pair
      have hv := reference_site e p bin perm positive first q a v b z src hr
      have hf := fit v
      rw [relative_raw_ref e p bin perm positive first q a eID portID v b z src hr]
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_left _ _) hf
      cases src
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inr rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv
      · apply (Nat.le_add_right _ _).trans ((wireEnd_le G₀ eID portID _ ⟨.inr (.inr ⟨a,z⟩),.inl rfl⟩).trans_eq _)
        exact congrArg (incoming G₀) hv

/-- One finite gate list gives all immutable origin, terminal and paid raw fields.
It is chosen before the pack, masks, accepted histogram and address interpretation. -/
theorem exists_relativeRawFrame :
    ∃ f : Frame σ (S × Raw e × Fin w), f.size ≤ counts.size+(Views.frame F).size+3+
      Fintype.card S*(adjustNodes e*(100*(w+1)^2)) ∧
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
      (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
      (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
      let G := (output e p bin perm positive first q).layout
      let site := siteRows e p oldSite seed
      let edge := outputRows e p bin perm positive first q oldEdge seed
      ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
        (∀ v, incoming G v < 2^w) → ∀ a,
          (∀ i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          (∀ v, intrinsicWork e (blocks p.layout bin perm m a) (q a).val v +
            incoming G (seedSite e p bin perm positive first q a v) < 2^w) →
          ∀ r, value (fun j => f.eval x (a,r,j)) = relativeRaw e p bin perm positive first q a edge portID r := by
  let ids := zeroIDs (σ := σ) (s := s) (n := n) (w := w) e
  let base := install e seed s k counts (Views.frame F) ids
  obtain ⟨f,hs,hf⟩ := exists_adjustFrame e w base
  refine ⟨f,?_,?_⟩
  · have hi : ids.size ≤ 1 := by
      change ((zero (σ := σ)).select _).size ≤ 1
      rw [Frame.select_size]
      exact zero_size
    have hb := install_size e seed s k counts (Views.frame F) ids
    change base.size ≤ _ at hb
    omega
  · intro P _ bits p bin perm positive first q oldSite oldEdge portID G site edge cell aux x rep room a hcount fit r
    have hr := source_adjust e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep room a hcount r
    have he := hf x a r
    dsimp only at hr he
    rw [funext (install_value e seed s k counts (Views.frame F) ids x a)] at he
    rw [hr] at he
    exact he (relative_fit e seed counts p bin perm positive first q oldEdge portID a hcount fit r)

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P089
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistoryBoundaryPoints
section


/-! # Translating a fixed finite geodesic catalog on public deck coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.Catalog Shortening.PublicRelative Crossing Cover Cover.AddressCircuit Epoch
open StackFrame RationalHitting
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

private theorem productMul_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (ProductSlots q l ⊕ ProductSlots q l) (ProductSlots q l),
      f.size ≤ 1 + q*C*(l+1)^e ∧ ∀ a b : Fin q → Deck l,
        f.eval (Sum.elim (productWires l a) (productWires l b)) = productWires l (a*b) := by
  obtain ⟨C,e,hm⟩ := deckMul_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨f,hf,ev⟩ := hm l
  let wires (i : Fin q) : Slots (width l) ⊕ Slots (width l) → ProductSlots q l ⊕ ProductSlots q l :=
    Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))
  let row (i : Fin q) := f.subst (Frame.initial (wires i))
  obtain ⟨out,hs,he⟩ := exists_parallelFrames (out := fun _ : Fin q => Slots (width l)) row
  refine ⟨out.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩),?_,?_⟩
  · simpa [row,Nat.mul_assoc] using hs.trans (Nat.add_le_add_left (Finset.sum_le_sum
      (fun (i : Fin q) _ => show (row i).size ≤ C*(l+1)^e by simpa [row] using hf)) 1)
  · intro a b
    let x := Sum.elim (productWires l a) (productWires l b)
    have hw (i : Fin q) : (Frame.initial (wires i)).eval x = Sum.elim (deckWires l (a i)) (deckWires l (b i)) := by
      funext j
      cases j <;> simp [wires,x,productWires]
    funext j
    rw [Frame.select_eval]
    change out.eval x ⟨j.1,j.2⟩ = _
    rw [he]
    exact (Frame.subst_eval f (Frame.initial (wires j.1)) x j.2).trans
      (by rw [hw,ev]; rfl)

variable {I M : Type*} [Fintype I] [Fintype M] {q : ℕ} (enum : Fin q ≃ I)

/-- A single lookup of a relative template provides its canonical chart index and its
tile carry. Right multiplication by that carry gives the true tile of the translated
point, including boundary points. The polynomial bound is uniform over the point table. -/
theorem translatedPoint_frames (S : Finset (HyperbolicHost I)) :
    ∃ C e : ℕ, ∀ (d : ℕ) (point : M → HyperbolicHost I),
      ∃ f : Frame (M ⊕ ProductSlots q (d+1)) (ProductSlots q (d+1) ⊕ ↥S),
        f.size ≤ C*(d+2)^e ∧ ∀ m (a : I → gamma 1),
          f.eval (Sum.elim (fun s => decide (s=m)) (productWires _ (fun i => (a (enum i) : Deck (d+1))))) =
            quotientRow enum S d rfl (productProjection (d+1) (translatePoint a (point m))) := by
  obtain ⟨U,u,hm⟩ := productMul_frames
  let B : TimeBound := 1 + .const (q*U)*TimeBound.variable^u +
    .const (Fintype.card M*(3*Fintype.card M+2)) +
    (.const (90*q)*TimeBound.variable + .const (Fintype.card ↥S)) * .const (2*Fintype.card M+1)
  obtain ⟨C,e,_,_,hb⟩ := B.growth
  refine ⟨C,e,?_⟩
  intro d point
  let l := d+1
  let one (m : M) := fun t => decide (t=m)
  have hinj : Function.Injective one := by
    intro a b h
    have h' := congrFun h a
    simpa [one] using h'
  let tab (m : M) : ProductSlots q l ⊕ ↥S → Bool := Sum.elim
    (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i)))
    (fun t => decide (t.val=normalize (point m)))
  obtain ⟨table,ht,et⟩ := lookupFrame one hinj tab
  obtain ⟨mul,hs,em⟩ := hm q l
  let source := (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).withInput
  let pair : ProductSlots q l ⊕ ProductSlots q l → (M ⊕ ProductSlots q l) ⊕ (ProductSlots q l ⊕ ↥S) :=
    Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (.inl i))
  let suffix := parallelFrame (mul.subst (Frame.initial pair)) (Frame.initial (fun i : ↥S => .inr (.inr i)))
  refine ⟨suffix.subst source,?_,?_⟩
  · have hc : Fintype.card (ProductSlots q l ⊕ ↥S) = 90*q*(d+2)+Fintype.card ↥S := by
      simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width,l]; ring
    rw [hc] at ht
    have hsize : (suffix.subst source).size = table.size + mul.size := by simp [suffix,source]
    rw [hsize]
    have h := hb (d+2) (by omega)
    simp only [B,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_variable,
      TimeBound.eval_const,TimeBound.eval_numeral] at h
    change mul.size ≤ 1 + q*U*(d+2)^u at hs
    omega
  · intro m a
    let x := Sum.elim (one m) (productWires l (fun i => (a (enum i) : Deck l)))
    have ht : (table.subst (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l))).eval x = tab m := by
      have hi : (Frame.initial (Sum.inl : M → M ⊕ ProductSlots q l)).eval x = one m := funext fun _ => by simp [x]
      funext j
      rw [Frame.subst_eval,hi,et]
    have hp : (Frame.initial pair).eval (source.eval x) = Sum.elim
        (productWires l (fun i => (a (enum i) : Deck l)))
        (productWires l (fun i => productAddress d (productProjection (d+1) (point m)) (enum i))) := by
      funext j
      cases j with
      | inl j => simp [pair,source,x]
      | inr j => simp only [pair,Frame.initial_eval,Sum.elim_inr,source,Frame.withInput_eval_inr,ht,tab,Sum.elim_inl]
    funext j
    cases j with
    | inl j =>
      change (suffix.subst source).eval x (.inl j) = _
      simp only [Frame.subst_eval,suffix,parallelFrame_eval_inl,hp,em,quotientRow,Sum.elim_inl,
        productAddress_translate]
      rfl
    | inr j =>
      change (suffix.subst source).eval x (.inr j) = _
      rw [Frame.subst_eval]
      simp only [suffix,parallelFrame_eval_inr,Frame.initial_eval,source,Frame.withInput_eval_inr,ht,
        tab,Sum.elim_inr,quotientRow,relative_projection,normalize_translate]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedHistorySubdivisionPointers
section


/-! # Stable cable, width, and pointer words for a subdivided public row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open ParseBatchSort BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major hop ID in the stripe reserved for each old edge. -/
def edgeIndex (E extra : ℕ) : Fin E × Fin (extra+1) ≃ Fin ((extra+1)*E) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm E (extra+1)))

/-- Public fields of one reserved subdivision cable. The two flag bits are
occupancy (true) and the geodesic charge (false). -/
abbrev CableBit (w : ℕ) := Bool ⊕ (Fin w ⊕ Bool × Fin w)

/-- A cable endpoint is an old dynamic pointer or a new static equality-site ID. -/
inductive Pointer
  | old (source : Bool)
  | equality (id : ℕ)

/-- The ordered endpoints of a charged hop, retained frozen wire, or unused stripe.
Unused slots point at the original source at both ends. -/
def pointer (V extra e j : ℕ) (active source : Bool) : Pointer :=
  if active then
    if source then
      if j=0 then .old true else .equality (V+extra*e+(j-1))
    else
      if j=extra then .old false else .equality (V+extra*e+j)
  else .old (if j=0 then source else true)

variable {M : Type*} [Fintype M] {q l V E w extra : ℕ}
abbrev X := Pins M q l V E w

def ptrExpr (e : Fin E) (j : Fin w) : Pointer → Expr (X (M := M) (q := q) (l := l) (V := V) (E := E) (w := w))
  | .old side => .input (.inr (.inr (.inr (e,.inr (side,j)))))
  | .equality n => .const (n.testBit (w-1-j.val))

def bitExpr (e : Fin E) (j : Fin (extra+1)) :
    CableBit w → Expr (Pins M q l V E w) :=
  let active : Expr _ := .input (.inr (.inl e))
  let width (bit : Fin w) : Expr _ := .input (.inr (.inr (.inr (e,.inl bit))))
  fun field => match field with
    | .inl true => if j.val=0 then .input (.inl (e,.inl ())) else active
    | .inl false => active
    | .inr (.inl bit) => if j.val=0 then width bit else .and active (width bit)
    | .inr (.inr (side,bit)) => mux active (ptrExpr e bit (pointer V extra e.val j.val true side))
      (ptrExpr e bit (pointer V extra e.val j.val false side))

/-- Parallel Boolean writer for all cable fields of the next sparse layout. -/
noncomputable def cableFrame (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    Frame (Pins M q l V E w) (Fin ((extra+1)*E) × CableBit w) :=
  (Frame.initial id).step (fun a => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)

omit [Fintype M] in
private theorem ptr_size (e : Fin E) (j : Fin w) (p : Pointer) :
    (ptrExpr (M := M) (q := q) (l := l) (V := V) e j p).size = 1 := by cases p <;> rfl

/-- Constant gates per bit suffice: the equality-site ID is a static literal. -/
theorem cableFrame_size (M : Type*) [Fintype M] (q l V E w extra : ℕ) :
    (cableFrame M q l V E w extra).size ≤ (extra+1)*E*(2+3*w)*8 := by
  have h (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
      (bitExpr (M := M) (q := q) (l := l) (V := V) e j b).size ≤ 8 := by
    rcases b with (b | b | ⟨side,bit⟩)
    · cases b <;> simp [bitExpr,Expr.size]
      split <;> simp [Expr.size]
    · simp only [bitExpr]; split <;> simp [Expr.size]
    · simp [bitExpr,mux,Expr.size,ptr_size]
  have b := Frame.step_size_le (Frame.initial (id : Pins M q l V E w → _))
    (fun a : Fin ((extra+1)*E) × CableBit w => bitExpr ((edgeIndex E extra).symm a.1).1 ((edgeIndex E extra).symm a.1).2 a.2)
    8 (fun a => h _ _ _)
  simpa [cableFrame,CableBit,Nat.mul_comm 8,show w + 2*w=3*w by omega] using b

/-- Evaluate one pointer from the stored old address or its fixed new ID. -/
def Pointer.value (x : Pins M q l V E w → Bool) (e : Fin E) : Pointer → ℕ
  | .old side => Shortening.PublicEndpoints.address (fun j => x (.inr (.inr j))) e side
  | .equality n => n % (2^w)

private theorem bit_eval (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (b : CableBit w) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),b) = (bitExpr e j b).eval x := by
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simp [cableFrame,hx]

theorem cableFrame_present (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl true) =
      if j.val=0 then x (.inl (e,.inl ())) else x (.inr (.inl e)) := by rw [bit_eval]; simp [bitExpr]; split <;> rfl

theorem cableFrame_charge (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inl false) = x (.inr (.inl e)) := by
  rw [bit_eval]; rfl

theorem cableFrame_width (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inl b))) =
      if j.val=0 ∨ x (.inr (.inl e))=true then value (fun b => x (.inr (.inr (.inr (e,.inl b))))) else 0 := by
  simp_rw [bit_eval]
  by_cases hj : j.val=0
  · simp [bitExpr,hj,Expr.eval]
  · have hz : value (fun _ : Fin w => false) = 0 := by
      induction w with
      | zero => rfl
      | succ k ih => simpa [value] using ih
    cases he : x (.inr (.inl e)) <;> simp [bitExpr,hj,he,Expr.eval,hz]

theorem cableFrame_pointer (x : Pins M q l V E w → Bool) (e : Fin E) (j : Fin (extra+1)) (side : Bool) :
    value (fun b => (cableFrame M q l V E w extra).eval x (edgeIndex E extra (e,j),.inr (.inr (side,b)))) =
      (pointer V extra e.val j.val (x (.inr (.inl e))) side).value x e := by
  have hp (p : Pointer) : value (fun b => (ptrExpr e b p).eval x) = p.value x e := by
    cases p with
    | old side => rfl
    | equality n => exact ParseRecords.bigValue_testBit w n
  simp_rw [bit_eval,bitExpr,mux_eval,Expr.eval]
  by_cases he : x (.inr (.inl e)) = true
  · simp [he,hp]
  · have hf := Bool.eq_false_iff.mpr he
    simp [hf,hp]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.B0366a
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidState
section
/-! # Persistent private state of a newly inserted paid term

The auxiliary bits are guessed first; the incident word array follows them.
The strided site fragment uses zero as its intrinsic offset and a single
private factor at local ordinal zero. Only one auxiliary string is accepted
for each incident input. These facts remain true for an empty multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical


variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- Two equal-size regions, cable-major and copy-major, of the intrinsic paid-site work bank. -/
def work := c*(∑ r,w r) + c*(∑ r,w r)

/-- Addresses of the actual cable bundles in the current incoming array. -/
def source (r : Fin n) := work w c + starts r

/-- A fresh persistent site with one local box, one layer, and the certified work extent. -/
def born (f : Factor) : Site :=
  ⟨work w c,incoming,[[f]],[(PaidBinding.fragment w c 0 0 (source w c starts) [[f]]).records]⟩

/-- The initial state exposes the true paid fragment, including its whole-bundle ties. -/
theorem directory (f : Factor) :
    (born w c incoming starts f).directory = PaidBinding.fragment w c 0 0 (source w c starts) [[f]] := by
  simp [Site.directory,Site.rows,born,PaidBinding.fragment]

/-- Every canonical incoming bundle lies in the site's current incidence area. -/
def Room : Prop := ∀ r, starts r + c*w r ≤ incoming

private theorem data_fits (room : Room w c incoming starts) (i : Fin c) (k : Fin (∑ r,w r)) :
    let b := (finSigmaFinEquiv (n := w)).symm k
    source w c starts b.1 + i.val*w b.1 + b.2.val < work w c + incoming := by
  intro b
  have h := (finProdFinEquiv (i,b.2)).isLt
  have hi : i.val*w b.1+b.2.val < c*w b.1 := by simpa [Nat.mul_comm,Nat.add_comm] using h
  have hr := room b.1
  unfold source
  omega

private theorem data_congr (room : Room w c incoming starts) {a b : ℕ → Bool}
    (h : ∀ k < work w c + incoming, a k = b k) :
    PaidBinding.data w c (source w c starts) a = PaidBinding.data w c (source w c starts) b := by
  funext i k
  exact h _ (data_fits w c incoming starts room i k)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "f₀" => tableFactor e position a v
local notation3 "source₀" => source ws c starts
local notation3 "born₀" => born ws c incoming starts f₀
local notation3 "dir₀" => PaidBinding.fragment ws c 0 0 source₀ [[f₀]]

/-- On an arbitrary bit bank, the paid site succeeds precisely when its whole
work block is canonical. Each successful copy observes its actual paid-entry address. -/
theorem observe (bank : ℕ → Bool) :
    (born₀).observe bank = if ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t then
      some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ bank i)))) else none := by
  have hrows : (born₀).rows = (dir₀).records := by simp [Site.rows,born]
  have iff' : (∀ r ∈ (born₀).rows, r.Valid (born₀).boxes bank) ↔
      ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t := by
    rw [hrows]
    simpa only [work,born,PaidBinding.fragment,List.length_cons,List.length_nil,zero_lt_one,true_and,Nat.zero_add] using
      PaidBinding.valid_iff ws c 0 0 source₀ [[f₀]] bank
  unfold Site.observe
  by_cases h : ∀ t < work ws c, bank t = PaidBinding.canonical ws c source₀ bank t
  · have hv := iff'.2 h
    rw [ite_eq_left hv,ite_eq_left h,directory]
    exact PaidBinding.observations c 0 0 e position a v source₀ [[f₀]] bank (by rfl) (hrows ▸ hv)
  · rw [ite_eq_right (mt iff'.1 h),ite_eq_right h]

/-- Every recorded entry and validity test of a newly born paid site depends only
on its complete finite bank. This is the locality invariant needed for inheritance. -/
theorem local_born (room : Room ws c incoming starts) : (born₀).Local := by
  intro b₁ b₂ h
  have hd := data_congr ws c incoming starts room h
  have hc : PaidBinding.canonical ws c source₀ b₁ = PaidBinding.canonical ws c source₀ b₂ := by
    unfold PaidBinding.canonical
    rw [hd]
  have ht : (∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k) ↔
      ∀ k < work ws c, b₂ k = PaidBinding.canonical ws c source₀ b₂ k := by
    rw [hc]
    apply forall_congr'; intro k
    apply imp_congr_right; intro hk
    rw [h k (hk.trans_le (Nat.le_add_right _ _))]
  rw [observe,observe]
  by_cases hvalid : ∀ k < work ws c, b₁ k = PaidBinding.canonical ws c source₀ b₁ k
  · rw [ite_eq_left hvalid,ite_eq_left (ht.mp hvalid)]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    rw [hd]
  · rw [ite_eq_right hvalid,ite_eq_right (mt ht.mpr hvalid)]

/-- With a fixed incoming vector, all physical source reads are independent of
the current private work guess. -/
theorem data_fixed (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g₁ g₂ : Fin (work ws c) → Bool) :
    PaidBinding.data ws c source₀ (bits g₁ input) = PaidBinding.data ws c source₀ (bits g₂ input) := by
  funext i k
  let b := (finSigmaFinEquiv (n := ws)).symm k
  let off := starts b.1 + i.val*ws b.1 + b.2.val
  have ht : off < incoming := by
    have h := data_fits ws c incoming starts room i k
    change work ws c + starts b.1 + i.val*ws b.1 + b.2.val < work ws c + incoming at h
    dsimp only [off]
    omega
  let l : Fin incoming := ⟨off,ht⟩
  have hpos : work ws c + starts b.1 + i.val*ws b.1 + b.2.val = work ws c + l.val := by
    dsimp only [l,off]
    omega
  change bits g₁ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val) =
    bits g₂ input (work ws c + starts b.1 + i.val*ws b.1 + b.2.val)
  rw [hpos]
  exact (bits_right g₁ input l).trans (bits_right g₂ input l).symm

/-- The unique choice of all intrinsic paid work bits at a fixed input. -/
noncomputable def canonicalWork (input : Fin incoming → Bool) (t : Fin (work ws c)) : Bool :=
  PaidBinding.canonical ws c source₀ (bits (fun _ : Fin (work ws c) => false) input) t.val

/-- At fixed input the actual accepted work is exactly the canonical work vector,
and its entire list is returned before any specialization of an entry. -/
theorem observe_work (room : Room ws c incoming starts) (input : Fin incoming → Bool)
    (g : Fin (work ws c) → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).observe (bits g input) =
      if g = canonicalWork c incoming e a v starts input then
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) else none := by
  intro b
  let workBits := canonicalWork c incoming e a v starts input
  have hd := data_fixed c incoming e a v starts room input g (fun _ => false)
  have hc : PaidBinding.canonical ws c source₀ (bits g input) = PaidBinding.canonical ws c source₀ b := by
    unfold PaidBinding.canonical
    exact congrArg (fun f => Crossing.CellBox.stageBank (copies := c) (inputBank ws f) (c*∑ r,ws r) (src ws c)) hd
  have hcond : (∀ k < work ws c, bits g input k = PaidBinding.canonical ws c source₀ (bits g input) k) ↔
      g = workBits := by
    rw [hc]
    constructor
    · intro h
      funext k
      exact (bits_left g input k).symm.trans (h k.val k.isLt)
    · rintro rfl k hk
      exact bits_left workBits input ⟨k,hk⟩
  rw [observe]
  by_cases hg : g = workBits
  · rw [ite_eq_left (hcond.mpr hg),ite_eq_left hg]
    congr 2
    funext i
    unfold PaidBinding.entryAt
    exact congrArg (fun f => (false,some (position (⟨a,v,(fun u k => f i ((laneOrder (e.net a) v) (.inl ⟨u,k⟩))),
      (fun u k => f i ((laneOrder (e.net a) v) (.inr ⟨u,k⟩)))⟩ : e.Entry)))) hd
  · rw [ite_eq_right (mt hcond.mp hg),ite_eq_right hg]

/-- Summation over the entire fresh work block leaves exactly one observation
sequence with one genuine position per copy, for any additive interpretation. -/
theorem value_born {R : Type*} [AddCommMonoid R] (room : Room ws c incoming starts)
    (weight : List (Bool × Option ℕ) → R) (input : Fin incoming → Bool) :
    let b := bits (fun _ : Fin (work ws c) => false) input
    (born₀).value weight input =
      weight (List.ofFn fun i => (false,some (position (PaidBinding.entryAt c e a v source₀ b i)))) := by
  intro b
  change (∑ g : Fin (work ws c) → Bool, ((born₀).observe (bits g input)).elim 0 weight) = _
  simp_rw [observe_work c incoming e position a v starts room input]
  simp [apply_ite (fun o => Option.elim o 0 weight),b]

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionLive
section
/-! # Correct pointer, width and charge at every real subdivision cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

/-- Every true hop has its prescribed stripe number even when the old row is frozen. -/
theorem live_edgeIndex (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    (row.siteRoutes r h).edge ⟨e,j⟩ =
      edgeIndex s.edges ⌈L/h⌉₊ (row.edge e,j.castLE (Nat.succ_le_succ (Rows.route_interior_le r h e))) := Fin.ext rfl

omit [CommSemiring K] in
include ready in
theorem original_pointer (e : p.layout.Edge) (side : Bool) :
    (Pointer.old side).value x (row.edge e) = (row.site (if side then p.layout.src e else p.layout.dst e)).val := by
  cases side
  · exact (ready.names.addresses (row.edge e) false).trans
      (congrArg (fun v => (row.site v).val) (dst_slot p.layout row.edge dummy e))
  · exact (ready.names.addresses (row.edge e) true).trans
      (congrArg (fun v => (row.site v).val) (src_slot p.layout row.edge dummy e))

include ready in
/-- The static equality-site offsets and dynamic original endpoints reproduce the
source and destination of the actual equality-subdivided network. -/
theorem physical_pointer (fit : (s.subdivide ⌈L/h⌉₊).sites ≤ 2^w) (e : p.layout.Edge)
    (j : Fin ((r.routes h).interior e+1)) (side : Bool) :
    (pointer s.sites ⌈L/h⌉₊ (row.edge e).val j.val (r.active e) side).value x (row.edge e) =
      ((row.siteRoutes r h).site (if side then (r.subdivided h).layout.src ⟨e,j⟩ else (r.subdivided h).layout.dst ⟨e,j⟩)).val := by
  let extra := ⌈L/h⌉₊
  have interior (he : r.active e) : (r.routes h).interior e = extra := by simp [SiteRoutes.routes,he,extra]
  let site := (row.siteRoutes r h).site
  have old (side : Bool) : (Pointer.old side).value x (row.edge e) =
      (site (.inl (if side then p.layout.src e else p.layout.dst e))).val :=
    original_pointer enum p r row dummy ready e side
  have eqsite (i : Fin ((r.routes h).interior e)) :
      (Pointer.equality (s.sites+extra*(row.edge e).val+i.val)).value x (row.edge e) = (site (.inr ⟨e,i⟩)).val := by
    have hv : (site (.inr ⟨e,i⟩)).val = s.sites+extra*(row.edge e).val+i.val := by
      change s.sites+(i.val+extra*(row.edge e).val) = _
      omega
    change _ % 2^w = _
    rw [← hv]
    exact Nat.mod_eq_of_lt ((site (.inr ⟨e,i⟩)).isLt.trans_le fit)
  have srcFirst : (r.subdivided h).layout.src ⟨e,0⟩ = Sum.inl (p.layout.src e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have dstLast : (r.subdivided h).layout.dst ⟨e,Fin.last ((r.routes h).interior e)⟩ = Sum.inl (p.layout.dst e) := by
    simp [SiteRoutes.subdivided,Network.subdivide]
  have srcInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.src ⟨e,i.succ⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  have dstInner (i : Fin ((r.routes h).interior e)) :
      (r.subdivided h).layout.dst ⟨e,i.castSucc⟩ = Sum.inr ⟨e,i⟩ := by simp [SiteRoutes.subdivided,Network.subdivide]
  by_cases he : r.active e
  · cases side with
    | true =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Fin.val_zero]
        exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
      · simp only [pointer,he,ite_true,Fin.val_succ,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (srcInner i).symm)
    | false =>
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_last,interior he,extra]
        exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)
      · have hi : i.val ≠ ⌈L/h⌉₊ := ne_of_lt (i.isLt.trans_eq (interior he))
        simp only [pointer,he,ite_true,Bool.false_eq_true,ite_false,Fin.val_castSucc,hi]
        exact (eqsite i).trans (congrArg (fun v => (site v).val) (dstInner i).symm)
  · have hz : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,he]
    have hj : j.val=0 := by have := j.isLt; omega
    cases side with
    | true =>
      rw [show j = 0 from Fin.ext hj]
      simp only [pointer,he,Fin.val_zero,ite_true]
      exact (old true).trans (congrArg (fun v => (site v).val) srcFirst.symm)
    | false =>
      rw [show j = Fin.last _ from Fin.ext (hj.trans hz.symm)]
      simp only [pointer,he,Fin.val_last,hz,ite_true]
      exact (old false).trans (congrArg (fun v => (site v).val) dstLast.symm)

include ready in
/-- Every real wire survives with its full width, independent of its new subdivision length. -/
theorem live_width (e : p.layout.Edge) (j : Fin ((r.routes h).interior e+1)) :
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    value (fun b => f.eval x ((row.siteRoutes r h).edge ⟨e,j⟩,.inr (.inl b))) = p.layout.width e := by
  intro f
  rw [live_edgeIndex,cableFrame_width,ready.active]
  have hd : j.val=0 ∨ r.active e=true := by
    by_cases he : r.active e
    · exact Or.inr he
    · have hj := j.isLt
      simp [SiteRoutes.routes,he] at hj
      exact Or.inl (congrArg Fin.val hj)
  simp only [Fin.val_castLE,ite_eq_left hd]
  exact (ready.names.widths (row.edge e)).trans (width_slot p.layout row.edge dummy e)

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionHoles
section
/-! # Vacant stripe rows of the geometric subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Shortening.PublicEndpoints Crossing Cover Cover.AddressCircuit Epoch Packing.Names
open ParseBatchSort
open scoped Classical

variable {D q d w : ℕ} {P : Type*} {K : Type*} [CommSemiring K] {bits : P → ℕ}
    {I : Type*} [Fintype I] {L h : ℝ} (enum : Fin q ≃ I) (p : Pack D P bits K)
    (r : SiteRoutes p I d L) {s : Shape} (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool} (ready : Ready enum p r row dummy x)

include ready in
/-- A stripe slot is occupied exactly when the original wire exists and the slot
is its first hop or it carries an active site motion. -/
theorem stripe_range (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge ↔
      i ∈ Set.range row.edge ∧ (j.val=0 ∨ x (.inr (.inl i))=true) := by
  constructor
  · rintro ⟨⟨e,t⟩,ht⟩
    have he := (edgeIndex s.edges ⌈L/h⌉₊).injective ((live_edgeIndex p r row e t).symm.trans ht)
    obtain rfl : row.edge e = i := congrArg Prod.fst he
    refine ⟨⟨e,rfl⟩,?_⟩
    rw [ready.active e]
    by_cases ha : r.active e
    · exact Or.inr ha
    · have hv : t.val = j.val := congrArg (fun z => z.2.val) he
      have hi : (r.routes h).interior e = 0 := by simp [SiteRoutes.routes,ha]
      have hlt := t.isLt
      exact Or.inl (by omega)
  · rintro ⟨⟨e,rfl⟩,hj⟩
    rw [ready.active e] at hj
    have fits : j.val < (r.routes h).interior e+1 := by
      rcases hj with hz | ha
      · omega
      · simpa [SiteRoutes.routes,ha] using j.isLt
    let t : Fin ((r.routes h).interior e+1) := ⟨j.val,fits⟩
    exact ⟨⟨e,t⟩,(live_edgeIndex p r row e t).trans (congrArg (edgeIndex _ _) (Prod.ext rfl (Fin.ext rfl)))⟩

noncomputable def publicName (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- A vacant hop refers to the old padded cable's source site. The input
and output padded layouts may use different finite naming permutations. -/
noncomputable def stripeDummy (i : Fin ((⌈L/h⌉₊+1)*s.edges)) : (r.subdivided h).layout.Site :=
  .inl ((layout p.layout row.edge dummy).src (rowSlot (((edgeIndex s.edges ⌈L/h⌉₊).symm (publicName _ i)).1)))

private theorem dummy_site (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))))).val =
      (storedSite p.layout row.site row.edge dummy i true).val := by
  have hi : publicName _ (rowSlot (edgeIndex s.edges ⌈L/h⌉₊ (i,j))) = edgeIndex _ _ (i,j) :=
    (publicName _).apply_symm_apply _
  simp only [stripeDummy,hi,Equiv.symm_apply_apply]
  rfl

include ready in
/-- On unused slots both endpoint pointers name the specified dummy site,
and the width and the charge are zero. -/
theorem empty_stripe (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1))
    (vacant : edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∉ Set.range (row.siteRoutes r h).edge) :
    let key := edgeIndex s.edges ⌈L/h⌉₊ (i,j)
    let f := cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊
    (∀ side, value (fun b => f.eval x (key,.inr (.inr (side,b)))) =
      ((row.siteRoutes r h).site (stripeDummy p r row dummy (rowSlot key))).val) ∧
    value (fun b => f.eval x (key,.inr (.inl b))) = 0 ∧ f.eval x (key,.inl false) = false := by
  intro key f
  have miss := mt (stripe_range enum p r row dummy ready i j).mpr vacant
  have inactive : x (.inr (.inl i)) = false := by
    by_cases hi : i ∈ Set.range row.edge
    · exact Bool.eq_false_iff.mpr (fun h => miss ⟨hi,Or.inr h⟩)
    · exact ready.hole _ hi
  have zeroMiss : j.val=0 → i ∉ Set.range row.edge := fun hz hi => miss ⟨hi,Or.inl hz⟩
  constructor
  · intro side
    rw [cableFrame_pointer,inactive,dummy_site]
    by_cases hz : j.val=0
    · have unused := unused_row p.layout row.edge dummy i (zeroMiss hz)
      simp only [pointer,Bool.false_eq_true,ite_false,hz,ite_true,Pointer.value]
      rw [ready.names.addresses i side]
      cases side with
      | true => rfl
      | false => exact congrArg (fun a => (row.site a).val) (unused.2.1.trans unused.1.symm)
    · simpa [pointer,hz,Pointer.value] using ready.names.addresses i true
  · constructor
    · rw [cableFrame_width,inactive]
      by_cases hz : j.val=0
      · simpa [hz] using (ready.names.widths i).trans (unused_row p.layout row.edge dummy i (zeroMiss hz)).2.2
      · simp [hz]
    · exact (cableFrame_charge x i j).trans inactive

include ready in
/-- The Boolean occupancy flag identifies the exact range of the subdivision row embedding. -/
theorem stripe_present (i : Fin s.edges) (j : Fin (⌈L/h⌉₊+1)) :
    (cableFrame (allowedMoves I L) q (d+1) s.sites s.edges w ⌈L/h⌉₊).eval x
        (edgeIndex s.edges ⌈L/h⌉₊ (i,j),.inl true) = true ↔
      edgeIndex s.edges ⌈L/h⌉₊ (i,j) ∈ Set.range (row.siteRoutes r h).edge := by
  rw [cableFrame_present,stripe_range enum p r row dummy ready]
  by_cases hj : j.val=0
  · simpa [hj] using ready.present i
  · simp only [hj,ite_false,false_or]
    exact ⟨fun ha => ⟨by by_contra hn; simp [ready.hole i hn] at ha,ha⟩,And.right⟩

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedHistorySubdivisionSiteInput
section
/-! # The input of each geodesic subdivision site in the sparse rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major numbering of the old sites and the reserved equality sites. -/
def siteIndex (V E extra : ℕ) : Fin V ⊕ (Fin E × Fin extra) ≃ Fin (V+extra*E) :=
  ((Equiv.refl (Fin V)).sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm E extra)))).trans finSumFinEquiv

/-- Input pins after the single endpoint lookup has been shared. -/
abbrev Joined (Move : Type*) (q l V E w : ℕ) :=
  Pins Move q l V E w ⊕ ((Fin E × Bool) × ProductSlots q l)

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

/-- Select the source origin and the fixed hop slot from a row's finite move
field. Retained vertices use the origin template and their own site address. -/
noncomputable def originBit (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Option (Hop I L h) ⊕ ProductSlots q (d+1) → Expr (Joined (allowedMoves I L) q (d+1) V E w) :=
  match site with
  | .inl v => Sum.elim (fun t => .const (decide (t=none))) (fun j => .input (.inl (.inr (.inr (.inl (v,j))))))
  | .inr (e,j) => Sum.elim (fun t => match t with
      | none => .const false
      | some (m,i) => if i.val=j.val then .input (.inl (.inl (e,.inr m))) else .const false)
    (fun bit => .input (.inr ((e,true),bit)))

/-- Public input selection for one reserved row of the next site's catalog table. -/
noncomputable def originFrame (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Frame (Joined (allowedMoves I L) q (d+1) V E w) (Option (Hop I L h) ⊕ ProductSlots q (d+1)) :=
  (Frame.initial id).step (originBit site)

theorem originFrame_size (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    (originFrame (I := I) (q := q) (d := d) (w := w) site).size ≤
      Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) := by
  apply (Frame.step_size_le _ _ 1 ?_).trans (by simp)
  intro i
  rcases site with v | ⟨e,j⟩ <;> cases i with
  | inr i => rfl
  | inl t =>
    cases t with
    | none => rfl
    | some z =>
      cases z with
      | mk m i =>
        simp only [originBit,Sum.elim_inl]
        first | rfl | split <;> rfl

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

/-- Every retained site reads its own original integral tile, even if its name has holes before it. -/
theorem originFrame_old (v : p.layout.Site) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    (originFrame (h := h) (.inl (row.site v))).eval z = Sum.elim (fun t => @decide (t=none) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))) := by
  intro z
  funext j
  cases j with
  | inl j => simp [originFrame,originBit,Expr.eval]
  | inr j => simpa [originFrame,originBit,Expr.eval,z,endpoints] using ready.origins v j

/-- An inserted equality site reads the precise preceding hop and the common source origin
of that physical wire. No representative or deck rank is searched for. -/
theorem originFrame_inner {e : p.layout.Edge} (he : r.active e) (j : Fin ⌈L/h⌉₊) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    let t : Hop I L h := (r.step e he,⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (originFrame (.inr (row.edge e,j))).eval z = Sum.elim (fun u => @decide (u=some t) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin (p.layout.src e) (enum i) : Deck (d+1)))) := by
  intro z t
  funext u
  cases u with
  | inr bit =>
    simpa [originFrame,originBit,Expr.eval,z] using endpoints_origin enum p r row dummy ready fit e true bit
  | inl v =>
    cases v with
    | none => simp [originFrame,originBit,Expr.eval]
    | some v =>
      rcases v with ⟨m,i⟩
      by_cases hi : i.val=j.val
      · have hj : i=t.2 := Fin.ext hi
        simpa [originFrame,originBit,Expr.eval,hi,z,endpoints,t,hj] using ready.move e he m
      · have hj : i≠t.2 := fun eq => hi (congrArg Fin.val eq)
        simp [originFrame,originBit,Expr.eval,hi,t,Prod.ext_iff,hj]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedLayerActive
section


/-! # Exact enable and owner bits of inherited sparse rows

The physical flags exclude unoccupied edges and ports. A present loop uses only its
source column. For every retained site the remaining columns with its pointer key
are exactly its incident cable bands and attached external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor

variable {x : σ → Bool}

/-- Boolean predicate applied to the actual enable wire and owner word of a rectangular slot. -/
noncomputable def selectedAt (key : ℕ) (r : Row old D np) : Bool :=
  (src).eval x (r,.inl ()) && decide (value (fun j => (src).eval x (r,.inr (.inl j))) = key)

private theorem owner (r : Row old D np) :
    value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (endpoint r)) := by
  simp only [inputs,Frame.subst_eval,source_owner,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem edge_live (i : Fin old) (b : Band D) (side : Bool) :
    (src).eval x (.inl ((i,b),side),.inl ()) = true ↔ x (occupied i) = true ∧
      (side = true ∨ value (x ∘ oldF.ptr (.inl (.inl i))) ≠ value (x ∘ oldF.ptr (.inl (.inr i)))) := by
  simp only [inputs,Frame.subst_eval,source_live,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem port_live (i : Fin np) : (src).eval x (.inr i,.inl ()) = portUsed i := by
  simp only [inputs,Frame.subst_eval,source_port_live,tableFields]

variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (data : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

omit [Fintype P] in
include data used ports in
/-- A physical source is enabled for a retained site exactly when it is one of that
site's canonical names. The criterion handles all inactive holes and both ends of loops. -/
theorem selectedAt_iff (v : p.layout.Site) (r : Row old D np) :
    selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val r = true ↔
      ∃ a, name p oldID portID v a = r := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq,owner]
  have eqSite (a b : p.layout.Site) :
      (oldF.sites (siteID a)).val = (oldF.sites (siteID b)).val ↔ a=b := by
    simp only [Fin.val_inj,oldF.sites.injective.eq_iff,siteID.injective.eq_iff]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · rw [edge_live]
    constructor
    · rintro ⟨⟨alive,nonloop⟩,key⟩
      obtain ⟨z,rfl⟩ := (used _).mp alive
      rw [data.src,data.dst] at nonloop
      cases side
      · have hd := (eqSite _ _).mp ((data.dst z).symm.trans key)
        have hs : p.layout.src z ≠ v := by
          intro h; rcases nonloop with bad | diff
          · cases bad
          · exact diff ((eqSite _ _).mpr (h.trans hd.symm))
        refine ⟨.inl (⟨z,.inr hd⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_false hs]
      · have hs := (eqSite _ _).mp ((data.src z).symm.trans key)
        refine ⟨.inl (⟨z,.inl hs⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_true hs]
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · change Sum.inl ((oldID z.val,b'),decide (p.layout.src z.val = v)) = Sum.inl ((i,b),side) at eqn
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Sum.inl.inj eqn)
        have alive := (used _).mpr ⟨z.val,rfl⟩
        by_cases hs : p.layout.src z.val = v
        · exact ⟨⟨alive,.inl (decide_eq_true hs)⟩,by simpa [endpoint,edgeEnd,hs] using data.src z.val⟩
        · have hd := z.property.resolve_left hs
          have hn : value (x ∘ oldF.ptr (.inl (.inl (oldID z.val)))) ≠
              value (x ∘ oldF.ptr (.inl (.inr (oldID z.val)))) := by
            rw [data.src,data.dst]; exact fun h => hs (((eqSite _ _).mp h).trans hd)
          exact ⟨⟨alive,.inr hn⟩,by simpa [endpoint,edgeEnd,hs,hd] using data.dst z.val⟩
      · cases eqn
  · rw [port_live]
    constructor
    · rintro ⟨alive,key⟩
      obtain ⟨a,rfl⟩ := (ports _).mp alive
      have h := (eqSite _ _).mp ((data.attach a).symm.trans key)
      exact ⟨.inr ⟨a,h⟩,rfl⟩
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · cases eqn
      · change Sum.inr (portID u.val) = Sum.inr i at eqn
        obtain rfl := Sum.inr.inj eqn
        exact ⟨(ports _).mpr ⟨u.val,rfl⟩,by simpa [endpoint,u.property] using data.attach u.val⟩

include data used ports in
/-- Stable filtering of the actual circuit's flags and pointer keys returns the exact
local ordered rectangle names, with each eligible slot once. -/
theorem selectedAt_names (v : p.layout.Site) :
    let keep := selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p oldID portID v (index p oldID portID v i)) :=
  filtered_names p oldID portID v _ (selectedAt_iff e oldF newF cut work extent occupied portUsed successor
    p siteID oldID portID data used ports v)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedLayerEndpoints
section


/-! # Physical endpoint chosen for each inherited interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D m old np seeds : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (oldID : p.layout.Edge ↪ Fin old) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed

/-- Occupancy of the source hook candidate distinguishes selected and retained old bands. -/
theorem candidate_zero (z : p.layout.Edge) (b : Band D) :
    bandCandidate e seeds 0 (oldID z) b ∈ Set.range nextID ↔
      (z,b) ∈ (partition p.layout bin perm m).selected := by
  change bandCandidate e seeds 0 (oldID z) b ∈ Set.range (edgeRows e p bin perm oldID seed) ↔ _
  rw [bandCandidate_mem_iff e p bin perm oldID seed]
  constructor
  · rintro ⟨u,hu,ht⟩
    obtain rfl := oldID.injective hu
    exact ht.mpr (by decide)
  · intro h
    exact ⟨z,rfl,iff_of_true h (by decide)⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dynamic hook mux selects the canonical endpoint of the actual sewn cable,
also at source-first self-loops and retained destination ends. -/
theorem chosen_end (v : p.layout.Site) (z : Incident p.layout v) (b : Band D) :
    let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    (if (z.val,b) ∈ (partition p.layout bin perm m).selected then
      edgeEnd (n := np) (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
    else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side) =
      edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) := by
  intro side new
  by_cases h : (z.val,b) ∈ (partition p.layout bin perm m).selected
  · let c : ↥((partition p.layout bin perm m).selected) := ⟨(z.val,b),h⟩
    by_cases hs : p.layout.src z.val = v
    · have hz : new.val = .inl (.inl c) := by simp only [new,oldBandWire,cut,h,hs,dite_true]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl hs
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = true from decide_eq_true hs]
      change edgeEnd (n := np) (bandCandidate e seeds 0 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inl c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).1.symm
    · have hz : new.val = .inl (.inr c) := by simp only [new,oldBandWire,cut,h,hs,dite_true,dite_false]; rfl
      have ends : (G).src new.val = .inl v := by rw [hz]; exact congrArg Sum.inl (z.property.resolve_left hs)
      rw [ite_eq_left h,decide_eq_true ends,hz]
      rw [show side = false from decide_eq_false hs]
      change edgeEnd (n := np) (bandCandidate e seeds 1 (oldID c.val.1) c.val.2) true =
        edgeEnd ((edgeRows e p bin perm oldID seed) (.inl (.inr c))) true
      exact congrArg (fun n => edgeEnd (n := np) n true)
        (hook_candidate e p bin perm oldID seed c).2.symm
  · let c : {u : (SeedIntervals.layout p.layout bin perm m).Edge // u ∉ (partition p.layout bin perm m).selected} :=
      ⟨(z.val,b),h⟩
    have hz : new.val = .inr (.inl c) := by simp only [new,oldBandWire,cut,h,dite_false]; rfl
    have ends : (G).src new.val = .inl (p.layout.src z.val) := by rw [hz]; rfl
    have sideEq : decide ((G).src new.val = .inl v) = side := by
      rw [ends]
      simp [side]
      exact ⟨Sum.inl.inj,congrArg Sum.inl⟩
    rw [ite_eq_right h,sideEq,hz]
    change edgeEnd (n := np) (bandCandidate e seeds 2 (oldID c.val.1) c.val.2) side =
      edgeEnd ((edgeRows e p bin perm oldID seed) (.inr (.inl c))) side
    exact congrArg (fun n => edgeEnd (n := np) n side) (retained_candidate e p bin perm oldID seed c).symm

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedLayerCuts
section


/-! # Genuine source of the old interval lengths and starts

The physical cut pass runs on the old sparse names and uses their dense order.
Its start and span columns are exactly those of the saved presentation consumed
by the subsequent combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals CutCircuit DirectoryCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M m : ℕ} [NeZero D] {K P : Type*} {A : Type} {bits : P → ℕ} (pack : Pack D P bits K)
variable (slot : pack.layout.Edge ↪ Fin M) (bin : pack.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A)

/-- Renaming a bin changes neither the clipped start, the span, nor the selected ordinal. -/
theorem live_prior (sourceName name : A → ℕ) (z : pack.layout.Edge) (b : Band D) (r : CutCircuit.Result) :
    r.read (liveDescriptor pack.layout slot bin perm m sourceName z b) =
    r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name
      (Names.denseSlot pack.layout slot z) b) := by
  have label : denseBin pack.layout slot bin (Names.denseSlot pack.layout slot z) = bin z := by simp [denseBin]
  cases hz : bin z with
  | none =>
    rw [live_frozen _ _ _ _ _ _ z hz b]
    unfold priorDescriptor
    split
    · rfl
    · rename_i a h
      cases h.symm.trans (label.trans hz)
  | some a =>
    rw [live_charged _ _ _ _ _ _ z a hz b]
    unfold priorDescriptor
    split
    · rename_i h
      cases h.symm.trans (label.trans hz)
    · rename_i c h
      obtain rfl := Option.some.inj (h.symm.trans (label.trans hz))
      cases r <;> rfl

/-- The clipped public operand frame for all dense-save sites is fixed before the
old layout, private tables, placement and branch are supplied. -/
theorem exists_priorFrame (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w)+1+M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {K P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (slot : pack.layout.Edge ↪ Fin M)
          (bin : pack.layout.Edge → Option A) (name : A → ℕ) (x : σ → Bool),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) → (∀ z, value (x ∘ p.width (slot z)) = pack.layout.width z) →
          ∀ z b r, value (fun j => f.eval x ((denseRows pack.layout slot z,b),r,j)) =
            r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name z b) := by
  obtain ⟨C,E,frames⟩ := live_cut_frames D m hm
  refine ⟨C,E,?_⟩
  intro M k w A σ _ _ p code perm
  obtain ⟨f,hf,he⟩ := frames M k w p code perm
  refine ⟨f,hf,?_⟩
  intro K P bits pack slot bin name x rep cap widths z b r
  obtain ⟨u,rfl⟩ := (Names.denseSlot pack.layout slot).surjective z
  have h := (he pack.layout bin slot x rep cap widths u b r).trans
    (live_prior (m := m) pack slot bin perm (fun a => (code a).val) name u b r)
  simpa [denseRows] using h

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedLayerPhysical
section


/-! # Reading a retained site's actual clipped command from the two public directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextSite" => siteRows e p siteID seed
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor
local notation3 "F" => tableFields e oldF occupied portUsed successor
variable {x : σ → Bool} (oldData : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (newData : Views.EndpointData (output e p bin perm positive first q).layout newF
  (siteRows e p siteID seed) (outputRows e p bin perm positive first q oldID seed) portID x)
variable (oldFits : ∀ v, incoming p.layout v < 2^w) (newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w)
variable (states : p.layout.Site → Site)
variable (workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
variable (extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
variable (cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
  a.read (priorDescriptor (m := m) p bin perm binName z b))
variable (success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed))

local notation3 "st" => (table e oldF newF cut work extent).eval x

omit [NeZero D] [Field K] [Fintype P] [Fintype σ] in
include oldData in
/-- The source-first name of a real local interval points to its actual owner. -/
theorem named_pointer (v : p.layout.Site) (r : LayerRow p v) :
    value (x ∘ oldF.ptr (endpoint (name p oldID portID v r))) = (oldF.sites (siteID v)).val := by
  rcases r with ⟨z,b⟩ | u
  · change value (x ∘ oldF.ptr (edgeEnd (oldID z.val) (decide (p.layout.src z.val = v)))) = _
    by_cases h : p.layout.src z.val = v
    · simpa [edgeEnd,h] using oldData.src z.val
    · have hd := z.property.resolve_left h
      simpa [edgeEnd,h,hd] using oldData.dst z.val
  · change value (x ∘ oldF.ptr (.inr (portID u.val))) = _
    simpa only [u.property] using oldData.attach u.val

/-- Numeric values emitted at a fixed rectangle slot by the assembled sparse reader. -/
noncomputable def readArgs (r : Row old D np) (a : Arg) := value (fun j => (src).eval x (r,.inr (.inr (a,j))))

omit [NeZero D] in
private theorem readArgs_eq (r : Row old D np) (a : Arg) :
    readArgs e oldF newF cut work extent occupied portUsed successor (x := x) r a = argValue e F st r a := by
  simp only [readArgs,inputs,Frame.subst_eval,source_value]

local notation3 "args" => readArgs e oldF newF cut work extent occupied portUsed successor (x := x)
local notation3 "sl" => layerSlice e p bin perm binName positive first q

omit [NeZero D] [Fintype P] in
include oldData workRead extentRead in
private theorem site_prefixes (v : p.layout.Site) (r : LayerRow p v) :
    args (name p oldID portID v r) .work = (states v).work ∧
    args (name p oldID portID v r) .extent = (states v).size := by
  let u := endpoint (name p oldID portID v r)
  have hu := named_pointer oldF p siteID oldID portID oldData v r
  have hw := prefix_value oldF work x (siteID v) u hu
  have ht := prefix_value oldF extent x (siteID v) u hu
  simp only [readArgs_eq,argValue,tableFields,Function.comp_def,table,Frame.withInput_eval_inr,parallelFrame_eval_inr,
    parallelFrame_eval_inl]
  exact ⟨hw.trans (workRead v),ht.trans (extentRead v)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
include oldData newData oldFits newFits cuts success in
private theorem slice_args (v : p.layout.Site) (r : LayerRow p v) :
    let nr := name p oldID portID v r
    let slice := sl v oldID nextID portID r
    args nr .oldBase + args nr .clip = slice.oldStart ∧
      args nr .newBase = slice.newStart ∧ args nr .width = slice.width := by
  intro nr slice
  rcases r with ⟨z,b⟩ | u
  · let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    let desc := priorDescriptor (m := m) p bin perm binName z.val b
    let sel := (z.val,b) ∈ (partition p.layout bin perm m).selected
    have hs : x (successor (bandCandidate e seeds 0 (oldID z.val) b)) = true ↔ sel :=
      (success _).trans (candidate_zero e p bin perm positive first q oldID seed z.val b)
    let address : End (edgeCapacity e old seeds) np :=
      if sel then edgeEnd (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
      else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side
    have addr : address = edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) :=
      chosen_end e p bin perm positive first q oldID seed v z b
    have hn : value (fun j => (Views.frame newF).eval x (.inl address,j)) = wireStart G nextID portID (.inl v) new := by
      rw [addr]
      exact Views.incident_value G newF nextSite nextID portID newData newFits (.inl v) new
    have ho := Views.incident_value p.layout oldF siteID oldID portID oldData oldFits v z
    have hc : value (fun j => cut.eval x ((oldID z.val,b),.start,j)) = desc.localStart := cuts z.val b .start
    have hw : value (fun j => cut.eval x ((oldID z.val,b),.span,j)) = desc.span := cuts z.val b .span
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inl,hs]
    refine ⟨congrArg₂ (· + ·) ho hc,?_,hw⟩
    by_cases hsel : sel <;> simpa only [address,hsel,ite_true,ite_false,side,new] using hn
  · have ho := Views.attached_value p.layout oldF siteID oldID portID oldData oldFits v u
    have hn := Views.attached_value G newF nextSite nextID portID newData newFits (.inl v)
      (portOfOld e p bin perm positive first q v u)
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inr,Nat.add_zero]
    exact ⟨ho,hn,oldData.port u.val⟩

include oldData newData oldFits newFits workRead extentRead cuts success in
/-- The emitted command is precisely the site's genuine retained clipped record, in
its immutable local coordinates. -/
theorem input_command (v : p.layout.Site) (r : LayerRow p v) :
    command (args (name p oldID portID v r)) =
    (sl v oldID nextID portID r).record (states v) := by
  have hh := site_prefixes e oldF newF cut work extent occupied portUsed successor p siteID oldID portID oldData states
    workRead extentRead v r
  have hv := slice_args e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
    siteID oldID portID seed oldData newData oldFits newFits cuts success v r
  dsimp only at hv
  simp only [command,Slice.record,hh.1,hh.2,hv.1,hv.2.1,hv.2.2]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
section


/-! # Scalar capacities of retained site banks

The private payload and the current incoming words at a site occupy separate
parts of its expanded record count. After sewing, that payload includes the
previous incoming words as well as the previous private bank. The resulting
regional bound covers the full address range of a retained interval tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Epoch


variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A region containing a site counts at least its mandatory box descriptor. -/
theorem one_le_region (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) : 1 ≤ localRecords N ex prior payload test :=
  (one_le_siteRecords N ex prior payload v).trans
    (localRecords_mono N ex prior payload (fun _ h => h ▸ hv))

/-- Expanded regional records pay for the private payload and the distinct incoming words together. -/
theorem payload_incoming_le (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) :
    payload v + Inherited.incoming N v ≤ localRecords N true prior payload test := by
  let zero := fun _ : N.Site => 0
  have wires : Inherited.incoming N v ≤ localRecords N true zero zero (fun u => u = v) :=
    CellAddresses.wireCapacity_le N id v zero zero
  have boxes := exchange_site_records N true zero zero prior payload v
  change localRecords N true prior payload (fun u => u = v) + 1 =
    localRecords N true zero zero (fun u => u = v) + (prior v + (1 + payload v)) at boxes
  apply le_trans _ (localRecords_mono N true prior payload (s := fun u => u = v) (fun _ h => h ▸ hv))
  omega

end Packing.InheritedBank

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev layoutForPackedBankInheritedScalarCapacity := (output e p bin perm positive first q).layout

/-- The scalar extent used by a retained tie fits in any tested region containing its old site. -/
theorem retained_extent_le (old : p.layout.Site) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout old) (hwork : s.work ≤ payload old)
    (test : (layoutForPackedBankInheritedScalarCapacity e p bin perm positive first q).Site → Prop) (hmem : test (.inl old)) :
    max 1 (s.size + incoming (layoutForPackedBankInheritedScalarCapacity e p bin perm positive first q) (.inl old)) ≤
      localRecords (layoutForPackedBankInheritedScalarCapacity e p bin perm positive first q) true (nextPrior e p bin perm positive first q prior)
        (nextPayload e p bin perm positive first q payload) test := by
  let L := layoutForPackedBankInheritedScalarCapacity e p bin perm positive first q
  let hist := nextPrior e p bin perm positive first q prior
  let pay := nextPayload e p bin perm positive first q payload
  apply max_le (one_le_region L true hist pay (.inl old) test hmem)
  apply le_trans _ (payload_incoming_le L hist pay (.inl old) test hmem)
  apply Nat.add_le_add_right
  rw [Site.size, hin, incoming_eq_widths p.layout old]
  exact Nat.add_le_add_right hwork _

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedInheritedRoundValue
section


/-! # Persistent inherited tables at an actual combining round

For the concrete list of clipped bands, hook rows and external-port rows,
the retained private program contracts to the old site's entry of the sewn
pack on every possible local input. Its local extent and representation
invariant can therefore be reused at the next round.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site)

local notation3 "G₀" => (output e p bin perm positive first q).layout
variable (oldID : p.layout.Edge ↪ Fin old) (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)
    (portID : P ↪ Fin np)
local notation3 "cuts₀" => layerCuts e p bin perm name positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID

/-- The old-site state installed in this concrete successor branch. -/
noncomputable def retained (s : Site) : Site := s.retain (incoming G₀ (.inl v)) cuts₀

variable (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local)
    (weight : List (Bool × Option ℕ) → K) (models : s.Models p.layout oldID portID v hs weight p.table)

include hs loc in
/-- Every observable choice in the retained state depends only on the enlarged site bank. -/
theorem retained_local : (retained e p bin perm name positive first q v oldID nextID portID s).Local :=
  s.local_retain loc cuts₀ (read₀ ∘ Fin.cast hs)
    ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)

include loc models in
/-- The value of the retained program, with its physical successor inputs, is the
exact local factor of the field-valued sewn pack. All old private work is summed. -/
theorem retained_read (y : (G₀).Assignment) (x : Ports bits) :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.value weight (successorInput e p bin perm positive first q v nextID portID y x) =
      (G₀).read (output e p bin perm positive first q).table y x (.inl v) := by
  exact value_retain_read e p bin perm positive first q v oldID portID s hs loc weight models
    cuts₀ (read₀ ∘ Fin.cast hs) ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs)
    _ y x (fun k => congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k))

noncomputable def extendWires {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ z : Incident N v, Fin (N.width z.val) → Bool) :
    N.Assignment := fun z k => if h : N.src z = v ∨ N.dst z = v then words ⟨z,h⟩ k else false

noncomputable def extendPorts {D : ℕ} {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (words : ∀ u : Attached N v, Fin (bits u.val) → Bool) :
    Ports bits := fun u k => if h : N.attach u = v then words ⟨u,h⟩ k else false

include loc models in
/-- The physically constructed successor program realizes the new table on every
local input, including all choices of loop words and zero-width rows. -/
theorem retained_models :
    let state := retained e p bin perm name positive first q v oldID nextID portID s
    state.Models G₀ nextID portID (.inl v) rfl weight (output e p bin perm positive first q).table := by
  intro state z x
  let v' : (G₀).Site := .inl v
  let y := extendWires G₀ v' z
  let ports := extendPorts G₀ v' x
  have hz : (fun u : Incident G₀ v' => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ v' => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have hr := retained_read e p bin perm name positive first q v oldID nextID portID s hs loc weight models y ports
  change state.value weight (inputWords G₀ nextID portID v' (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table v' (fun u => y u.val) (fun u => ports u.val) at hr
  rw [hz,hx] at hr
  exact hr

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankInheritedScalarBounds
section


/-! # Scalar word bounds for retained interval records

The base of an empty clipped interval may equal the bank extent. Inclusive
endpoint bounds control that stored base as well as the other eight scalar
fields. Retaining a layer takes the maximum of the old bound and the new
extent. Final placement adds the cell's bit or box prefix once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical


/-- Upper bound on each actual frozen scalar word, before final placement. -/
def Site.ScalarBound (s : Site) (U : ℕ) : Prop := ∀ a ∈ s.markedWords, a.2 ≤ U

/-- Erasing relocation tags gives the canonical unplaced packet words of the same row. -/
theorem marked_values (r : Record) : (marked r).map Prod.snd = Packet.record r := by
  have port (p : Port) : p.shift 0 = p := by cases p; simp [Port.shift]
  have route (t : Route) : t.shift 0 = t := by cases t; simp [Route.shift,port]
  have original : (r.shift 0).rebaseBox 0 = r := by
    cases r <;> simp [Record.shift,Record.rebaseBox,port,route]
  have tag (a : Kind × ℕ) : a.1.move 0 0 a.2 = a.2 := by rcases a with ⟨k,n⟩; cases k <;> simp [Kind.move]
  simpa only [tag,original] using marked_move 0 0 r

/-- Raw bounds on all birth records give a bound on their frozen words, including the ABI tags. -/
theorem Site.scalarBound_of_recordFields (s : Site) {U : ℕ} (h : ∀ r ∈ s.rows, Packet.RecordFields r U) :
    s.ScalarBound (max 3 U) := by
  intro a ha
  obtain ⟨r,hr,hw⟩ := List.mem_flatMap.mp ha
  apply OAI.Computability.BorderVNP.CellSparse.Packet.record_fields r (h r hr)
  rw [← marked_values]
  exact List.mem_map.mpr ⟨a,hw,rfl⟩

/-- Both absolute starts and the width fit the new site extent, including an empty interval. -/
theorem Slice.bases_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    s.work+p.oldStart ≤ s.size+n ∧ s.size+p.newStart ≤ s.size+n ∧ p.width ≤ s.size+n := by
  unfold Site.size
  omega

/-- Each of the nine marked command fields fits the successor extent or the unit tag. -/
theorem Slice.marked_le (p : Slice) (s : Site) {n : ℕ}
    (h₁ : p.oldStart+p.width ≤ s.incoming) (h₂ : p.newStart+p.width ≤ n) :
    ∀ a ∈ marked (p.record s), a.2 ≤ max 1 (s.size+n) := by
  intro a ha
  have hb := p.bases_le s h₁ h₂
  change a ∈ [(Kind.plain,1),(.plain,1),(.plain,p.width),(.bitAddress,s.work+p.oldStart),
    (.plain,0),(.plain,1),(.bitAddress,s.size+p.newStart),(.plain,0),(.plain,1)] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- The new history preserves the old scalar bound and adds fields bounded by the
actual successor extent. The maximum introduces no multiplicative factor per retention. -/
theorem Site.scalarBound_retain (s : Site) {U n : ℕ} (old : s.ScalarBound U) {cuts : List Slice}
    (h₁ : ∀ p ∈ cuts, p.oldStart+p.width ≤ s.incoming) (h₂ : ∀ p ∈ cuts, p.newStart+p.width ≤ n) :
    (s.retain n cuts).ScalarBound (max U (max 1 (s.size+n))) := by
  intro a ha
  rw [s.markedWords_retain,List.mem_append] at ha
  rcases ha with ho | hn
  · exact (old a ho).trans (le_max_left ..)
  · obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp hn
    exact (p.marked_le s (h₁ p hp) (h₂ p hp) a ha).trans (le_max_right ..)

/-- Final placement adds at most one prefix to a marked scalar. -/
theorem Kind.move_le (tag : Kind) (off base u : ℕ) : tag.move off base u ≤ max off base+u := by
  cases tag <;> simp only [Kind.move] <;> omega

/-- Raw scalar values of all final records, with their real bit and box offsets. -/
theorem Site.placed_scalar_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ (s.placedRows off base).flatMap Packet.record, a ≤ max off base+U := by
  intro a ha
  rw [← s.markedWords_move] at ha
  obtain ⟨⟨tag,n⟩,hn,rfl⟩ := List.mem_map.mp ha
  exact (tag.move_le off base n).trans (Nat.add_le_add_left (h _ hn) _)

/-- Every final sparse row meets the physical packet decoder's field bound. -/
theorem Site.placed_recordFields (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ)
    (r : Record) (hr : r ∈ s.placedRows off base) : Packet.RecordFields r (max off base+U) :=
  BankCharges.recordFields_of_words r _ fun a ha => s.placed_scalar_le h off base a (List.mem_flatMap.mpr ⟨r,hr,ha⟩)

/-- The site packet's row-count prefix also fits, together with the final placed fields. -/
theorem Site.placed_packet_le (s : Site) {U : ℕ} (h : s.ScalarBound U) (off base : ℕ) :
    ∀ a ∈ Packet.fieldList Packet.record (s.placedRows off base), a ≤ max s.rows.length (max off base+U) := by
  intro a ha
  change a ∈ (s.placedRows off base).length :: _ at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · simp [Site.placedRows]
  · exact (s.placed_scalar_le h off base a ha).trans (le_max_right ..)

namespace Layer

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (v : p.layout.Site) {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
  (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "outN" => (output e p bin perm positive first q).layout
local notation3 "cutRow" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "inc" => incoming outN (.inl v)

/-- Each selected physical row satisfies the two addition guards required by the
fixed-width emitter, even if the row has zero lanes and starts at the bank end. -/
theorem slice_emit_room (r : LayerRow p v) (s : Site) (hin : s.incoming = incoming p.layout v)
    {w : ℕ} (hroom : max 1 (s.size+inc) < 2^w) :
    1 < 2^w ∧ s.work+(cutRow r).oldStart < 2^w ∧ s.size+(cutRow r).newStart < 2^w := by
  have cover := layer_covers e p bin perm binName positive first q v oldID nextID portID
  have member := (mem_layerCuts e p bin perm binName positive first q v oldID nextID portID).mpr ⟨r,rfl⟩
  have bound := (cutRow r).bases_le s ((cover.oldFit _ member).trans_eq hin.symm) (cover.newFit _ member)
  have hsize : s.size+inc < 2^w := (le_max_right ..).trans_lt hroom
  exact ⟨(le_max_left ..).trans_lt hroom,bound.1.trans_lt hsize,bound.2.1.trans_lt hsize⟩

/-- Exact guard of the arithmetic command once the public operands denote this physical row.
The expanded local record capacity pays for both additions at the selected output site. -/
theorem command_room (r : LayerRow p v) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) {w : ℕ}
    (hroom : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test < 2^w)
    (x : Arg → ℕ) (hrow : command x = (cutRow r).record s) :
    1 < 2^w ∧ x .work+(x .oldBase+x .clip) < 2^w ∧ x .extent+x .newBase < 2^w := by
  have room := (retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv).trans_lt hroom
  have bounds := slice_emit_room e p bin perm binName positive first q v oldID nextID portID r s hin room
  have left : x .work+(x .oldBase+x .clip) = s.work+(cutRow r).oldStart :=
    congrArg (fun z : Record => match z with | .equal _ _ a _ => a.base | _ => 0) hrow
  have right : x .extent+x .newBase = s.size+(cutRow r).newStart :=
    congrArg (fun z : Record => match z with | .equal _ _ _ b => b.base | _ => 0) hrow
  exact ⟨bounds.1,left ▸ bounds.2.1,right ▸ bounds.2.2⟩

/-- All previous scalar words and every newly selected equality fit the maximum of the
previous bound and the actual expanded local record load of the current tested region. -/
theorem retained_scalarBound (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v)) (cuts : List Slice)
    (sorted : cuts.Perm (layerCuts e p bin perm binName positive first q v oldID nextID portID)) :
    (s.retain inc cuts).ScalarBound (max U (localRecords outN true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test)) := by
  have cover := covers_perm sorted (layer_covers e p bin perm binName positive first q v oldID nextID portID)
  have extent := retained_extent_le e p bin perm positive first q v s prior payload hin hwork test hv
  have h := s.scalarBound_retain old (fun c hc => (cover.oldFit c hc).trans_eq hin.symm) cover.newFit
  exact fun a ha => (h a ha).trans (max_le_max_left _ extent)

/-- On the emitted list in public row order, a common cap on old words and the
current tile suffices unchanged. Only the final placement prefix is added. -/
theorem ordered_placed_fields (s : Site) {U : ℕ} (old : s.ScalarBound U) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout v) (hwork : s.work ≤ payload v)
    (test : (outN).Site → Prop) (hv : test (.inl v))
    (cap : localRecords outN true (nextPrior e p bin perm positive first q prior)
      (nextPayload e p bin perm positive first q payload) test ≤ U) (off base : ℕ) :
    let site := s.retain inc (orderedCuts p oldID portID v e bin perm binName positive first q nextID)
    ∀ r ∈ site.placedRows off base, Packet.RecordFields r (max off base+U) := by
  intro site
  have h := retained_scalarBound e p bin perm binName positive first q v oldID nextID portID s old
    prior payload hin hwork test hv _ (ordered_perm p oldID portID v e bin perm binName positive first q nextID)
  have bound : site.ScalarBound U := fun a ha => (h a ha).trans (max_le le_rfl cap)
  exact site.placed_recordFields bound off base

end Layer
end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0004
section


-- SOURCE OAI.Computability.BorderVNP.ShortenCalibratedPhysicalWidth
section
/-!
# Compiled physical sample traces at an externally supplied word width

Predecessor and successor records can share one public word width across
the full epoch. Every width that accommodates the count bank and scores
yields the calibrated physical trace, with explicit gate costs at that width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Crossing Packing PreparedBins PackMotions PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The actual cable histogram and the same selector that realizes the calibrated
constant compose with one tile-volume factor per child. The physical trace
decodes the bits of this composite on each admissible classified input. -/
theorem classifiedTraceAtWidth_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P A p C e : ℕ, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0 < d) (_ : 1 ≤ r) (_ : d+1 = r+2*n) (hk : 0 < k)
      {Data : Type*} [Fintype Data] (sites rows nameWidth H w : ℕ) (home : Fin rows → Fin k)
      (field : FieldBit (↥S) (Cube D) (d+1+2*n) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w →
      ∃ (table : Frame (Classified Data (↥B.types) sites rows nameWidth w) (B.SelectionTables n (d+1) w k))
        (selector : Frame (B.SelectionTables n (d+1) w k) (B.SelectionPins n (d+1) w k)),
        (∀ T, rows ≤ T → w ≤ Nat.clog 2 (T+1) →
          (selector.subst table).size ≤ 1+(rows+k*(vol+1))*A*(Nat.clog 2 (T+vol+2)+1)^p +
            (1+k*(vol*C*(d+1+w+1)^e))) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)),
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          ∀ (slot : (parallelPacks (fun i => (child i).pack)).layout.Edge ↪ Fin rows) (_ : ∀ a, home (slot a) = a.1)
            (x : Classified Data (↥B.types) sites rows nameWidth w → Bool),
            PhysicalReads B (factorEnum D) (by omega) field (fun i => (child i).pack) (fun i => (child i).active)
              (childSites child) L slot x →
            (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
            B.PhysicalTrace child L selector (table.eval x) hk N ∧
              (selector.subst table).eval x = selector.eval (table.eval x) := by
  obtain ⟨A,p,tables⟩ := classifiedTablesAtWidth B (factorEnum D) (candidateEnum D n)
  obtain ⟨P,C,e,hP,make⟩ := compiled
  refine ⟨P,A,p,C,e,hP,?_⟩
  intro d r k hd hr level hk Data instData sites rows nameWidth H w home field vol den hH width
  obtain ⟨table,hs,reads⟩ := tables r (d+1) hr level w k sites rows nameWidth home field
  obtain ⟨selector,ht,run⟩ := make d k w hd hk den
  refine ⟨table,selector,?_,?_⟩
  · intro T hrows hw
    rw [Frame.subst_size]
    exact Nat.add_le_add (hs T hrows hw) ht
  · intro Port bits K child L midpoint slot owner x input cap
    obtain ⟨hz,hcount⟩ := reads (fun i => (child i).pack) (fun i => (child i).active) (childSites child)
      L slot owner x input H hH cap
    exact ⟨run child L midpoint (table.eval x) H hz hcount width,funext (Frame.subst_eval selector table x)⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicPackFrontRead
section
/-! # Reading the calibrated child geometry from its merged public cable records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n d k V E w : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {Data : Type*} [Fintype Data] {Port : Type} {bits : Port → ℕ} {K : Type u}
    (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))

/-- A segment reader applied to the saved parallel layout produces a single
set of labels for the actual positive child cables at the motion domain.
Transporting the level changes neither cable charge nor measured distance. -/
theorem frontChildRead (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V)
    (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    (raw : Raw Data (k*V) (k*E) w w → Bool)
    (ready : SegmentReady S (parallelPacks fun i => (child i).pack).layout (parallelName sites)
      (parallelName rows) (parallelDummy dummy) (fun v => (child v.1).site v.2) field
      (fun a => (child a.1).charged a.2) raw)
    (short : ∀ i a, (child i).charged a = true →
      dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h)
    (reader : Frame (Raw Data (k*V) (k*E) w w) (Classified Data (↥B.types) (k*V) (k*E) w w))
    (recovers : Reconstructs.{_,u} B (factorEnum D) (by omega)
      (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field) reader) :
    ∃ L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child),
      PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
        (fun i => (child i).pack) (fun i => (child i).active) (childSites child) L (parallelName rows) (reader.eval raw) := by
  let level := Nat.add_right_comm d (2*n) 1
  obtain ⟨valid,fieldRead⟩ := ready.fields_atLevel level
  have hdist (i a) (ha : (child i).charged a = true) :
      dist (childSites child i ((child i).pack.layout.src a)) (childSites child i ((child i).pack.layout.dst a)) ≤ 2*h := by
    rw [childSites,childSites,levelCast_dist]
    exact short i a ha
  have out := recovers (fun i => (child i).pack) (childSites child) (fun i v => valid ⟨i,v⟩)
    (fun i => (child i).charged) (parallelName sites) (parallelName rows) (parallelDummy dummy)
    raw ready.names fieldRead ready.charge hdist
  rw [positiveMask_childSites child] at out
  exact out

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedFront
section
/-!
# Selecting one complete geometric pack motion from the predecessor records

Occupied child tables enter separately. The circuit merges their pointers,
classifies the physical rows, evaluates all exact candidate histograms and
decodes the selected forward translations. It retains the merged table and
the classification for the site mover and the cut-directory serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.Frame Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open Hecke PackMotions Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Uniform coefficients for row reconstruction, candidate histograms,
exact selection and the forward quaternion correction. -/
structure FrontCosts where
  /-- Shared per-row reconstruction coefficient. -/
  reader : ℕ
  /-- Degree of the reconstruction depth bound. -/
  readerDegree : ℕ
  /-- Coefficient for the candidate histogram circuits. -/
  histogram : ℕ
  /-- Degree of the histogram word-size bound. -/
  histogramDegree : ℕ
  /-- Coefficient for the complete pack selector. -/
  selector : ℕ
  /-- Degree of the selector depth and word-size bound. -/
  selectorDegree : ℕ
  /-- Coefficient for the pullback-to-forward motion correction. -/
  inverse : ℕ
  /-- Degree of the inverse address calculation. -/
  inverseDegree : ℕ

/-- Gate budget on one node with original and merged tables. The two physical
volumes below count sites/cables in the merged layout and product-cover tiles. -/
def FrontCosts.bound (a : FrontCosts) (k V E w data kinds q l n vol T : ℕ) :=
  let rows := k*E
  let sites := k*V
  let merge := 1+rows*600*(w+1)^2
  let reader := 300*(sites+2*rows+1)*(Nat.clog 2 (sites+2*rows)+w+data+1)^3 +
    (1+rows*(a.reader*(l+2*n+1)^a.readerDegree+2*kinds+3))
  let hist := 1+(rows+k*(vol+1))*a.histogram*(Nat.clog 2 (T+vol+2)+1)^a.histogramDegree
  let select := 1+k*(vol*a.selector*(l+w+1)^a.selectorDegree)
  let inverse := 1+k*(1+q*a.inverse*(l+1)^a.inverseDegree)
  merge+(reader+((hist+select)+inverse))

/-- Wires used to identify the selector's exact finite pre-motion candidate. -/
noncomputable abbrev FrontCandidate (D n : ℕ) :=
  Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n))

private def forwardAt {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : Frame X (Motion M q b k) := level ▸ f

private theorem forwardAt_size {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : (forwardAt level f).size = f.size := by cases level; rfl

private theorem forwardAt_eval {X M : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    {q a b k : ℕ} (enum : Fin q ≃ Cube D) (level : a=b) (f : Frame X (Motion M q a k)) (x : X → Bool)
    (pick : Fin k → M) (shift : Fin k → Cube D → Deck a) (he : f.eval x = motionWires enum pick shift) :
    (forwardAt level f).eval x = motionWires enum pick (fun i j => deckCast level (shift i j)) := by
  cases level
  exact he

/-- The actual saved public rows, common recovered labels, and decoded
geometric sample witnessed by a front-end circuit's outputs. -/
def SelectedFrontReads {d r k V E w : ℕ} (level : d+1=r+2*n) (hk : 0<k)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (y : Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w → Bool) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  ∃ (occ : Fin (k*E) → Bool) (raw : Raw Data (k*V) (k*E) w w → Bool)
    (cls : Classified Data (↥B.types) (k*V) (k*E) w w → Bool)
    (L : Labels B input (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
    (∀ j, occ j = true ↔ j ∈ Set.range (parallelName rows)) ∧
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => (child v.1).site v.2) field (fun a => (child a.1).charged a.2) raw ∧
    PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
      input (fun i => (child i).active) (childSites child) L (parallelName rows) cls ∧
    B.SampleDeviation child L ω hk N ∧
    y = Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires (factorEnum D) (fun i => sampledChoice (candidateEnum D n) (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) cls)

/-- A complete selected physical front end for a node of the public combining
tree. All cutoffs and cost coefficients precede the depth, fan-in, table shape
and valuation. Every real cable and the same selected geometric motion feed
both the successor site table and the cut-directory stage. -/
theorem selectedFront_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P cut : ℕ, ∃ cost : FrontCosts, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0<d) (_ : 1≤r) (level : d+1=r+2*n)
      (hk : 0<k) (_ : cut ≤ d+1+2*n) {Data : Type*} [Fintype Data] (V E H w : ℕ)
      (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w → k*V ≤ 2^w →
      ∃ f : Frame (Fin k × (Fin E ⊕ Raw Data V E w w))
        (Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w),
        (∀ T, k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ cost.bound k V E w (Fintype.card Data) (Fintype.card B.types) (Fintype.card (Cube D)) (d+1) n vol T) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
          (dummy : ∀ i, Fin E → (child i).pack.layout.Site) (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
          (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (rows i)) →
          (∀ i, SegmentReady S (child i).pack.layout (sites i) (rows i) (dummy i) (child i).site field
            (child i).charged (fun j => x (i,.inr j))) →
          (∀ i a, (child i).charged a = true →
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h) →
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
          SelectedFrontReads B level hk field child sites rows dummy (f.eval x) N := by
  obtain ⟨cut,R,t,reconstruct⟩ := reconstruct_frames B (factorEnum D)
  obtain ⟨P,A,p,C,e,hP,select⟩ := classifiedTraceAtWidth_frames B compiled
  obtain ⟨F,b,forward⟩ := traceMotion_frames
  let cost : FrontCosts := ⟨R,t,A,p,C,e,F,b⟩
  refine ⟨P,cut,cost,hP,?_⟩
  intro d r k hd hr level hk hc Data instData V E H w field vol den room fits hV
  let deep := fieldAtLevel (Nat.add_right_comm d (2*n) 1) field
  let home := fun j : Fin (k*E) => (finProdFinEquiv.symm j).1
  obtain ⟨merge,hm,hmerge⟩ := merge_frames Data k V E w
  obtain ⟨reader,hrd,read⟩ := reconstruct (d+1+2*n) (by omega) hc Data (k*V) (k*E) w w hV deep
  obtain ⟨table,selector,hsel,run⟩ := select d r k hd hr level hk (k*V) (k*E) w H w home deep den room fits
  obtain ⟨inverse,hinv,inv⟩ := forward (factorEnum D) B.Bin (d+1) _ w k
  let choose := selector.subst table
  let move := forwardAt level (inverse.subst choose)
  let f := frontWires (occupiedMerge merge) reader move
  refine ⟨f,?_,?_⟩
  · intro T he hw
    simp only [f,frontWires_size,occupiedMerge_size,move,forwardAt_size,Frame.subst_size]
    exact Nat.add_le_add hm (Nat.add_le_add hrd (Nat.add_le_add (hsel T he hw) hinv))
  · intro Port bits K child sites rows dummy x occupied children short midpoint cap
    let saved := (occupiedMerge merge).eval x
    let occ := saved ∘ Sum.inl
    let raw := saved ∘ Sum.inr
    have hraw : raw = merge.eval (fun z => x (z.1,.inr z.2)) := occupiedMerge_raw merge x
    have ready := merge_ready (fun i => (child i).pack) sites rows dummy (fun i => (child i).site)
      field (fun i => (child i).charged) (fun i j => x (i,.inr j)) children hV hmerge
    rw [← hraw] at ready
    obtain ⟨L,physical⟩ := frontChildRead B child sites rows dummy field raw ready short reader read
    let cls := reader.eval raw
    obtain ⟨⟨pick,pull,flags,keys,_,dev⟩,wire⟩ := run child L midpoint (parallelName rows)
      (parallelName_owner rows) cls physical cap
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (pick i,pull i)
    have output : (inverse.subst choose).eval cls =
        motionWires (factorEnum D) pick (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) := by
      rw [funext (Frame.subst_eval inverse choose cls),wire]
      exact inv _ pick pull flags keys
    have moved := forwardAt_eval (factorEnum D) level (inverse.subst choose) cls pick
      (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) output
    rw [← deckSample_motionWires (factorEnum D) (candidateEnum D n) level pick pull] at moved
    refine ⟨occ,raw,cls,L,ω,occupiedMerge_occupied merge x rows occupied,ready,physical,dev,?_⟩
    have savedBits : saved = Sum.elim occ raw := funext fun j => by cases j <;> rfl
    apply (frontWires_eval (occupiedMerge merge) reader move x).trans
    rw [← savedBits]
    exact congrArg (fun z => Sum.elim saved (Sum.elim z cls)) moved

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicSelectedFrontCost
section
/-!
# Descriptor-linear gate cost of the complete physical selection circuit

At positive cover depth the input payload, field width and sort-key width
are polynomial in the logarithm of the expanded size and tile count. The
merged rows and the tile histograms enter only through a single linear factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative.FrontCosts

private theorem lane_term {X R Y W e p : ℕ} (a : ℕ) (hx : X ≤ R) (hy : Y ≤ W) (hW : 1 ≤ W) (hp : p ≤ e) :
    X*a*Y^p ≤ (R*W^e)*a := by
  calc
    _ ≤ R*a*W^e := Nat.mul_le_mul (Nat.mul_le_mul_right a hx)
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hW hp))
    _ = _ := by ac_rfl

private theorem bound_width (a : FrontCosts) (k V E w data kinds q l n vol T W : ℕ)
    (hw : w+1 ≤ W) (hs : Nat.clog 2 (k*V+2*(k*E))+w+data+1 ≤ W)
    (hr : l+2*n+1 ≤ W) (ht : Nat.clog 2 (T+vol+2)+1 ≤ W) (hsel : l+w+1 ≤ W) :
    let R := k*V+2*(k*E)+k*(vol+1)+1
    let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
    a.bound k V E w data kinds q l n vol T ≤
      (R*W^e)*(909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse) := by
  intro R e
  let U := R*W^e
  have he : 1 ≤ W := by omega
  have hR : 1 ≤ R := by dsimp [R]; omega
  have hU : R ≤ U := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ he)
  have hrow : k*E ≤ R := by dsimp [R]; omega
  have hsite : k*V+2*(k*E)+1 ≤ R := by dsimp [R]; omega
  have hh : k*E+k*(vol+1) ≤ R := by dsimp [R]; omega
  have hk : k ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hv : k*vol ≤ R := by dsimp [R]; rw [Nat.mul_add,Nat.mul_one]; omega
  have c₂ := lane_term 600 hrow hw he (show 2 ≤ e by dsimp [e]; omega)
  have c₃ := lane_term 300 hsite hs he (show 3 ≤ e by dsimp [e]; omega)
  have cR := lane_term a.reader hrow hr he (show a.readerDegree ≤ e by dsimp [e]; omega)
  have cH := lane_term a.histogram hh ht he (show a.histogramDegree ≤ e by dsimp [e]; omega)
  have cS := lane_term a.selector hv hsel he (show a.selectorDegree ≤ e by dsimp [e]; omega)
  have cI := lane_term (q*a.inverse) hk ((by omega : l+1 ≤ l+2*n+1).trans hr) he
    (show a.inverseDegree ≤ e by dsimp [e]; omega)
  have cK := Nat.mul_le_mul_right (2*kinds+3) (hrow.trans hU)
  have h1 := hR.trans hU
  have hfan := hk.trans hU
  change a.bound k V E w data kinds q l n vol T ≤ U*_
  dsimp only [bound]
  change _ ≤ U*_ at c₂ c₃ cR cH cS cI cK
  nlinarith only [c₂,c₃,cR,cH,cS,cI,cK,h1,hfan]

/-- One copy of each merged site/cable and one tile-volume per child,
multiplied by a polynomial in the bit length of the expanded size. The
coefficients precede the tree fan-in, cover depth and row capacities. -/
theorem bound_le (a : FrontCosts) (kinds q n G g : ℕ) :
    ∃ A p : ℕ, ∀ (k V E w data l vol T : ℕ), k*V ≤ T → k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
      l ≤ Nat.clog 2 vol+2 → data ≤ G*(l+2*n+1)^g →
      a.bound k V E w data kinds q l n vol T ≤
        (k*V+2*(k*E)+k*(vol+1)+1)*A*(Nat.clog 2 (T+vol+2)+1)^p := by
  let M := G*(3+2*n)^g+2*n+8
  let e := 3+a.readerDegree+a.histogramDegree+a.selectorDegree+a.inverseDegree
  let C := 909+2*kinds+a.reader+a.histogram+a.selector+q*a.inverse
  refine ⟨M^e*C,(g+1)*e,?_⟩
  intro k V E w data l vol T sites rows width depth payload
  let L := Nat.clog 2 (T+vol+2)+1
  have hL : 1 ≤ L := Nat.le_add_left _ _
  have power : L ≤ L^(g+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hL (by omega : 1 ≤ g+1)
  have hword : w ≤ L := width.trans ((Nat.clog_mono_right 2 (by omega : T+1 ≤ T+vol+2)).trans (Nat.le_succ _))
  have hsort : Nat.clog 2 (k*V+2*(k*E)) ≤ L+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have padded : k*V+2*(k*E) ≤ (T+vol+2)*2^2 := by omega
    exact padded.trans (Nat.mul_le_mul_right _ ((Nat.le_pow_clog (by decide) (T+vol+2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  have logvol := Nat.clog_mono_right 2 (by omega : vol ≤ T+vol+2)
  have hdep : l ≤ 3*L := by dsimp [L]; omega
  have hn := Nat.le_mul_of_pos_right (2*n) hL
  have hdeep : l+2*n+1 ≤ (3+2*n)*L := by
    dsimp [L] at hL hdep hn ⊢
    rw [Nat.add_mul]
    omega
  have hd : data ≤ (G*(3+2*n)^g)*L^(g+1) := calc
    _ ≤ G*((3+2*n)*L)^g := payload.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdeep _))
    _ = (G*(3+2*n)^g)*L^g := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (Nat.le_succ _))
  let W := M*L^(g+1)
  have hW : (G*(3+2*n)^g)*L^(g+1) + 2*n*L^(g+1) + 8*L^(g+1) = W := by simp [W,M,Nat.add_mul]
  have hn' := Nat.le_mul_of_pos_right (2*n) (hL.trans power)
  have h := bound_width a k V E w data kinds q l n vol T W (by omega) (by omega)
    (by omega) (by change L ≤ W; omega) (by omega)
  refine h.trans_eq ?_
  change (_*(M*L^(g+1))^e)*C = _*(M^e*C)*L^((g+1)*e)
  rw [mul_pow,← pow_mul]
  ring

end Shortening.PublicRelative.FrontCosts

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedObservationFiber
section
/-! # Exact fibers of inherited sparse observations

The interval rows stage the prior incident words uniquely for each old private
guess. This gives a bijection of accepting guesses for every fixed list of
observed entries, without specializing any scalar in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The private guesses at a fixed site input that produce the specified complete
sequence of observed signs and gadget identifiers. -/
abbrev Site.Fiber (s : Site) (input : Fin s.incoming → Bool) (obs : List (Bool × Option ℕ)) :=
  {g : Fin s.work → Bool // s.observe (bits g input) = some obs}

variable (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Append the forced former cable and port words to each old successful guess. -/
def extendFiber (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))
    (g : s.Fiber (input ∘ read) obs) : (s.retain n cuts).Fiber input obs :=
  ⟨Fin.append g.val (input ∘ read),by
    exact (observe_layer s loc cuts read cover g.val (input ∘ read) input).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Retention gives a bijection on each individual observation fiber. Every valid
new guess arises by appending exactly the forced input to its unique old work prefix. -/
noncomputable def retainFiberEquiv (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ)) : s.Fiber (input ∘ read) obs ≃ (s.retain n cuts).Fiber input obs := by
  apply Equiv.ofBijective (extendFiber s loc cuts read cover input obs)
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have h := congrArg (fun u : (s.retain n cuts).Fiber input obs => u.val (i.castAdd s.incoming)) he
    exact (Fin.append_left x.val (input ∘ read) i).symm.trans (h.trans (Fin.append_left y.val (input ∘ read) i))
  · intro u
    obtain ⟨⟨g,old⟩,h⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
    change Fin.append g old = u.val at h
    have hu := (observe_layer s loc cuts read cover g old input).symm.trans
      ((congrArg (fun w : Fin (s.work+s.incoming) → Bool => (s.retain n cuts).observe (bits w input)) h).trans u.property)
    by_cases ho : old = input ∘ read
    · subst old
      rw [ite_eq_left rfl] at hu
      exact ⟨⟨g,hu⟩,Subtype.ext h⟩
    · rw [ite_eq_right ho] at hu
      contradiction

/-- The bijection preserves every original guessed bit at its original index. -/
theorem retainFiber_prefix (g : s.Fiber (input ∘ read) obs) (i : Fin s.work) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.castAdd s.incoming) = g.val i :=
  Fin.append_left g.val _ i

/-- Its appended suffix is the forced input, including lanes at either kind of cut hook. -/
theorem retainFiber_suffix (g : s.Fiber (input ∘ read) obs) (i : Fin s.incoming) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.natAdd s.work) = input (read i) :=
  Fin.append_right g.val _ i

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)
    (hs : s.incoming = incoming p.layout v)
    (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

/-- Observation fibers of the concrete sewn site are equivalent to the former site's
fibers on the physically reconstructed whole cable and port words. -/
noncomputable def retainedObservationFiber (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local) :
    s.Fiber (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) obs ≃
    (retained e p bin perm name positive first q v oldID nextID portID s).Fiber
      (successorInput e p bin perm positive first q v nextID portID y x) obs := by
  let new := successorInput e p bin perm positive first q v nextID portID y x
  let projection := layerRead e p bin perm positive first q v oldID nextID portID ∘ Fin.cast hs
  have h : new ∘ projection = (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) := by
    funext k
    exact congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k)
  rw [← h]
  exact retainFiberEquiv s loc _ projection ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs) new obs

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedSewingFiber
section
/-! # Complete observation fibers of the sparse zero-or-copy exterior sewing stage

The physical interval tests set absent old lanes to false and copy every live old
lane from its true sewn input. The same old independent choices occur once in
each successful observation fiber, at exactly their original addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Inherited
open scoped Classical

variable (s : Site) (loc : s.Local) {n : ℕ} (read : Fin s.incoming → Option (Fin n))
    (x : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Original input reconstructed from the current sparse cable and free-port words. -/
def oldInput (i : Fin s.incoming) : Bool := (read i).elim false x

/-- Write the old work and its uniquely restored old incidence array. -/
def extendObservation (g : s.Fiber (oldInput s read x) obs) :
    (stage s n (intervals read)).Fiber x obs :=
  ⟨Fin.append g.val (oldInput s read x),by
    exact (stage_observe_bits s loc _ read (intervals_cover read) g.val (oldInput s read x) x).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Invert the complete physical stage tape on the exact list of observed signs and
IDs. The absent lanes have a single legal zero filling. -/
noncomputable def stageFiberEquiv :
    s.Fiber (oldInput s read x) obs ≃ (stage s n (intervals read)).Fiber x obs :=
  Equiv.ofBijective (extendObservation s loc read x obs) <| by
    constructor
    · intro a b eq
      apply Subtype.ext
      funext i
      have h := congrArg (fun u : (stage s n (intervals read)).Fiber x obs => u.val (i.castAdd s.incoming)) eq
      exact (Fin.append_left a.val _ i).symm.trans (h.trans (Fin.append_left b.val _ i))
    · intro u
      obtain ⟨⟨g,o⟩,he⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
      change Fin.append g o = u.val at he
      have hu := (stage_observe_bits s loc (intervals read) read (intervals_cover read) g o x).symm.trans
        ((congrArg (fun w => (stage s n (intervals read)).observe (bits w x)) he).trans u.property)
      by_cases hh : o = oldInput s read x
      · subst o
        have pass : s.observe (bits g (oldInput s read x)) = some obs :=
          (ite_eq_left (show oldInput s read x = (fun k => (read k).elim false x) from rfl)).symm.trans hu
        exact ⟨⟨g,pass⟩,Subtype.ext he⟩
      · have hn : o ≠ fun k => (read k).elim false x := hh
        have bad : (none : Option (List (Bool × Option ℕ))) = some obs := (ite_eq_right hn).symm.trans hu
        contradiction

/-- The fiber map acts on actual private bits by appending the restored incidence array. -/
theorem stageFiberEquiv_val (g : s.Fiber (oldInput s read x) obs) :
    (stageFiberEquiv s loc read x obs g).val = Fin.append g.val (oldInput s read x) := rfl

end Packing.SewnField

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedRetainedWork
section
/-! # Private choices through successive retained site programs

Each cut appends the old incidence array to the private work. Along an arbitrary
sequence of cuts the original choices keep their numerical addresses, and every
complete list of observed signs and entries has the same fiber at its birth site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The successive installed interval programs on the route of an old site. -/
inductive Site.Retention : Site → Site → Type
  | refl (s : Site) : Site.Retention s s
  | layer {a s : Site} (prev : Site.Retention a s) {n : ℕ}
      (cuts : List Slice) (read : Fin s.incoming → Fin n) (cover : Covers s.incoming n cuts read) :
      Site.Retention a (s.retain n cuts)
  | forced {a s : Site} (prev : Site.Retention a s) {n : ℕ} (read : Fin s.incoming → Option (Fin n)) :
      Site.Retention a (SewnField.stage s n (SewnField.intervals read))

namespace Site.Retention

variable {a s t : Site}

/-- Join a history of prior cuts to the cuts of the next epoch. -/
def trans (p : a.Retention s) : {t : Site} → s.Retention t → a.Retention t
  | _, .refl _ => p
  | _, .layer q cuts read cover => .layer (p.trans q) cuts read cover
  | _, .forced q read => .forced (p.trans q) read

/-- Read the original incidence lanes from the actual terminal input. -/
def readInput : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.incoming → Bool)
  | _, .refl _, x => x
  | _, .layer p _ read _, x => p.readInput (x ∘ read)
  | _, .forced p read, x => p.readInput (SewnField.oldInput _ read x)

/-- Write precisely the forced incidence suffix for each successive cut. -/
def complete : {s : Site} → a.Retention s → (Fin s.incoming → Bool) → (Fin a.work → Bool) → (Fin s.work → Bool)
  | _, .refl _, _, g => g
  | _, .layer p _ read _, x, g => Fin.append (p.complete (x ∘ read) g) (x ∘ read)
  | _, .forced p read, x, g =>
    let old := SewnField.oldInput _ read x
    Fin.append (p.complete old g) old

/-- The entire original work area is allocated at every later cut. -/
theorem work_le (p : a.Retention s) : a.work ≤ s.work := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih => exact ih.trans (Nat.le_add_right ..)
  | forced p read ih => exact ih.trans (Nat.le_add_right ..)

/-- Every original private bit, including each independent bottom wire choice,
is still stored at exactly its birth address. -/
theorem complete_prefix (p : a.Retention s) (x : Fin s.incoming → Bool)
    (g : Fin a.work → Bool) (j : Fin a.work) :
    p.complete x g (j.castLE p.work_le) = g j := by
  induction p with
  | refl => rfl
  | layer q cuts read cover ih =>
    exact (Fin.append_left (q.complete (x ∘ read) g) (x ∘ read) (j.castLE q.work_le)).trans (ih _)
  | forced q read ih =>
    let old := SewnField.oldInput _ read x
    exact (Fin.append_left (q.complete old g) old (j.castLE q.work_le)).trans (ih _)

/-- The inherited program remains local on its whole allocated bank. -/
theorem locality (p : a.Retention s) (loc : a.Local) : s.Local := by
  induction p with
  | refl => exact loc
  | layer p cuts read cover ih => exact Site.local_retain _ ih cuts read cover
  | forced p read ih => exact SewnField.stage_local _ ih _ read (SewnField.intervals_cover read)

/-- Complete observation fibers along a history of genuine physical interval tests. -/
noncomputable def fiberEquiv : {s : Site} → (p : a.Retention s) → (loc : a.Local) → (x : Fin s.incoming → Bool) →
    (obs : List (Bool × Option ℕ)) → a.Fiber (p.readInput x) obs ≃ s.Fiber x obs
  | _, .refl _, _, _, _ => Equiv.refl _
  | _, .layer q cuts read cover, loc, x, obs => (q.fiberEquiv loc (x ∘ read) obs).trans
      (retainFiberEquiv _ (q.locality loc) cuts read cover x obs)
  | _, .forced q read, loc, x, obs => (q.fiberEquiv loc (SewnField.oldInput _ read x) obs).trans
      (SewnField.stageFiberEquiv _ (q.locality loc) read x obs)

/-- The fiber equivalence acts on the actual physical tape by suffix installation. -/
theorem fiberEquiv_val (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (g : a.Fiber (p.readInput x) obs) :
    (p.fiberEquiv loc x obs g).val = p.complete x g.val := by
  induction p with
  | refl => rfl
  | layer p cuts read cover ih =>
    exact congrArg (fun f => Fin.append f (x ∘ read)) (ih _ _)
  | forced p read ih =>
    exact congrArg (fun f => Fin.append f (SewnField.oldInput _ read x)) (ih _ _)

/-- An arbitrary accepted terminal tape contains the unique completion of its birth
private work, even when multiple birth assignments give the same observations. -/
theorem observe_iff (p : a.Retention s) (loc : a.Local) (x : Fin s.incoming → Bool)
    (obs : List (Bool × Option ℕ)) (raw : Fin s.work → Bool) :
    s.observe (bits raw x) = some obs ↔
      ∃ g : Fin a.work → Bool, a.observe (bits g (p.readInput x)) = some obs ∧ p.complete x g = raw := by
  constructor
  · intro h
    let u : s.Fiber x obs := ⟨raw,h⟩
    let v := (p.fiberEquiv loc x obs).symm u
    exact ⟨v.val,v.property,(p.fiberEquiv_val loc x obs v).symm.trans
      (congrArg Subtype.val ((p.fiberEquiv loc x obs).apply_symm_apply u))⟩
  · rintro ⟨g,h,rfl⟩
    let v : a.Fiber (p.readInput x) obs := ⟨g,h⟩
    exact (congrArg (fun z => s.observe (bits z x)) (p.fiberEquiv_val loc x obs v).symm).trans
      (p.fiberEquiv loc x obs v).property

end Site.Retention

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (edgeID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)

local notation3 "cut" => Layer.orderedCuts p edgeID portID v e bin perm binName positive first q nextID

/-- Append the actual stable-order interval program of a selected physical sewing step. -/
noncomputable def orderedRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming p.layout v) :
    birth.Retention (s.retain (incoming (output e p bin perm positive first q).layout (.inl v)) cut) :=
  .layer past cut (layerRead e p bin perm positive first q v edgeID nextID portID ∘ Fin.cast size)
    ((Layer.ordered_covers p edgeID portID v e bin perm binName positive first q nextID).castOld size)

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSiteTagRead
section
/-! # Pointwise sparse observations of a tagged site, with its original choices fixed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site

open Diagonal.CellEntries
open scoped Classical

variable {Param Gadget : Type*}

/-- The actual observation fiber for one fixed input and the original
private choices belonging to this site. A successful occurrence of a zero
field scalar remains a passing tag with its true matrix identifier. -/
structure TagRead (site : Site) (input : Fin site.incoming → Bool)
    (compatible : (Fin site.work → Bool) → Prop) (tag : Entry Param Gadget) (number : Gadget ↪ ℕ) where
  /-- Canonical original choices followed by all forced staging bits. -/
  work : Fin site.work → Bool
  /-- Actual ordered observations of the sparse private program. -/
  observations : List (Bool × Option ℕ)
  /-- The selected work contains the prescribed independent private choices. -/
  chosen : compatible work
  /-- Passing is exactly this work vector and the nonzero tagged entry. -/
  read : ∀ g os, compatible g → (site.observe (bits g input) = some os ↔
    tag ≠ 0 ∧ g = work ∧ os = observations)
  /-- Native scalar-ID counts agree at every position, before specialization. -/
  count : tag ≠ 0 → ∀ g, (observations.filterMap Prod.snd).count (number g) = (counters tag).2 g

variable {site current : Site} {tag : Entry Param Gadget} {number : Gadget ↪ ℕ}
    {compatible : (Fin site.work → Bool) → Prop}

/-- Compare original private choices in the offset-zero birth region of
a retained site. -/
def Retention.original (r : site.Retention current) (w : Fin current.work → Bool) : Fin site.work → Bool :=
  fun i => w (i.castLE r.work_le)

/-- Appending the actual forced inputs preserves the complete tagged
observation fiber, including its order and each selected scalar count. -/
def TagRead.retained (r : site.Retention current) (loc : site.Local) (input : Fin current.incoming → Bool)
    (h : TagRead site (r.readInput input) compatible tag number) :
    TagRead current input (fun g => compatible (r.original g)) tag number where
  work := r.complete input h.work
  observations := h.observations
  chosen := by
    have old : r.original (r.complete input h.work) = h.work :=
      funext fun j => r.complete_prefix input h.work j
    exact old.symm ▸ h.chosen
  read g os hg := by
    rw [r.observe_iff loc input os g]
    constructor
    · rintro ⟨v,seen,hv⟩
      have old : r.original g = v := by
        rw [←hv]
        exact funext fun j => r.complete_prefix input v j
      obtain ⟨pass,eq,report⟩ := (h.read v os (old ▸ hg)).mp seen
      exact ⟨pass,hv.symm.trans (congrArg (r.complete input) eq),report⟩
    · rintro ⟨pass,rfl,rfl⟩
      exact ⟨h.work,(h.read _ _ h.chosen).mpr ⟨pass,rfl,rfl⟩,rfl⟩
  count := h.count

/-- A passing prescribed birth tag has exactly one compatible successful
work vector, even if many other independent bottom witnesses pass. -/
theorem TagRead.unique {input : Fin site.incoming → Bool} (h : TagRead site input compatible tag number)
    (passed : tag ≠ 0) : ∃! g, compatible g ∧ ∃ os, site.observe (bits g input) = some os := by
  refine ⟨h.work,⟨h.chosen,h.observations,(h.read _ _ h.chosen).mpr ⟨passed,rfl,rfl⟩⟩,?_⟩
  rintro g ⟨hg,os,seen⟩
  exact ((h.read g os hg).mp seen).2.1

end Packing.Inherited.Site

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomSupplementGeometry
section
/-! # Supplemental use-record endpoints in the actual retained cell slabs

A bottom bundle is retained at an injective final host. Its initial copy-major
work prefix fits inside that host's present work. Thus its report endpoints
stay in the canonical private-wire bank, and the combined expanded use widths
of an owned cell are charged once to distinct retained site slabs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open Crossing Inherited CellAddresses
open scoped Classical

variable {D : ℕ} {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ}
variable (M : Network D P bits) (cell : M.Site → ℕ) (program : M.Site → Site)
variable {s : ℕ} (siteID : M.Site ↪ Fin s) (host : J ↪ M.Site)
variable (bundle : J → Bundle)

/-- A site's final physical slab contains the old box at its original offset zero. -/
def RetainedOperands : Prop :=
  ∀ j, (bundle j).header.boxBase =
      siteBase M cell (cell (host j)) siteID (fun v => (program v).size) ⟨host j,rfl⟩ ∧
    ∃ birth : Site, (bundle j).header.copies*(bundle j).header.stride = birth.work ∧
      Nonempty (birth.Retention (program (host j)))

variable (operands : RetainedOperands M cell program siteID host bundle)

include operands

omit [Fintype P] [Fintype J] in
/-- Each complete bottom box ends inside its final cell's genuine private-wire part,
after transport through an arbitrary sequence of actual retention layers. -/
theorem retained_box_end (j : J) :
    (bundle j).header.boxBase+(bundle j).header.copies*(bundle j).header.stride ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  obtain ⟨base,birth,work,⟨retention⟩⟩ := operands j
  have old := retention.work_le
  have small : birth.work ≤ (program (host j)).size :=
    old.trans (Nat.le_add_right _ _)
  rw [base,work]
  exact (Nat.add_le_add_left small _).trans (siteBase_fits M cell _ siteID _ ⟨host j,rfl⟩)

omit [Fintype P] [Fintype J] in
/-- Every scalar address emitted for a staged report or the zero suffix fits the
private-wire bound, including the endpoint of an empty suffix. -/
theorem retained_report_scalar (j : J) (rank : ℕ) (hr : rank ≤ (bundle j).header.cap)
    (stride : (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap)
    (copies : 0 < (bundle j).header.copies) :
    (bundle j).header.boxBase+(bundle j).header.orig+rank ≤
      guessedSize M cell (cell (host j)) + siteSize M cell (cell (host j)) (fun v => (program v).size) := by
  have one := Nat.mul_le_mul_right (bundle j).header.stride copies
  rw [Nat.one_mul] at one
  have h : (bundle j).header.orig+rank ≤ (bundle j).header.stride := by
    rw [stride]
    exact Nat.add_le_add_left hr _
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (h.trans one) _).trans (retained_box_end M cell program siteID host bundle operands j)

/-- The exact owner sublist in its native stable order, indexed by its original name. -/
abbrev Owned (c : ℕ) := {j : J // cell (host j) = c}

/-- Inject an owned original into the real final cell's own site directory. -/
def ownerSite (c : ℕ) : Owned M cell host c ↪ {v : M.Site // cell v = c} where
  toFun j := ⟨host j.val,j.property⟩
  inj' _ _ h := Subtype.ext (host.injective (congrArg Subtype.val h))

omit operands in
private theorem embedding_sum {I U : Type} [Fintype I] [Fintype U] (e : I ↪ U) (f : U → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

omit [Fintype P] in
/-- Summing copy-major reservations over all owned origins charges each true retained
site once, and only once, to this cell's actual site-storage budget. -/
theorem owned_work_le (c : ℕ) :
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.stride) ≤
      siteSize M cell c (fun v => (program v).size) := by
  let f := fun v : {v : M.Site // cell v = c} => (program v.val).size
  have one (j : Owned M cell host c) :
      (bundle j.val).header.copies*(bundle j.val).header.stride ≤ f (ownerSite M cell host c j) := by
    obtain ⟨birth,hb,⟨retention⟩⟩ := (operands j.val).2
    rw [hb]
    exact retention.work_le.trans (Nat.le_add_right _ _)
  refine (Finset.sum_le_sum (fun j _ => one j)).trans ?_
  have bound := embedding_sum (ownerSite M cell host c) f
  refine bound.trans_eq ?_
  unfold siteSize
  apply Finset.sum_congr _ (fun _ _ => rfl)
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

omit [Fintype P] in
/-- Both the actual chosen use-bit stream and every zero suffix fit inside the
expanded initial reservations of the owned true sites. -/
theorem owned_report_le (c : ℕ)
    (cap : ∀ j, count (bundle j).factors ≤ (bundle j).header.cap)
    (stride : ∀ j, (bundle j).header.stride = bottomStride (bundle j).header.orig (bundle j).header.cap) :
    (∑ j : Owned M cell host c, (bundle j.val).useBits) ≤
      ∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap ∧
    (∑ j : Owned M cell host c, (bundle j.val).header.copies*(bundle j.val).header.cap) ≤
      siteSize M cell c (fun v => (program v).size) := by
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [Bundle.useBits,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (cap j.val)
  · refine (Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left (bundle j.val).header.copies
      ((Nat.le_add_left _ _).trans_eq (stride j.val).symm))).trans
      (owned_work_le M cell program siteID host bundle operands c)

omit [Fintype P] operands in
/-- The number of row-count headers is at most the number of retained fine sites
of the cell even when all their immutable private sidecars are empty. -/
theorem owned_card_le (c : ℕ) :
    Fintype.card (Owned M cell host c) ≤ Fintype.card {v : M.Site // cell v = c} :=
  Fintype.card_le_of_injective (ownerSite M cell host c) (ownerSite M cell host c).injective

end Packing.BottomReports

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSpecializedDense
section
/-! # Specializing a full history on the true sorted physical layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k exp : ℕ} [NeZero D] {I P : Type} [Fintype I]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E]


variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view)

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance denseReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Site, cable, external port and assignment bijections of the actual output save. -/
def Saved :=
  ∀ (i : Fin steps) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    Storage ((F.stage i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (save : Saved F)

/-- Apply the allocator in its sorted input order and store its actual output. -/
noncomputable def move :
    Replay.PublicTransition F.system (fun n a => (view n a).pack.layout) Team Param Gadget exp :=
  fun n hn c tags q => (save ⟨n,hn⟩ c q).tracked (stageOutput (F.stage ⟨n,hn⟩ c) tags e y hy pos q)

/-- The public sorted program and the independently specialized scalar tables
compute the same expansion on the same public histogram indices. -/
theorem move_exact (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i) :
    Replay.PublicTransition.Exact F.system (fun n a => (view n a).pack.layout)
      (move (Team := Team) (Param := Param) (exp := exp) F y hy pos save) values := by
  intro n hn c tags x
  let i : Fin steps := ⟨n,hn⟩
  refine (stage_sum (F.stage i c) tags e y hy pos values lookup x).trans ?_
  apply Finset.sum_congr _ (fun q _ => (Storage.tracked_tensor (save i c q)
    (stageOutput (F.stage i c) tags e y hy pos q) values x).symm)
  exact congrArg (@Fintype.elems ((F.stage i c).Index e)) (Subsingleton.elim _ _)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalSewNormalized
section
/-! # Host retention when sorting the incoming cables before every cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing CellEntries PackedHistoryCircuit.Normalized
open scoped Classical

variable {k D m d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (e : PaidIdentity K D m)

/-- The input sort, cut, and sewn profile keep every old host and port.
The sorted cable order affects which bits are cut but not the attachment
of an external port. -/
noncomputable def normalizedStage (s : Stage m B d' child) (q : s.Index e) :
    Retains (raw child).layout (s.result e q).pack.layout :=
  (Retains.store (Storage.dense (raw child).layout s.slot)).trans
    (⟨⟨Sum.inl,Sum.inl_injective⟩,fun _ => rfl⟩ : Retains s.input.layout (s.result e q).pack.layout)

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view) (save : DenseReplay.Saved F)

noncomputable def savedState (n : ℕ) (hn : n ≤ steps) (a : Leaves k (A 0) n)
    (q : (F.system.histories n hn a).Index) := (F.system.layer n).state ((F.system.histories n hn a).term q)

/-- Every prior sort and every actual public histogram in the normalized
history contributes its own real vertex address map. -/
noncomputable def normalizedAncestry :
    (n : ℕ) → (hn : n ≤ steps) → (a : Leaves k (A 0) n) →
    (q : (F.system.histories n hn a).Index) →
    Retains (parallelLeaves (fun x => (view 0 x).pack) n a).layout (view n (savedState F n hn a q)).pack.layout
  | 0, _, _, _ => Retains.id _
  | n+1, hn, a, q => by
    let hj := Nat.lt_of_succ_le hn
    let i : Fin steps := ⟨n,hj⟩
    let c := fun j : Fin k => savedState F n hj.le (a j) (q.1 j)
    exact (Retains.parallel fun j => normalizedAncestry n hj.le (a j) (q.1 j)).trans
      ((normalizedStage e (F.stage i c) q.2).trans (Retains.store (save i c q.2)))

/-- Flattened original vertex addresses on the actual densely saved
terminal layout of this normalized history. -/
noncomputable def normalizedHosts (a : Fin (k^steps) → A 0)
    (q : (F.system.histories steps le_rfl (leavesEquiv k (A 0) steps a)).Index) :
    Retains (parallelPacks fun i => (view 0 (a i)).pack).layout
      (flattenPack steps (view steps (savedState F steps le_rfl (leavesEquiv k (A 0) steps a) q)).pack).layout :=
  (flatOriginal (fun x => (view 0 x).pack) steps a).trans
    (normalizedAncestry F save steps le_rfl (leavesEquiv k (A 0) steps a) q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0001b
section


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedLayerFreeze
section
/-! # Fixed circuit freezing every retained interval on a physical branch

Old interval spans and offsets come from the public cut circuit. The complete
emitted nine-word row reads the real old and successor singleton-cell starts.
A bound on the actual expanded load discharges every numerical field guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Public output of one fixed-slot inherited row. -/
abbrev Output (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src₀" => inputs e oldF newF cut work extent occupied portUsed successor

/-- The structural source assumptions name only upstream physical fields and local
size bounds. Site tables and branch profiles remain universally quantified. -/
structure RealInputs {P : Type*} {A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool) : Prop where
  /-- The old endpoint and width pins correspond to this sparse physical presentation. -/
  previous : Views.EndpointData p.layout oldF siteID oldID portID x
  /-- The successor endpoint and width pins name the actual chosen sewn branch. -/
  current : Views.EndpointData (output e p bin perm positive first q).layout newF (siteRows e p siteID seed)
    (outputRows e p bin perm positive first q oldID seed) portID x
  /-- No virtual old-site incidence array overflows the word field. -/
  oldFits : ∀ v, incoming p.layout v < 2^w
  /-- No virtual successor incidence array overflows the field. -/
  newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w
  /-- The site-work directory stores the full persistent old work. -/
  workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work
  /-- The extent column stores the old site's work and current incidence. -/
  extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size
  /-- Values furnished by the actual clipped interval pass. -/
  cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
    a.read (priorDescriptor (m := m) p bin perm binName z b)
  /-- Occupancy of the complete successor edge directory. -/
  success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed)
  /-- The old intrinsic program has the canonical incoming extent. -/
  incomingSize : ∀ v, (states v).incoming = incoming p.layout v
  /-- Cumulative payload accounts for the old work. -/
  oldWork : ∀ v, (states v).work ≤ payload v
  /-- Every retained site belongs to a true expanded tile within the word field. -/
  room : ∀ v : p.layout.Site, ∃ test : (output e p bin perm positive first q).layout.Site → Prop,
    test (.inl v) ∧ localRecords (output e p bin perm positive first q).layout true
      (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test < 2^w

/-- One gate list freezes all old interval commands for every accepted geometric
branch. The evaluator receives only current physical registers and the two
site-prefix lookups. Each active slot emits exactly nine tagged packet fields. -/
theorem exists_frozen :
    ∃ f : Frame σ (Row old D np × Output d w),
      f.size ≤ (table e oldF newF cut work extent).size +
        Fintype.card (Row old D np)*(1+d+6*w)*(30*d+16) + 1 +
        Fintype.card (Row old D np)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (src₀).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (src₀).eval x (r,.inr (.inl j))) ∧
      ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
        (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
        (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
        (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
        (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
        RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
          siteID oldID portID seed states prior payload x →
        ∀ (v : p.layout.Site) (r : LayerRow p v),
          let row := name p oldID portID v r
          let newID := outputRows e p bin perm positive first q oldID seed
          let slice := layerSlice e p bin perm binName positive first q v oldID newID portID r
          List.ofFn (fun i => (kind i,value (fun j => f.eval x (row,.inr (.inr (i,j)))))) =
            marked (slice.record (states v)) := by
  obtain ⟨f,hf,hactive,howner,fields⟩ := emit d w (src₀)
  refine ⟨f,?_,hactive,howner,?_⟩
  · have hs := inputs_size e oldF newF cut work extent occupied portUsed successor
    omega
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h v r row newID slice
    have hr := input_command e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
      siteID oldID portID seed h.previous h.current h.oldFits h.newFits states h.workRead h.extentRead h.cuts h.success v r
    obtain ⟨test,hv,cap⟩ := h.room v
    have fits := command_room e p bin perm binName positive first q v oldID newID portID r (states v)
      prior payload (h.incomingSize v) (h.oldWork v) test hv cap _ hr
    exact (fields x row fits.1 fits.2.1 fits.2.2).trans (congrArg marked hr)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenNineWords
section
/-! # Nine-word interval commands as frozen site records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.NineWords

open VPVNP.VerifierNetwork ParseBatchSort

variable {R σ : Type*} {d w : ℕ}

/-- The public source order and the nine static relocation roles of interval commands. -/
def schema (rows : List R) (w : ℕ) : Schema R (R × Fin 9 × Fin w) where
  rows := rows
  tags _ := List.ofFn Layer.kind
  width _ := w
  pin r i j := (r,i,j)

/-- Coordinate wiring from a frozen tape pin to its scalar, flag, or owner in the interval frame. -/
def pin : Pins R (R × Fin 9 × Fin w) d → R × Layer.Output d w
  | .inl (r,.inl ()) => (r,.inl ())
  | .inl (r,.inr j) => (r,.inr (.inl j))
  | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [Fintype σ] [Fintype R] (f : Frame σ (R × Layer.Output d w))

/-- Present the nine-word emitter as a frozen tape without copying any gate. -/
noncomputable def adapt : Frame σ (Pins R (R × Fin 9 × Fin w) d) := f.select pin

/-- Relabeling the output pins adds no gates. -/
@[simp] theorem adapt_size : (adapt f).size = f.size := by simp [adapt]

/-- The frozen schema reads the nine emitted fields with their actual relocation roles. -/
theorem read (rows : List R) (x : σ → Bool) (r : R) :
    (schema rows w).read ((adapt f).eval x) r =
      List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) := by
  apply List.ext_getElem
  · simp only [Schema.read,schema,List.length_ofFn]
  · intro i _ _
    simp only [Schema.read,schema,List.getElem_ofFn,adapt,Frame.select_eval,pin]
    apply Prod.ext
    · change (List.ofFn Layer.kind)[i]'_ = _
      rw [List.getElem_ofFn]
    · rfl

private theorem filterRead {A B : Type*} (rows : List A) (en : A → Bool) (get : A → B) :
    (rows.filterMap fun r => if en r then some (get r) else none) = (rows.filter en).map get := by
  induction rows with
  | nil => rfl
  | cons r rows ih => cases h : en r <;> simp [h,ih]

/-- Filter the actual owner and enable pins and read every scalar of each resulting row.
The outer list retains all command boundaries. -/
theorem atSite (rows : List R) (x : σ → Bool) (key : ℕ) :
    (schema rows w).atSite ((adapt f).eval x) key =
      (rows.filter (fun r => f.eval x (r,.inl ()) &&
        decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
        (fun r => List.ofFn fun i => (Layer.kind i,value fun j => f.eval x (r,.inr (.inr (i,j))))) := by
  rw [← filterRead,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  simp only [owner,adapt,Frame.select_eval,pin,Bool.and_eq_true,decide_eq_true_eq]
  congr 2
  exact read f rows x r

end Packing.Inherited.FrozenTape.NineWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBottomBoxScalars
section
/-! # Frozen public scalar fields at the original repeated grid

The public reference carries its real stride even for zero copies. Each
equality carries the full original word width even when its repeated word is
empty. Inclusive ends, together with the copy capacity, bound these fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical


variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s₀" => bornWith N edges ports v copies capFine stride box

/-- Every native frozen integer is controlled by the total bank size, the
one-copy stride, the number of copies and the fixed box opcode tag. -/
theorem bornWith_scalarBound (fits : capFine+incoming N v ≤ stride) :
    (s₀).ScalarBound (max 2 (max copies (max stride (s₀).size))) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.mem_cons] at hr
  change a.2 ≤ max 2 (max copies (max stride (copies*stride+incoming (wide N copies) v)))
  rcases hr with rfl | hr
  · change a ∈ [(.plain,2),(.boxID,0),(.bitAddress,0),(.plain,copies),(.plain,stride)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    have he := rowEnd N edges ports v z
    have hw := wideEnd N edges ports v copies z
    change a ∈ [(.plain,1),(.plain,copies),(.plain,rowWidth N v z),
      (.bitAddress,capFine+oneStart N edges ports v z),(.plain,stride),(.plain,1),
      (.bitAddress,copies*stride+wideStart N edges ports v copies z),(.plain,rowWidth N v z),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenLayerTape
section
/-! # Complete immutable tie records on a physical shortening branch

The source rectangle covers cable bands at their incident sites, including loop bands exactly
once, and attached ports. The emitter computes the nine scalars from the physical old and
successor addresses. The final site lookup names every surviving row in the successor directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "rows" => Layer.Row old D np
local notation3 "src" => Layer.inputs e oldF newF cut work extent occupied portUsed successor

/-- All reserved endpoint-band and port slots, in the public rectangle order. -/
noncomputable def rectangle (old D np : ℕ) : List (Layer.Row old D np) :=
  (List.finRange (Fintype.card (Layer.Row old D np))).map Layer.order.symm

/-- The immutable schema of the new tie block, before splicing in previous layers. -/
noncomputable def schema (old D np w : ℕ) := NineWords.schema (rectangle old D np) w

private theorem active_owner {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (x : σ → Bool)
    (h : Views.EndpointData p.layout oldF siteID oldID portID x)
    (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
    (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID) (r : rows) (on : (src).eval x (r,.inl ()) = true) :
    ∃ v, value (fun j => (src).eval x (r,.inr (.inl j))) = (oldF.sites (siteID v)).val := by
  have ho : value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (Layer.endpoint r)) := by
    simp only [Layer.inputs,Frame.subst_eval,Layer.source_owner,Layer.tableFields,Layer.table,Frame.withInput_eval_inl,
      Function.comp_def]
  rw [ho]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_live,Layer.tableFields,Layer.table,Frame.withInput_eval_inl]
      at on
    obtain ⟨z,rfl⟩ := (used _).mp on.1
    cases side
    · exact ⟨p.layout.dst z,h.dst z⟩
    · exact ⟨p.layout.src z,h.src z⟩
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_port_live,Layer.tableFields] at on
    obtain ⟨a,rfl⟩ := (ports _).mp on
    exact ⟨p.layout.attach a,h.attach a⟩

variable [NeZero D]

/-- Contract of the physical interval emitter for all real geometric inputs. Every enabled row
has an attained owner. Its per-site records include all nine tagged scalars in source order. -/
def Realizes {z : ℕ} (code : Fin s ↪ Fin (2^z)) (f : Frame σ (Pins rows (rows × Fin 9 × Fin w) z)) : Prop :=
  ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
    Layer.RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
      siteID oldID portID seed states prior payload x →
    (∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID) →
    (∀ i, portUsed i = true ↔ i ∈ Set.range portID) →
    (schema old D np w).Block (f.eval x) (fun v => (code (siteID v)).val)
      (fun v => (Layer.orderedCuts p oldID portID v e bin perm binName positive first q
        (outputRows e p bin perm positive first q oldID seed)).map (fun sl => marked (sl.record (states v))))

/-- Total gate bound for the two site tables, branch cut lookups and the nine scalar emitters. -/
noncomputable def budget := (Layer.table e oldF newF cut work extent).size +
    Fintype.card rows*(1+d+6*w)*(30*d+16) + 1 + Fintype.card rows*(4500*(w+1)^2)

/-- One fixed physical frame freezes all inherited commands under the old site keys. -/
theorem exists_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent ∧
      Realizes e oldF newF cut work extent occupied portUsed successor oldF.sites f := by
  obtain ⟨f,size,active,ownerBit,words⟩ := Layer.exists_frozen e oldF newF cut work extent occupied portUsed successor
  refine ⟨NineWords.adapt f,by simpa only [budget,NineWords.adapt_size] using size,?_⟩
  intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
  constructor
  · intro r _ en
    simp only [NineWords.adapt,Frame.select_eval,NineWords.pin,active] at en
    simpa only [owner,NineWords.adapt,Frame.select_eval,NineWords.pin,ownerBit] using
      active_owner e oldF newF cut work extent occupied portUsed successor p siteID oldID portID x
        h.previous used ports r en
  · intro v
    rw [schema,NineWords.atSite]
    have orderEq := Layer.selectedAt_names e oldF newF cut work extent occupied portUsed successor
      p siteID oldID portID h.previous used ports v
    simp only [rectangle,List.filter_map,Function.comp_def,active,ownerBit]
    simp only [Layer.selectedAt] at orderEq
    rw [orderEq,Layer.orderedCuts,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact words p bin perm binName positive first q siteID oldID portID seed states prior payload x h v
      (Layer.index p oldID portID v i)

/-- The successor's actual code on the prefix occupied by retained sites. -/
noncomputable def retainedCode : Fin s ↪ Fin (2^d') :=
  (Fin.castAddEmb (seeds * Fintype.card (TemplateSite e))).trans newF.sites

/-- One fixed frozen-tape frame names its nine-word records directly in the successor site
directory. The extra batch translates only owner keys and leaves the immutable fields in place. -/
theorem exists_successor_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent + lookupCost s (Fintype.card rows) d d' ∧
      Realizes e oldF newF cut work extent occupied portUsed successor (retainedCode e newF) f := by
  obtain ⟨f,hf,real⟩ := exists_layer e oldF newF cut work extent occupied portUsed successor
  let next := retainedCode e newF
  refine ⟨(rekey oldF.sites next).subst f,?_,?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hf (rekey_size _ _)
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
    have he : ((rekey oldF.sites next).subst f).eval x = (rekey oldF.sites next).eval (f.eval x) := by
      funext z; rw [Frame.subst_eval]
    rw [he]
    exact (real p bin perm binName positive first q siteID oldID portID seed states
      prior payload x h used ports).rekey _ oldF.sites next

omit [Fintype σ] [NeZero D] in
/-- A new seed-bank site has no inherited interval records in the successor tape. -/
theorem freshSeed {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds) (a : A) (u : TemplateSite e)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List (List (Kind × ℕ)))
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val) records) :
    (schema old D np w).atSite x (newF.sites (siteRows e p siteID seed (.inr ⟨a,u⟩))).val = [] := by
  apply h.fresh
  intro v eqn
  have same : siteRows e p siteID seed (.inl v) = siteRows e p siteID seed (.inr ⟨a,u⟩) :=
    newF.sites.injective (Fin.ext eqn)
  cases (siteRows e p siteID seed).injective same

omit [Fintype σ] [NeZero D] in
/-- A layer block gives a whole-successor section, retaining the actual old row lists and
contributing the empty list at every newly inserted site. This section appends directly to
the prior chronological tape and to the new seed sections. -/
theorem successor_section {P : Type*} {bits : P → ℕ} {A : Type} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (seed : A ↪ Fin seeds)
    (x : Pins rows (rows × Fin 9 × Fin w) d' → Bool) (records : p.layout.Site → List CellSparse.Record)
    (h : (schema old D np w).Block x (fun v => (retainedCode e newF (siteID v)).val)
      (fun v => (records v).map marked)) :
    (schema old D np w).Section x ((siteRows e p siteID seed).trans (newF.sites.trans Fin.valEmbedding))
      (Sum.elim records (fun _ => [])) := by
  constructor
  · intro r hr live
    obtain ⟨v,hv⟩ := h.owners r hr live
    exact ⟨.inl v,hv⟩
  · rintro (v|⟨a,u⟩)
    · exact h.atSite v
    · exact freshSeed e newF p siteID seed a u x _ h

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFieldBoundGrid
section
/-! # Relative fields and global IDs of actual routed bottom-grid private boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse

/-- All private key addresses and sizes are local; global identifiers of paid
gadget rows use their separate binary bound. -/
def Site.SplitFields (s : Site) (V U : ℕ) : Prop :=
  ∀ fs ∈ s.boxes, ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U

/-- Retaining earlier stages transports their complete relative fields and global IDs. -/
theorem Site.SplitFields.retain {s : Site} {V U : ℕ} (h : s.SplitFields V U) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).SplitFields V U := h

end Packing.Inherited

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

private def unstaged (V U : ℕ) (f : Factor) : Prop :=
  match f with
  | .unary wire _ => wire ≤ V
  | f => f.FieldBound V ∧ f.IDBound U

private theorem compareFields {a b V U : ℕ} (four : 4 ≤ V) (ha : a ≤ V) (hb : b ≤ V) :
    (compareUse a b).FieldBound V ∧ (compareUse a b).IDBound U := by
  simp [compareUse,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha,hb]
  omega

private theorem zeroFields {a V U : ℕ} (two : 2 ≤ V) (ha : a ≤ V) :
    (GridPadding.zeroFactor a).FieldBound V ∧ (GridPadding.zeroFactor a).IDBound U := by
  simp [GridPadding.zeroFactor,Factor.IDBound,Factor.FieldBound,Factor.TableBound,ha]
  omega

private theorem stageFields (rows : List Factor) (next V U : ℕ) (four : 4 ≤ V)
    (room : next+count rows ≤ V) (fields : ∀ f ∈ rows, unstaged V U f) :
    ∀ f ∈ stage next rows, f.FieldBound V ∧ f.IDBound U := by
  induction rows generalizing next with
  | nil => simp [stage]
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.forall_mem_cons.mp fields
    cases f with
    | unary wire report =>
      change next+(count fs+1) ≤ V at room
      simp only [stage,List.forall_mem_cons]
      exact ⟨compareFields four hf (by omega),ih _ (by omega) ht⟩
    | truth | sign | gadget =>
      simp only [stage,List.forall_mem_cons]
      exact ⟨hf,ih _ room ht⟩

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules

/-- Only the true one-copy slab and its optional staged use bits enter the numeric
private bound, even for a zero copy count. A source unary's original reported
address is replaced by a local two-input equality. Bottom cells have no gadget IDs. -/
theorem born_splitFields (copies capFine capReport V U : ℕ) (degree : ∀ u, Fintype.card (CellBox.Lane N u) ≤ 3)
    (eight : 8 ≤ V) (fine : GridBoxes.stride N cell v ≤ capFine)
    (report : Fintype.card {u : N.Site // cell u = v} ≤ capReport)
    (extent : capFine+incoming G v+capReport ≤ V) :
    (born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport).SplitFields V U := by
  change ∀ boxes ∈ [stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport],
    ∀ f ∈ boxes, Factor.FieldBound f V ∧ Factor.IDBound f U
  rw [List.forall_mem_singleton]
  simp only [stored,wiring,List.forall_mem_append]
  have countCap : count fs ≤ capReport := (count_le_length fs).trans (by
    simpa only [GridBoxes.factors,List.length_map,GridBoxes.siteList_length] using report)
  refine ⟨⟨stageFields _ _ _ _ (by omega) (by omega) ?_,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩
  · intro f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hf
    cases hr : rules u with
    | unary wire port =>
      change (GridBoxes.lane N cell v edgeID portID u wire).val ≤ V
      exact (GridBoxes.lane N cell v edgeID portID u wire).isLt.le.trans (by omega)
    | truth tab =>
      have pass := GridBoxes.rule_factorFields N cell v edgeID portID u (Fintype.equivFin _) (degree u.val)
        eight (show GridBoxes.stride N cell v ≤ V by omega) (.truth tab) trivial
      exact Packet.factorFields_iff _ _ |>.mp pass
  · intro f hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    apply compareFields (by omega)
    · have hj := j.isLt; unfold GridBoxes.stride at fine; omega
    · have hj := (publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v j).isLt
      omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)
  · intro f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    apply zeroFields (by omega)
    unfold channelAddress
    have h := (sourceOrder G channelID groupID v (.inl ⟨j.1,j.2⟩)).isLt
    omega
  · intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    have := List.mem_range.mp hj
    exact zeroFields (by omega) (by omega)

/-- The public scalar words of the true routed bottom birth obey the verified
repeat-box bound at their actual copy count, one-copy stride and full site size. -/
theorem born_scalarBound (copies capFine capReport : ℕ) :
    let stride := bottomStride (capFine+incoming G v) capReport
    let s := born N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules
      copies capFine capReport
    s.ScalarBound (max 2 (max copies (max stride s.size))) := by
  intro stride s
  exact BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine stride
    (stored N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v rules capFine capReport)
    (Nat.le_add_right ..)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedPaidModel
section
/-! # Paid-site birth on the sewn combining-step layout

The private fragment uses actual cable ordinals in the site's intrinsic input bank.
Its unique accepting staging word produces the genuine paid entry at each copy,
including zero-valued entries. Consequently the site can be saved, rebinned and
sewn again using the persistent local-table invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite






variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "inc₀" => incoming G₀ here₀

/-- Intrinsic incoming base of each physical term cable or feeder, in stable public edge order. -/
noncomputable def starts (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  wireStart G₀ edgeID portID here₀
    (PaidPhysical.cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "source₀" => source ws cp₀ start₀

/-- The true copied bundle occupies its full intrinsic interval, even when the width is zero. -/
theorem physical_room : Room ws cp₀ inc₀ start₀ := by
  intro r
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  have h := wireEnd_le G₀ edgeID portID here₀ (PaidPhysical.cable e p bin perm positive first q s a v b)
  rw [OAI.Computability.BorderVNP.Packing.PaidPhysical.cable_width] at h
  exact h

variable (position : e.Entry → ℕ)

/-- The persistent intrinsic birth program of an actual newly inserted paid site. -/
noncomputable def physical : Site := born ws cp₀ inc₀ start₀ (tableFactor e position a v)

local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The birth program reads only its declared work and physical incident words. -/
theorem physical_local : (state₀).Local :=
  local_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)

variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

local notation3 "input₀" => inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => x u.val)
local notation3 "bank₀" => Inherited.bits (fun _ : Fin (work ws cp₀) => false) input₀
local notation3 "profile₀" => PaidPhysical.profileWires e p bin perm positive first q s y

/-- Each intrinsic cable lane is the bit selected by the original bank's exact copy order. -/
theorem physical_data (i : Fin cp₀) (k : Fin (arity e a v)) :
    PaidBinding.data ws cp₀ source₀ bank₀ i k = PaidBox.data e a v (q s).val profile₀ i k := by
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := ws)).surjective k
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let z := PaidPhysical.cable e p bin perm positive first q s a v b
  let lane := Fin.cast (OAI.Computability.BorderVNP.Packing.PaidPhysical.cable_width e p bin perm positive first q s a v b).symm (finProdFinEquiv (i,k))
  let t := sourceOrder G₀ edgeID portID here₀ (.inl ⟨z,lane⟩)
  have pos : lane.val = i.val*ws r+k.val := by simp [lane,b,PaidBox.widths,Nat.mul_comm,Nat.add_comm]
  have hpos : t.val = start₀ r + (i.val*ws r+k.val) :=
    (wireOrdinal G₀ edgeID portID here₀ z lane).trans (congrArg (start₀ r + ·) pos)
  have h := (bits_right (fun _ : Fin (work ws cp₀) => false) input₀ t).trans
    (inputWords_wire G₀ edgeID portID here₀ _ _ z lane)
  change PaidBinding.data ws cp₀ source₀ bank₀ i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := ws)).symm_apply_apply ⟨r,k⟩,PaidBox.data,OAI.Computability.BorderVNP.Packing.PaidPhysical.orderedLane]
  exact (by simpa only [hpos,source,Nat.add_assoc] using h :
    bank₀ (source₀ r + i.val*ws r+k.val) = y z.val lane).trans
    (OAI.Computability.BorderVNP.Packing.PaidPhysical.readLane e p bin perm positive first q s a v y i b k)

/-- Intrinsic and physical observations address the same paid entry, before specialization. -/
theorem physical_entry (i : Fin cp₀) :
    PaidBinding.entryAt cp₀ e a v source₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let localBits := fun l => PaidBinding.data ws cp₀ source₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode localBits = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v edgeID portID y x i (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

/-- The exact list of original paid-entry identifiers appears for precisely one
complete work vector. All other choices fail, regardless of the specialized scalars. -/
theorem physical_observe (g : Fin (work ws cp₀) → Bool) :
    (state₀).observe (Inherited.bits g input₀) =
      if g = canonicalWork cp₀ inc₀ e a v start₀ input₀ then
        some (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) else none := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).observe (Inherited.bits g input₀) = _
  rw [observe_work cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

/-- Equality to any requested sequence identifies both the unique work and every
pre-specialization event. This form is convenient for composing observation fibers. -/
theorem physical_work_iff (g : Fin (work ws cp₀) → Bool) (obs : List (Bool × Option ℕ)) :
    (state₀).observe (Inherited.bits g input₀) = some obs ↔
      g = canonicalWork cp₀ inc₀ e a v start₀ input₀ ∧
        obs = List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i))) := by
  rw [physical_observe]
  by_cases h : g = canonicalWork cp₀ inc₀ e a v start₀ input₀
  · simp only [h,ite_true,Option.some.injEq,true_and,eq_comm]
  · simp [h]

/-- Summing the birth site's work gives exactly the physical list of selected paid-entry IDs,
for every additive interpretation of the sparse observation rows. -/
theorem physical_value {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) :
    (state₀).value weight input₀ =
      weight (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).value weight input₀ = _
  rw [value_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

include hvals in
/-- The actual field-valued table at the inserted term site equals the full sparse-site contraction. -/
theorem physical_read : (state₀).value (fieldWeight values) input₀ =
    (G₀).read (output e p bin perm positive first q).table y x here₀ := by
  rw [physical_value,PaidPhysical.site_read]
  unfold fieldWeight
  rw [PaidPhysical.observed_sign,OAI.Computability.BorderVNP.Packing.PaidPhysical.observed_ids,List.map_ofFn,List.prod_ofFn]
  simpa only [Bool.false_eq_true,ite_false,one_mul,Function.comp_apply] using
    Finset.prod_congr rfl fun i _ => hvals (selectedEntry e a v (q s).val profile₀ i)

include hvals in
/-- Universal persistent-table invariant at birth, suitable for the next dense save and combining round. -/
theorem models_birth : (state₀).Models G₀ edgeID portID here₀ rfl (fieldWeight values)
    (output e p bin perm positive first q).table := by
  intro z x
  let y := extendWires G₀ here₀ z
  let ports := extendPorts G₀ here₀ x
  have hz : (fun u : Incident G₀ here₀ => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ here₀ => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have h := physical_read e p bin perm positive first q s a v edgeID portID position y ports values hvals
  change (state₀).value (fieldWeight values)
    (inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table here₀ (fun u => y u.val) (fun u => ports u.val) at h
  rw [hz,hx] at h
  exact h

/-- With any injective address numbering the canonical scalar lookup realizes the
paid table directly. Addresses outside the paid table may be supplied by other gadget families. -/
theorem models_numbered (number : e.Entry ↪ ℕ) (other : ℕ → K) :
    (physical e p bin perm positive first q s a v edgeID portID number).Models G₀ edgeID portID here₀ rfl
      (fieldWeight (Function.extend number e.entry other)) (output e p bin perm positive first q).table :=
  models_birth e p bin perm positive first q s a v edgeID portID number _ (number.injective.extend_apply _ _)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end
end
