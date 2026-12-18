module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G046
public import OAI.Grouped.G041
public import OAI.Fused.B0325
public import OAI.Grouped.G042
public import OAI.Grouped.G040
public import OAI.Grouped.G037
public import OAI.Grouped.G032
public import OAI.Grouped.G039
public import OAI.Grouped.G044
public import OAI.Grouped.G035
public import OAI.Grouped.G024
public import OAI.Fused.W0038
public import OAI.Compact.P103
public import OAI.Grouped.G045
public import OAI.Grouped.G026
public import OAI.Grouped.G018
public import OAI.Grouped.G034
public import OAI.Grouped.G033
public import OAI.Grouped.G029
public import OAI.Grouped.G027
public import OAI.Fused.W0030
public import OAI.Grouped.G022
public import OAI.Grouped.G038
public import OAI.Grouped.G036
public import OAI.Grouped.G017
public import OAI.Grouped.G008
public import OAI.Compact.P064
public import OAI.Fused.B0306
public import OAI.Grouped.G043
public import OAI.Grouped.G016
public import OAI.Grouped.G030

@[expose] public section

-- CLEAN MODULE OAI.Compact.P116
section


-- ORIGINAL MODULE OAI.Fused.W0055
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderRoom
section
/-! # Uniform startup and continuation addresses for the actual lead reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction.ProcessorSlots

/-- All four startup sources lie below the true serialized totals bank
whenever the true geometric workspace follows startup. -/
theorem Layout.reader_room (l : Layout) (A : StartupArena) {w u v gates pins : ℕ}
    (geometry : A.next ≤ l.cube.header.header) (indices : pins ≤ A.count)
    (packet : (6+3*gates+u)*w ≤ A.copied) (endFit : l.endAddress w u v gates < 2^w) :
    A.frame+30<2^w ∧ A.ibase+pins ≤ l.tallyBits ∧ A.hbase+pins ≤ l.tallyBits ∧
      A.dense+(6+3*gates+u)*w ≤ l.tallyBits := by
  have H : A.next ≤ l.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have start : A.next ≤ l.before.start := by
    have sep := l.cube.separated
    have upto : A.next ≤ l.cube.stop := by
      have pb : l.cube.pairBase ≤ l.cube.cellBank := by unfold CubeArena.Layout.cellBank; omega
      omega
    apply (upto.trans _).trans l.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have free : l.before.start ≤ l.after.fresh := by
    have before : l.before.start ≤ l.before.limit := by rw [l.before.footprint]; omega
    have between : l.before.limit ≤ l.after.start := by
      change l.before.limit ≤ l.before.limit+3*l.cube.cells+7*l.cube.cells+
        l.p.scratchStride*l.cube.cells+l.p.burstStride*l.cube.cells
      omega
    have after : l.after.start ≤ l.after.fresh := by rw [l.after.footprint]; omega
    exact before.trans (between.trans after)
  have next : A.next ≤ l.tallyBits := (start.trans free).trans (by
    unfold tallyBits DiagonalTallyAllocation.AfterTasks.localBase
    omega)
  have last : l.tallyBits < 2^w := by
    unfold endAddress entry valuation DiagonalResidueRAM.gateBase at endFit
    omega
  have dense : A.dense+A.copied ≤ A.next := by
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase
    omega
  have hI : A.ibase+pins ≤ A.next := by unfold StartupArena.next StartupArena.hbase; omega
  have hH : A.hbase+pins ≤ A.next := by unfold StartupArena.next; omega
  have f : A.frame+30 ≤ A.dense := by unfold StartupArena.dense; omega
  exact ⟨f.trans_lt ((Nat.le_add_right A.dense A.copied).trans dense |>.trans next |>.trans_lt last),
    hI.trans next,hH.trans next,((Nat.add_le_add_left packet A.dense).trans dense).trans next⟩

end RoutingISA.SignedTaskArena

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube

variable {dim b h K s n w : ℕ} {id : TableEntry dim b h K s → ℕ} {gen : Fragment IO}

/-- A positive team's actual selected completion reaches the same bank as
the chronological natural-column computation on its prepared input. -/
theorem finish_matches (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    {es t mt} (run : Runs S.pub (install gen n S.routines) (finishExpansion signedOccurrences)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es t mt) :
    (S.finish p ok).val.1=es ∧ (S.finish p ok).val.2.1=t ∧ (S.finish p ok).val.2.2=mt :=
  (S.finish p ok).property.unique_of_deterministic (by decide) run

end RoutingISA.Evaluator.PositiveTeam

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISACubeArenaGuardBoot
section
/-! # Recovering the real padding frame from the native public group prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Padding BorderVNP.Cube.Tally VPVNP.BurstRAM
open LocalRow

/-- The actual public group return supplies the chosen axis, both secondary
bank scalars and the full powers table. Its protected boot words survive
the two subsequent directory writers. These are the pre-transmission inputs
to `Layout.padding_published`. -/
theorem Layout.published_before_writers {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (B : Bootstrap w) (axis : Fin (a.n+1)) {raw : List Bool} {entry final : Memory w}
    {scheduled : ℕ → ℕ} (old : Fin 81 → Word w) (baseFields : B.old=a.extension old)
    (boot : BootPins pub f (B.extension a.header.d a.n a.header.blocks a.b a.h a.s) raw entry)
    (stat : B.stat a.header.d a.n a.header.blocks a.b a.h a.s = a.header)
    (room : a.stop < 2^w) (bankFit : bankWidth a.n a.b a.h a.K a.s < 2^w)
    (low : (pub 0).val+112 ≤ a.header.header)
    {owner : Fin a.header.d → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanned : a.ScannerWords (readings pub 0) f.team axis.val owner (readings pub) scheduled rows)
    (prefixWords : ∀ x < a.header.header, scheduled x = readings entry x)
    (controls : ℕ)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val controls axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings final)) :
    Published (arenaPointers a) B pub final f.team axis a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨_,_,_,_,_,_,power,gw,gt,ot,op,ph,_⟩ := a.group_order
  have headerLow := a.writer_order.1
  have keep (x : ℕ) (hx : x < a.pairDirectory) : readings final x = scheduled x :=
    (pair.outside x (Or.inl hx)).trans ((a.cellWriter _ controls axis).written_outside scheduled a.cells x
      (Or.inl (hx.trans_le ph)))
  constructor
  · exact (keep (readings pub 0) (by change (pub 0).val < _; omega)).trans scanned.teamID
  · intro j _
    have under : (pub 0).val+31+j.val < a.header.header := by have := j.isLt; omega
    apply Fin.ext
    exact (keep _ (by omega)).trans ((prefixWords _ under).trans (congrArg Fin.val (boot.extension j)))
  · intro j v hv
    rw [baseFields]
    exact arena_literal a old room bankFit j v hv
  · rw [stat]
    exact (keep _ (by omega)).trans scanned.chosen
  · refine ⟨f.dst,readings entry,?_⟩
    intro j hj
    rw [stat]
    obtain ⟨seven,eight⟩ := secondary_banks a.header a.n (selectorWidth a.n a.K a.h) f.dst (readings entry)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (keep _ (by omega)).trans (scanned.setup.blocks.trans seven.symm)
    · have e : j=8 := List.mem_singleton.mp hj
      subst j
      exact (keep _ (by omega)).trans (scanned.setup.bank.trans eight.symm)
  · refine ⟨readings entry,?_⟩
    have val : axis.val ≤ a.n := by have := axis.isLt; omega
    exact (keep (a.powerBase+axis.val) (by omega)).trans
      ((scanned.setup.powers axis.val val).trans (installed_power (readings entry) axis).symm)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepInputs
section
/-! # Actual signed evaluator preparation preserves the chosen reader's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows
open BorderVNP.FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- A startup word below both placement arrays and the emitted directory survives every epoch and publication, except the true row count. -/
theorem afterEpochs_word {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (floor x : ℕ)
    (low : floor ≤ fresh ∧ floor ≤ l.raw ∧ floor ≤ l.scratch ∧ floor ≤ base)
    (lo : x<floor) (ct : x≠(pub 0).val+9) :
    Packing.Directory.ISA.publish slotted (pub 0).val base rows x=pinMem x := by
  rw [Packing.Directory.ISA.publish,Function.update_of_ne ct,Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (by omega))]
  exact (Fin.ext (image.outside x (fun _ _ => by omega) (.inl (by omega)))).trans (geometry.preserved _ (by omega))

/-- The real epoch decoder, private-slot writer and raw directory publisher act
above the boot, gate and index banks except for the published raw row count. -/
theorem afterEpochs {o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {fresh dest clock : ℕ} {out : Fin o → ℕ} {es geom slotted}
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac r pinMem fresh dest clock out es t geom)
    (l : PrivatePlacement.Layout) (image : l.Image (readings geom) l.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row) (start : ReaderKept A entries pins boot pinMem pinMem)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (low : A.next ≤ fresh ∧ A.next ≤ l.raw ∧ A.next ≤ l.scratch ∧ A.next ≤ base) :
    ReaderKept A entries pins boot pinMem (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply start.advance
  intro x hx
  exact afterEpochs_word geometry l image base rows A.next x low (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide))

/-- The complete checked public route keeps every addressed low word except the published transmission count. -/
theorem afterRoute_word (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (x : ℕ) (under : x<a.header.header) (count : x≠(pub 0).val+13) : routed x=start x := by
  obtain ⟨hd,_,_,_,_,_,pw,gw,gt,ot,op,ph,hr⟩ := a.group_order
  rw [path _ (by omega)]
  apply Fin.ext
  exact (CubeArena.emitted_before_records emit pub preData shared gf gr x (by omega) count).trans
    ((pair.outside x (.inl (by change x<a.pairDirectory; omega))).trans
      (((a.cellWriter _ ctrl axis).written_outside scheduled a.cells x (.inl (by change x<a.hostDirectory; omega))).trans
        (group x under)))

/-- Low-memory readback of the actual checked public prefix, the installed cell
banks, pair-directory writer, both row emitters and complete returning route. -/
theorem afterRoute (a : CubeArena.Layout) (pub : Arg → Word w) (emit : Transmission.DataWriter.Layout)
    {g : SharedRows.Layout} {start preData preRoute routed : Memory w} {scheduled : ℕ → ℕ}
    (ctrl : ℕ) (axis : Fin (a.n+1)) (group : ∀ x < a.header.header, scheduled x=readings start x)
    (pair : PairDirectory.Image (a.pairWriter (pub 0).val)
      ((a.cellWriter (pub 0).val ctrl axis).written scheduled a.cells)
      (a.pairWriter (pub 0).val).count (readings preData))
    (shared : g.Emitted (readings (Transmission.DataWriter.publish emit pub preData)) (readings preRoute))
    (gf : g.frame=(pub 0).val) (gr : g.records=emit.output) (ar : emit.output=a.records)
    (path : ∀ x < a.records, routed x=preRoute x)
    (old : ReaderKept A entries pins boot pinMem start)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (floor : A.next ≤ a.header.header) : ReaderKept A entries pins boot pinMem routed := by
  apply old.advance
  intro x hx
  exact afterRoute_word a pub emit ctrl axis group pair shared gf gr ar path x
    ((hx.below packet index).trans_le floor) (frame ▸ hx.ne_field (by decide) (by decide))

/-- An address below all four control and host outputs survives every actual opening-suffix run, except the owned cell count. -/
theorem afterControls_word (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (floor x : ℕ) (low : x<floor)
    (away : x≠(pub 0).val+90)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → floor ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H floor) : mt x=m x := by
  have image : readings mt=H.image (pub 0).val (readings m) := ((OpenSuffix.run H ready).sound run).2
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply OpenSuffix.image_outside
  · dsimp only
    intro i hi side own; exact .inl (low.trans_le (host i hi side own))
  · exact .inl (low.trans_le tables.ranges)
  · exact .inl (low.trans_le tables.bundles)
  · have four := tables.four
    have six := tables.six
    have frameAt := ready.controlBase
    unfold CellControlRows.Layout.outputs
    omega

/-- The four output tables of the padding, host cable, bundle and control block
precede the report scan. The true cable destination of each owned endpoint is
above the reader's inputs. Only field 90 is published in the old frame. -/
theorem afterControls (H : OpenSuffix.Inputs) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r m es t mt} (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (run : Runs pub mac OpenSuffix.code r m es t mt) (old : ReaderKept A entries pins boot pinMem m)
    (frame : (pub 0).val=A.frame) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (host : let l := HostScatter.Layout.fromFrame (pub 0).val (readings m)
      ∀ i < l.count, ∀ side, l.Owned (readings m) i side → A.next ≤ l.dest (readings m) i side)
    (tables : OpenSuffix.AfterDeck H A.next) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterControls_word H ready run A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (by decide) (by decide)) host tables

/-- Every word below the receiving cells remains available after the true report guesses, except the sparse descriptor count. -/
theorem afterReports_word {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (x : ℕ) (lower : x<bank.bankStart) (ne : x≠l.frame+35) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply writes_outside
  intro store hs
  rw [prepareWrites,List.mem_append] at hs
  rcases hs with hc | hc
  · exact Or.inl (lower.trans_le (alloc.aboveBankStart store hc))
  · have eq := List.mem_singleton.mp hc
    subst store
    change x < l.frame+35 ∨ l.frame+35+1 ≤ x
    omega

/-- The actual report writes occupy each assigned cell or a later report bank;
their final one-word publication is at frame field 35. -/
theorem afterReports {pre : BeforeTasks} {post : AfterTasks} {bank : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {m mt : Memory w}
    (alloc : ReportAllocation pre post bank l cs q) (image : readings mt=applyWrites (readings m) (prepareWrites cs q))
    (old : ReaderKept A entries pins boot pinMem m) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count) (space : A.next ≤ bank.bankStart) :
    ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterReports_word alloc image x ((hx.below packet index).trans_le space)
    (frame ▸ hx.ne_field (k:=35) (by decide) (by decide))

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedReaderKeepPackets
section
/-! # The row and gate operands through owned rows, sparse exterior and typed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks BorderVNP.FiniteEvaluator
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- The fixed cube installer and genuine owned traversal retain every earlier word apart from the physical vertex count. -/
theorem afterOwned_word (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (x : ℕ) (low : x<actual ∧ x<a.stop) (ne : x≠l.frame+46) : final x=before x := by
  rw [CubeTriple.native_return_low P run x low.1 ne]
  apply Fin.ext
  change readings installed x=readings before x
  rw [image,a.constants_before f id (readings before) low.2]

/-- The genuine constant installer and an arbitrary returning owned traversal leave
the reader's ordinary controls and both pin arrays in place. The owned traversal
writes its result count at frame 46. -/
theorem afterOwned (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (old : ReaderKept A entries pins boot pinMem before) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (bounds : A.next ≤ actual ∧ A.next ≤ a.stop) : ReaderKept A entries pins boot pinMem final := by
  apply old.advance
  intro x hx
  have low := hx.below packet index
  exact afterOwned_word a f id image P run x ⟨low.trans_le bounds.1,low.trans_le bounds.2⟩
    (frame ▸ hx.ne_field (k:=46) (by decide) (by decide))

/-- The native task-row publisher and supplemental descriptor splice retain all lower words except the owned-cell count. -/
theorem afterSupplement_word {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (floor x : ℕ) (lo : x<floor) (ne : x≠rows.frame+90)
    (reserved : floor ≤ rows.calls ∧ floor ≤ rows.tasks ∧ floor ≤ rows.sorted ∧ floor ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    written m₁ (fun i => (owned i).cell) count x=m x := by
  intro owned count
  apply (preserve m₁ _ (i:=0) (Nat.zero_le count) x ?_).trans
  · apply Fin.ext
    change readings m₁ x=readings m x
    rw [image,task_published_outside _ _ x]
    change ¬((rows.tasks ≤ x ∧ x < rows.tasks+7*rows.cells) ∨
      (∃ c < rows.cells, x=rows.calls+3*c) ∨ x=rows.frame+90)
    rintro (⟨h,_⟩ | ⟨c,_,eq⟩ | eq) <;> omega
  · intro i _ hi
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows (readings m) placed geom extra room hi span
    change x≠(owned i).layout.merged ∧ (x<(owned i).layout.tail ∨ (owned i).layout.tail+12 ≤ x)
    change (owned i).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned i).layout.tail at tail
    omega

/-- The owned-row header and supplemental splice preserve the earlier advice and
indexes before exterior compression. They only alter high task, merged-count
and sorted descriptor tables, plus frame field 90. -/
theorem afterSupplement {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (old : ReaderKept A entries pins boot pinMem m) (frame : rows.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    ReaderKept A entries pins boot pinMem (written m₁ (fun i => (owned i).cell) count) := by
  intro owned count
  apply old.advance
  intro x hx
  exact afterSupplement_word rows m m₁ placed geom extra room image span A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (k:=90) (by decide) (by decide)) reserved

/-- All words below the sparse exterior compressor’s three output banks survive its exact write image. -/
theorem afterSparse_word (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (floor x : ℕ) (low : x<floor) (room : floor ≤ l.compact ∧ floor ≤ l.tasks ∧ floor ≤ l.counts) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le l.count) x
  intro i _ _
  simp only [SparseExterior.Owned.Outside,SparseExterior.Owned.dest]
  exact ⟨Or.inl (by omega),by omega,by omega,by omega⟩

/-- The real sparse exterior compressor only writes inside the per-cell byte
banks, two high task columns and the per-cell counts. -/
theorem afterSparse (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (old : ReaderKept A entries pins boot pinMem m)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterSparse_word l owned image A.next x (hx.below packet index) room

/-- The true typed argument writer and every private call retain each addressed word below the call directory. -/
theorem afterTypedCalls_word (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (x : ℕ) (low : x<l.calls) : mf x=m x := by
  rw [CellDispatch.memory_after_owned_calls called]
  apply TypedBatch.preserve m tasks (i:=0) (Nat.zero_le _) x
  intro i _ hi
  exact TypedTaskBuilder.below l oldTable ar hi (by have := ar.calls; omega) (Or.inl low)

/-- Both the typed field packer and all possible private-call returns preserve
the lower words. This applies to the newly compressed exterior tasks as well. -/
theorem afterTypedCalls (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.calls) : ReaderKept A entries pins boot pinMem mf := by
  apply old.advance
  intro x hx
  exact afterTypedCalls_word l oldTable ar called x ((hx.below packet index).trans_le room)

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockReports
section
/-! # The clock of an arbitrary native report choice

The report input is measured before its private choices. Its count fields
occupy the public geometry array, its original sidecar descriptions are
delivered by the real incoming bits, and each expanded occurrence uses a
distinct original power slot. These same quantities charge every returning
choice of count and use bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports BorderVNP.Cube.TeamRowClock



private theorem bundleTicks_tape (l : ReportLayout) (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle)
    (q : LocalReportCursor) : bundleTicks l (tapeBundles a p bs) q=bundleTicks l bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    change 1+b.cost l q+bundleTicks l (tapeBundles a (p+b.useCount) bs) (q.advance b)=_
    rw [ih]
    rfl

theorem bundleCursor_tape (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : ReportCursor) :
    (tapeBundles a p bs).foldl ReportCursor.afterBundle q=bs.foldl ReportCursor.afterBundle q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih => exact ih (p+b.useCount) (q.afterBundle b)

/-- Changing only the count and use bits leaves each native report loop's
instruction allowance unchanged, including its cursor for the next cell. -/
theorem cellTicks_tape {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l)) (q : ReportCursor) :
    cellTicks (tapeCells a p cs) q=cellTicks cs q := by
  induction cs generalizing p q with
  | nil => rfl
  | cons c cs ih =>
    have after : (c.withTape a p).after q=c.after q := bundleCursor_tape ..
    have work : (c.withTape a p).work q=c.work q := by
      unfold ReportCell.work ReportCell.prefixCost
      simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth]
      change _+(c.countFrame q).cost .count+bundleTicks l (tapeBundles a (p+l.gadgets*l.countWidth) c.bundles)
        (c.localStart q)+_+_ = _
      rw [bundleTicks_tape]
    simp only [tapeCells,cellTicks,work,after,ih]

/-- Every actual native report return fits the original report array's
instruction count, independent of the values read from its private tape. -/
theorem report_return_original {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s m} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (x : Returns prepareCellReports pub mac s m) :
    traceCost x.val.1 ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots := by
  let tape := (reportReturnEquiv seed mac s).symm x
  have bound := (reportReturnEquiv_spec seed mac s tape).2.1
  simpa only [tape,Equiv.apply_symm_apply,cellsOfTape,cellTicks_tape] using bound

/-- Charge the actual returning trace by the disjoint source description
bits, the true report-field capacities, and the individually indexed
original weighted uses. These source bounds hold before its tape is chosen. -/
theorem report_return_charge {A : Type} [Fintype A] {w C count p R H B X description : ℕ}
    {l : ReportLayout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m}
    (owner : Fin C → ℕ) (team : ℕ) (order : Fin count ≃ {c : Fin C // owner c=team})
    (r : Fin C → ReportCell l) (recv : A → Fin C) (incoming : A → ℕ)
    (load : assignedSum (owner ∘ recv) team incoming ≤ X)
    (bundles : BitDelivery (fun j : (c : Fin C) × Fin (r c).bundles.length => j.1) (fun _ => description) recv incoming)
    (original : ((c : {c : Fin C // owner c=team}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    (publicCounts : count*(l.gadgets+l.gadgets*l.countWidth) ≤ 2^p) (positive : 1 ≤ description)
    (q : ReportCursor) :
    let cs := List.ofFn (fun i => r (order i).val)
    PreparedReportInput pub m cs q description → ∀ x : Returns prepareCellReports pub mac s m,
    traceCost x.val.1 ≤ 54+79*count+105*2^p+516*X+131*(R*(H*B)) := by
  intro cs seed x
  let a : ℕ → Bool := fun _ => false
  have sized := original_team_le (tapeCells a 0 cs) q l.headers (readings m) (seed.inputs a)
  simp only [teamOriginal,tape_map a (fun c => originalFields c.bundles) (fun _ _ => tapeOriginal ..) cs 0,
    tape_map a (fun c => c.bundles.length) (fun _ _ => tapeBundles_length ..) cs 0] at sized
  change teamOriginal cs*(l.fieldWidth+1) ≤ 2*(description+1)*(cs.map (fun c => c.bundles.length)).sum at sized
  have del := (bundles.ordinal_load (fun c => (r c).bundles.length) description owner team).trans load
  have reindex := report_sum owner team order r (fun c => c.bundles.length)
  change (cs.map (fun c => c.bundles.length)).sum=assignedSum owner team (fun c => (r c).bundles.length) at reindex
  rw [←reindex] at del
  have one := Nat.le_mul_of_pos_left (cs.map (fun c => c.bundles.length)).sum positive
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at sized
  have originals : teamOriginal cs*(l.fieldWidth+1) ≤ 4*X := by omega
  have corr := report_sum owner team order r (fun c => weightedCopies c.bundles)
  change teamWeighted cs=_ at corr
  have powers := corr.trans_le (owned_use_le owner team (fun c => (r c).bundles) original)
  have seen := reportReturnEquiv_clock seed mac s ((reportReturnEquiv seed mac s).symm x)
  simp only [Equiv.apply_symm_apply,show cs.length=count from List.length_ofFn] at seen
  have digits : (105*l.gadgets+16*(l.gadgets*l.countWidth))*count ≤ 105*2^p := by
    apply le_trans _ (Nat.mul_le_mul_left 105 publicCounts)
    calc
      _ ≤ (105*(l.gadgets+l.gadgets*l.countWidth))*count := Nat.mul_le_mul_right count (by omega)
      _ = _ := by ring
  nlinarith only [seen,originals,powers,digits]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASparseReportSources
section
/-! # Actual sparse report sources and the native cell clock

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

theorem originalInputs {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w} {m}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub m cs q description) :
    cellInputs w description cs q l.headers (readings m) := by
  let original : ReportAssignments cs := ⟨cs,rfl⟩
  let tape := (reportAssignmentEquiv cs).symm original
  have same : cellsOfTape cs tape=cs := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply original)
  rw [←same]
  exact seed.inputs _

section Cells

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}

set_option quotPrecheck false

/-- Read a cell's owner word at its selected product label. -/
def scheduledCellOwner (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d)
    (label : Fin a.cells → Label (a.n+1) a.header.d) (assigned : ℕ → ℕ) (c : Fin a.cells) :=
  assigned (a.ownerBase+(label c D.1).val)

/-- Physical source data for the sparse writer and report emitter on a single
native path. The exterior spans refer to the real fragment emitter's stream,
and the ordinal in the sparse and typed task rows is the builder's global cell. -/
structure SparseReportSources (Site E I P : Type) [Fintype P] {A : Type}
    (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d) (label : Fin a.cells → Label (a.n+1) a.header.d)
    (recv : A → Fin a.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ) (team description p d R H B : ℕ)
    {pub : Arg → Word w} {m : Memory w} (src : SparseCallInput pub m)
    (f : FragmentRows.Layout) (bank : ℕ → ℕ) (l : CellControlRows.Layout) (mem : ℕ → ℕ) where
  /-- Dimension of the sewn network. -/
  z : ℕ
  /-- Number of Boolean lanes in each sewn exterior block. -/
  bits : P → ℕ
  /-- Sewn network for the sampled public history. -/
  network : Network z P bits
  /-- Receiving cell for every attained site. -/
  host : network.Site → Fin a.cells
  /-- Capacity of the numbered sewn edge directory. -/
  ne : ℕ
  /-- Capacity of the exterior port directory. -/
  np : ℕ
  /-- Number of crossing cables in the attained network. -/
  nc : ℕ
  /-- Sewn edge ordinal used by the fragment emitter. -/
  edgeID : network.Edge ↪ Fin ne
  /-- Physical port ordinal used by the fragment emitter. -/
  portID : P ↪ Fin np
  /-- The selected order of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin nc
  cables : CableRows network host edgeID portID f.host bank
  /-- Physical cell and width of each transmitted directory row. -/
  installed : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin a.cells → ℕ) recv incoming
  capacity : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair ≤ a.header.blocks*(a.h*a.b)
  /-- Sparse call task indexed by global cell. -/
  cells : ℕ → SparseExterior.Owned
  /-- Original opaque sources and public geometry of each cell. -/
  places : ℕ → Placed Site
  /-- Position of the geometry suffix in the task packet. -/
  geometry : ℕ → ℕ
  /-- Native source-weight bindings appended to the directory. -/
  extra : ℕ → List Record
  cellCount : l.cells=a.cells
  teamID : l.team=team
  count : src.count=l.before mem l.cells
  sparseCount : src.layout.count=l.before mem l.cells
  /-- Supplied bit at each addressed receiving slot. -/
  data : ℕ → ℕ → Bool
  spans : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.spans=Diagonal.ExternalSew.Fragments.spans (f.stream bank) data c.val
  ordered : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → SparseExterior.Ordered (cells c.val).field.width 0 (cells c.val).field.spans
  width : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.width<2^w
  /-- Size of the static site rectangle. -/
  sites : ℕ
  /-- Live public geometry template for the attained history. -/
  template : LiveWords.Template E I Site sites (a.cells+1)
  /-- Cell field of each native site row. -/
  site : Fin sites → Fin (a.cells+1)
  /-- Value of a public expression in the current geometry branch. -/
  arg : E → ℕ
  /-- Values of the sparse fields in each static site row. -/
  fields : Fin sites → I → ℕ
  shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg fields)
  publicRoom : (a.cells+1)+template.atoms.length+(a.cells+1) ≤ 2^p
  descriptorRoom : (a.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cells+1) ≤ 2^d
  /-- Native width and cell-header layout of the report scanner. -/
  layout : ReportLayout
  /-- Proposed counts and individual uses indexed by global cell. -/
  reports : Fin a.cells → ReportCell layout
  /-- Local cursor for constructing the source-weight bindings. -/
  cursor : Fin a.cells → LocalReportCursor
  /-- Address of the first bundle header in each cell. -/
  bundleBase : Fin a.cells → ℕ
  /-- Actual RAM words used to authenticate original bundle records. -/
  memory : Fin a.cells → ℕ → ℕ
  reportCount : ∀ c : Fin a.cells, (places c.val).reports.length=layout.gadgets
  digits : ∀ c : Fin a.cells, ∀ v ∈ (places c.val).reports, v.length=layout.countWidth
  tails : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.tail.length=(reports c).tailWidth
  /-- Disjoint delivered bit positions for the original opaque boxes. -/
  hidden : BitDelivery (fun j : (c : Fin a.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
    (fun _ => description) recv incoming
  /-- Disjoint delivered bit positions for the original bundle descriptions. -/
  bundles : BitDelivery (fun j : (c : Fin a.cells) × Fin (reports c).bundles.length => j.1)
    (fun _ => description) recv incoming
  frameCount : (CellDispatch.Frame.ofMemory pub src.compressed).count=a.cells
  body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j, (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description
  owners : ∀ c : Fin a.cells, l.owner mem c.val=scheduledCellOwner a D label assigned c
  binding : ∀ c, scheduledCellOwner a D label assigned c=team → extra c.val=bindingRows (reports c).bundles (cursor c)
  bundleInput : ∀ c, scheduledCellOwner a D label assigned c=team → bundleInputs w layout description (reports c).bundles (cursor c) (bundleBase c) (memory c)
  /-- Original team, parameter and binary place of every issued use position. -/
  original : ((c : {c : Fin a.cells // scheduledCellOwner a D label assigned c=team}) × UsePositions (reports c.val).bundles) ↪
    Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B
  sparseRows : src.owned=fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
  typedRows : src.tasks=fun i => (SparseExterior.supplementalRow l mem src.layout cells places geometry extra i).typed

variable {assigned orig : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

local notation "weights" => LocalRow.weightLayout a (pub 0).val D.1.val
local notation "teams" => LocalRow.teamLayout a r

omit [Fintype A] in
/-- Charge each visited real cell to the full public sort and descriptor sort,
including the sentinel position allocated in both physical tables. -/
theorem SparseReportSources.geometryCounts (owner : Fin a.cells → ℕ) (u : ℕ) :
    assignedSum owner u (fun c => ((S.places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner u (fun c => (S.places c.val).boxes.length+6) ≤ 2^d :=
  TypedBatch.real_geometry_counts_of_footprint S.template S.site S.arg S.fields S.places S.shape S.publicRoom S.descriptorRoom owner u

include S in
omit [Fintype A] in
/-- The physical public sort reserves both boundaries of each allocated cell. -/
theorem SparseReportSources.cellFit : a.cells≤2^p := by
  have fit := S.publicRoom
  omega

/-- The report rows in the same compact order as the sparse and typed arguments. -/
noncomputable def SparseReportSources.reportRows :=
  List.ofFn fun i => S.reports (SparseExterior.programOrder l mem (scheduledCellOwner a D label assigned) team.val S.cellCount S.teamID S.owners i).val

/-- Charge the native compressed initializer, its probes and the original
report loops from the shared schedule, public geometry and delivered site records. -/
theorem SparseReportSources.charge {X : ℕ} (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (hw : 0<w) (positive : 1 ≤ description) (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    {reportMem : Memory w} {q : ReportCursor} (seed : PreparedReportInput pub reportMem S.reportRows q description)
    (final : Memory w) :
    sparseCallTicks src.layout src.owned src.tasks (CellDispatch.Frame.ofMemory pub src.compressed) final src.count+
      (prepareSetup.slots+cellTicks S.reportRows q+(writeFrame 32 60 61 35).slots) ≤ cellWork w (2^p+2^d) (R*(H*B)) X := by
  have stored (i : ℕ) (hi : i<l.before mem l.cells) :
      (SparseExterior.supplementalRow l mem src.layout S.cells S.places S.geometry S.extra i).typed.cell.Stored src.compressed := by
    have st := (src.typed.stored i (S.count ▸ hi)).2
    rwa [S.typedRows] at st
  have localLoad := ((TeamBudget.Layout.mk (r+1) X a.teamTotals).passes_iff_rational assigned).mp pass |>.1 team.val team.isLt
  rw [S.sparseRows,S.typedRows,S.count]
  exact SparseExterior.programCharge_le schedule image team X w description hw positive localLoad
    S.network S.host S.edgeID S.portID S.order f.host bank (fun c => bank (f.supplied+c)) ((List.range f.count).map (f.row bank))
    S.data S.cables S.installed S.capacity l mem src.layout S.cells S.places S.geometry S.extra S.cellCount S.teamID S.sparseCount
    S.spans S.ordered S.width S.template S.site S.arg S.fields S.shape p d S.publicRoom S.descriptorRoom S.layout S.reports
    S.cursor S.bundleBase S.memory S.reportCount S.digits S.tails S.hidden S.bundles pub src.compressed final S.frameCount stored
    S.body R H B q S.layout.headers (readings reportMem) S.owners S.binding S.bundleInput S.original (originalInputs seed)

end Cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockInputVisits
section
/-! # The signed input window at its actual native returns

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem inputTicks_le {c o k r a probes fixed cables cableBound cube bundles bundleCells controlCells global
    bundleSetup controlSetup controlStep controlFinish taskSetup taskStep fr desc sparse reports cells : ℕ}
    (constant : c ≤ fixed)
    (control : o+k ≤ 82*cables+cube+(bundleSetup+16*bundleCells+30*bundles+1)+
      (controlSetup+controlCells*controlStep+1+controlFinish))
    (report : r ≤ reports) (args : a+probes ≤ fr+(taskSetup+controlCells*taskStep+2)+sparse)
    (fragment : fr ≤ 32*desc) (cell : sparse+reports ≤ cells)
    (cableFit : cables ≤ cableBound) (bundleFit : bundleCells ≤ global) (controlFit : controlCells=global) :
    c+(o+(k+(r+a)))+probes ≤ fixed+(bundleSetup+16*global+30*bundles+1+
      (controlSetup+global*controlStep+1+controlFinish+(taskSetup+global*taskStep+2)))+32*desc+
      (82*cableBound+cube)+cells := by
  subst global
  omega

section Inputs

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w r X width p d R H B description : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "owned" => TeamRows.ownedGroups a.n a.b a.h a.K a.s

/-- The five successive native returns following the completed routing passes. -/
abbrev InputVisits (id : TableEntry a.n a.b a.h a.K a.s → ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ c : Returns (CubeConstants.install id) pub mac s m,
  Σ o : Returns owned pub mac c.val.2.1 c.val.2.2,
  Σ d : Returns SignedPrep.controls pub mac o.val.2.1 o.val.2.2,
  Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2,
    Returns SignedPrep.arguments pub mac r.val.2.1 r.val.2.2

/-- The physical data and charge at the named input cuts. Naming the family
allows transport from the inverse of the seven-stage execution to an explicit
visited tuple without reindexing individual memory-dependent arrays. -/
def InputVisitCost (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m)
    (v : InputVisits (a:=a) id pub mac s m) : Prop :=
    let constantsMem := v.1.val.2.2
    let ownedMem := v.2.1.val.2.2
    let reportMem := v.2.2.1.val.2.2
    let argumentMem := v.2.2.2.1.val.2.2
    let args := (argumentVisitsEquiv pub mac v.2.2.2.1.val.2.1 argumentMem).symm v.2.2.2.2
    let host := HostScatter.Layout.fromFrame head (readings ownedMem)
    let pad := Padding.Layout.fromFrame head (readings ownedMem)
    a.ScannerWords head team.val D.1.val owner (readings pub) (readings constantsMem) D.2 →
    LocalReceived a head team.val D owner constantsMem →
    ∀ used : ℕ → ℕ, Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings ownedMem) used
      a.header.blocks a.b a.h a.K a.s →
    host.team=team.val → host.ScheduledCables (readings ownedMem) (a.header.blocks*(a.h*a.b)) D.1 owner →
    host.count ≤ desc.cableCount →
    ∀ L : BorderVNP.FiniteEvaluator.OpenSuffix.Inputs, Ready L head (readings ownedMem) w → L.bundles.cells ≤ a.cells →
    ∀ fr : FragmentDirectoryInput pub argumentMem, fr.layout.host.count ≤ desc.cableCount →
    fr.layout.count ≤ desc.deliveryCount → fr.layout.cells ≤ desc.cells →
    L.control.toLayout.Fields (readings args.1.val.2.2) → L.control.toLayout.Room (readings args.1.val.2.2) w →
    ∀ (src : SparseCallInput pub args.2.1.val.2.2)
      (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B
        src fr.layout (readings argumentMem) L.control (readings args.1.val.2.2))
      (q : ReportCursor), PreparedReportInput pub reportMem S.reportRows q description →
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤
        (CubeConstants.install id).slots+argumentDirectory a.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1))+cellWork w (2^p+2^d) (R*(H*B)) X

set_option maxHeartbeats 2000000 in
/-- Charge every returning signed input and all private argument probes in its
actual final directory. All layout and delivery conditions refer to the native
cut memories of this return. The next private call may still reject. -/
theorem signedInputs_source_charge (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0<a.h*a.b) (alphabet : 0<a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m) :
    InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=team) (X:=X) (width:=width)
      (p:=p) (d:=d) (R:=R) (H:=H) (B:=B) (description:=description) (label:=label) (recv:=recv)
      (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
      ((SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x) := by
  let v := (SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x
  unfold InputVisitCost
  intro constantsMem ownedMem reportMem argumentMem args host pad words views used tails teamID cables hostCount
    L ready bundleCount fr frCables frRows frCells builderFields builderRoom src S q seed
  have constant := constants_charge id v.1.property
  have control := (ownedControls_charge (width:=width) copies room words views schedule image positive alphabet pass used
    tails teamID cables L ready v.2.1.property v.2.2.1.property).1
  have report := report_return_original seed v.2.2.2.1
  have argCost := arguments_source_charge v.2.2.2.2 fr L.control.toLayout ready.controlBase.symm builderFields builderRoom src
  have fragment := fragmentDirectory_le fr.layout (readings argumentMem) desc before z axes weights teams frCables frRows frCells
  have cell := S.charge schedule image hw descPositive pass seed v.2.2.2.2.val.2.2
  have vals := SignedPrep.inputVisitsEquiv_val id pub mac owned v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change (SignedPrep.inputVisitsEquiv id pub mac owned s m v).val=_ at vals
  rw [show SignedPrep.inputVisitsEquiv id pub mac owned s m v=x from Equiv.apply_symm_apply ..] at vals
  rw [vals]
  simp only [Transmission.cost_append]
  exact inputTicks_le constant control report argCost fragment cell hostCount bundleCount S.cellCount

end Inputs

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSupportedPostSources
section
/-! # Charged subtotal records in the positive branch's actual compact task order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

variable {Site E I A P : Type} [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}
    {assigned : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

/-- The two tally scans use the published count fields and the original
power slots owned by this team, on its native compact report array. -/
theorem SparseReportSources.finish_sizes :
    S.reportRows.length*(S.layout.gadgets+S.layout.gadgets*S.layout.countWidth) ≤ 2^p+2^d ∧
      teamWeighted S.reportRows ≤ R*(H*B) := by
  let owner := scheduledCellOwner a D label assigned
  let order := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  have loads := S.geometryCounts owner team.val
  have count := count_public_capacity owner team.val order S.layout (fun c => S.places c.val) S.reportCount S.digits loads.1
  have size : S.reportRows.length=l.before mem l.cells := List.length_ofFn
  have cost := owned_use_le owner team.val (fun c => (S.reports c).bundles) S.original
  have total := report_sum owner team.val order S.reports (fun c => weightedCopies c.bundles)
  change teamWeighted S.reportRows = _ at total
  exact ⟨size ▸ count.trans (Nat.le_add_right ..),total.trans_le cost⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section
/-! # Reindexing a physical stage's occupied rows and histogram wires for the named history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

/-- The occupied cable directory and the raw table stored at one layer. -/
noncomputable abbrev Pins {D : ℕ} (S : Finset (HyperbolicHost (Cube D))) (l V E w : ℕ) :=
  Fin E ⊕ Raw (ProductSlots (Fintype.card (Cube D)) l ⊕ ↥S) V E w w

/-- Express the same native row pin using its schedule's level, catalog and rectangle sizes. -/
def outputPin {D V E V' E' l l' w : ℕ} {S S' : Finset (HyperbolicHost (Cube D))}
    (hl : l'=l) (hs : S'=S) (hv : V'=V) (he : E'=E) : Pins S' l' V' E' w → Pins S l V E w := by
  cases hl; cases hs; cases hv; cases he
  exact id

/-- Store the literal site and cable numbers in the equal schedule rectangle. -/
def directoryAt {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E) :
    Directory pack V' E' := by cases hv; cases he; exact dir

/-- The numeric public site address is preserved by a rectangle cast. -/
theorem directoryAt_site {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (v : pack.pack.layout.Site) : ((directoryAt hv he dir).sites v).val = (dir.sites v).val := by
  cases hv; cases he; rfl

/-- Reindexing to the scheduled dimensions retains every numerical cable row. -/
theorem directoryAt_cable {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (z : pack.pack.layout.Edge) : ((directoryAt hv he dir).cables z).val = (dir.cables z).val := by
  cases hv; cases he; rfl

/-- Dense save reads the same physical row data after the source path's
depth, catalog and rectangle equalities. -/
theorem directoryAt_reads {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {pack : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (y : Pins S l V E w → Bool) (h : dir.dense.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).dense.Reads S' (segmentField (factorEnum D) S' rfl)
      (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact h

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- Relabel the physical guesses and stored rows by their scheduled public
pins. The selected physical computation and guard share their original gates. -/
noncomputable def scheduled (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    Frame (X ⊕ G) (T' ⊕ Unit) :=
  (f.subst (Frame.initial (Sum.map id guess))).select (Sum.map out id)

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenPublicNamedOperands
section
/-! # Installing the selected numerical population and geometry on the same named child states -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_operands_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (O : Operands (Fin k × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (k*E) w)
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      O.OnStage e stage (parallelName fun i => (child i).names.sites) slot ((seedLevel level).trans seed) oldWords ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,operands,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,operands,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.ShortenEnrichedNode
section
/-!
# Scheduled named-state form of the actual selected combining circuit

The occupied site/cable input and the output use the depth and catalog of
their own schedule level. Equality of public depths and rectangle dimensions
identifies the literal serializer rows. The physical guard and the saved
directory refer to the stage selected from the exact assigned child bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourceTemplate

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Hecke Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicDenseReceipt Shortening.PublicParallel
open Shortening.PreparedBins Shortening.StaticRows BankCircuit NamedKernel
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u v
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {P : Type} {bits : P → ℕ}

/-- A single exact physical stage on canonical named state pins at arbitrary
scheduled levels. All child arrays and directories are supplied literally. -/
def NodeRun {old lev k V E V' E' w : ℕ} (hold : old = lev+2*src.word)
    (hk : 0 < k) (S' : Finset (HyperbolicHost (Cube D))) (widthCap : ℕ)
    (f : Frame ((Fin k × Pins S (old+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (Pins S' (lev+1) V' E' w ⊕ Unit)) : Prop :=
  ∃ seeds : ℕ, ∃ seed : Seed src.bins lev ≃ Fin seeds,
  ∃ O : Operands (Fin k × Pins S (old+1) V E w) (Seed src.bins lev) D (k*E) w,
    O.keyBits = operandBits D src.bins.Bin lev ∧ O.frame.size ≤ f.size ∧
  ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K old V E (Pins S (old+1) V E w) Extra),
    (∀ i, Catalog.PlacedAt S h (child i).placed) →
    (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
    (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × Pins S (old+1) V E w => (child z.1).words z.2
    let before : CableSlots (raw input) := ⟨k*E,parallelName fun i => (child i).names.cables⟩
    ∃ (sel : src.SelectionAt hold input hk) (s : Stage m src.bins.Bin lev input)
      (dir : ∀ hist : s.Index e, Directory (s.result e hist) V' E'),
      src.ReceiptAt hold input hk sel before s ∧
      (∀ hist v,
        ((dir hist).sites v).val = (siteRows e s.input (parallelName fun i => (child i).names.sites) seed.toEmbedding v).val) ∧
      (∀ hist z, ((dir hist).cables z).val = s.cableNumber e seed.toEmbedding hist z) ∧
      O.OnStage e s (parallelName fun i => (child i).names.sites) before.number seed oldWords ∧
      ∃ room : ∀ a, s.matched a < 2^w,
      (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
      ∀ hist : s.Index e, (dir hist).dense.Reads S' (segmentField (factorEnum D) S' rfl)
        (f.eval (Sum.elim oldWords (NamedReceipt.word s room hist)) ∘ Sum.inl)

/-- Install the actual compiled receipt on canonical named pins. It uses the
native stage's exact number of gates and accepts exactly the same word tuples. -/
theorem node_from_native {lev d k V E seeds w widthCap : ℕ} (hm : 0 < m) (hk : 0 < k)
    (level : lev+1=d+2*src.word) (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    {S' : Finset (HyperbolicHost (Cube D))} (hs : S'=src.bins.successorSites src.word e)
    {V' E' : ℕ} (hv : V'=siteCapacity e (k*V) seeds) (he : E'=edgeCapacity e (k*E) seeds)
    (fits : k*widthCap < 2^w)
    (f : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (O : Operands (Fin k × Pins S (lev+2*src.word+1) V E w) (Seed src.bins lev) D (k*E) w)
    (keySize : O.keyBits = operandBits D src.bins.Bin lev) (work : O.frame.size ≤ f.size)
    (native : ∀ {Extra : Type v} (child : Fin k → NamedState D P bits K (lev+2*src.word) V E
        (Pins S (lev+2*src.word+1) V E w) Extra), (∀ i, Catalog.PlacedAt S h (child i).placed) →
      (∀ i, (child i).names.Reads S (segmentField (factorEnum D) S rfl) (child i).words) →
      (∀ i, (∑ a, (child i).placed.pack.layout.width a) ≤ widthCap) →
      OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
        (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f) :
    ∃ f' : Frame ((Fin k × Pins S (lev+2*src.word+1) V E w) ⊕ Words (Seed src.bins lev) e.count w)
        (Pins S' (lev+1) V' E' w ⊕ Unit),
      f'.size = f.size ∧ NodeRun.{u,v} (P := P) (bits := bits) src rfl hk S' widthCap f' := by
  let back := outputPin (w := w) level hs hv he
  let kernel := scheduled f id back
  refine ⟨kernel,scheduled_size f id back,?_⟩
  refine ⟨seeds,(seedLevel level).trans seed,O,keySize,work.trans_eq (scheduled_size f id back).symm,?_⟩
  intro Extra child prep ready cap
  obtain ⟨sel,s,dir,receipt,sites,cables,operands,room,guard,next⟩ := NamedReceipt.install_operands_at_named src hm level hk seed child O f
    (native child prep ready cap) widthCap cap fits
  let oldWords := fun z : Fin k × Pins S (lev+2*src.word+1) V E w => (child z.1).words z.2
  refine ⟨sel,s,fun q => directoryAt hv he (dir q),receipt,?_,?_,operands,room,?_,?_⟩
  · intro hist v
    exact (directoryAt_site hv he (dir hist) v).trans (congrArg (fun rows => (rows v).val) (sites hist))
  · intro hist z
    exact (directoryAt_cable hv he (dir hist) z).trans (cables hist z)
  · intro z
    have hx : kernel.eval (Sum.elim oldWords z) (.inr ()) = f.eval (Sum.elim oldWords z) (.inr ()) :=
      congrFun (scheduled_eval f id back oldWords z) (.inr ())
    rw [hx]
    exact guard z
  · intro hist
    let z := NamedReceipt.word s room hist
    let data := f.eval (Sum.elim oldWords z) ∘ Sum.inl
    have bitsOut : kernel.eval (Sum.elim oldWords z) ∘ Sum.inl = data ∘ back := by
      funext j
      exact congrFun (scheduled_eval f id back oldWords z) (.inl j)
    rw [bitsOut]
    exact directoryAt_reads level hs hv he (dir hist) data (next hist).1

end PackedHistoryCircuit.Normalized.SourceTemplate

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0056
section


-- SOURCE OAI.Computability.BorderVNP.TeamSiteTimedScaleData
section
/-! # The manuscript's literal, exterior and native rows for the timed signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- The actual parser header pins the logical block, burst and team cutoff to their
paper values. Its free portion follows the real trusted-clock executable prefix. -/
noncomputable def scaleData (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool) :
    SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n) :=
  ⟨pub,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,regs,advice,free⟩

/-- Every processor reads two full literal fields and one directed exterior field for
each other team. The size bound is independent of their chosen bits. -/
theorem scaleInput (S : SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n))
    {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    ((G.processorFields u pin ext ib hb sb).row j).length ≤ 3*block ξ n := by
  intro G
  apply ((G.processorFields u pin ext ib hb sb).row_length j).trans_le
  let lit := entryLiteral (machine P lib mark) (w+1) n (prefixCapacity teams args reg w n+1+freeWidth (machine P lib mark) α args reg teams w n)
  change lit + ((other+1)-1)*link ξ (other+1) n + lit ≤ 3*block ξ n
  have hl : lit = literal α n := geo.literalSize
  rw [Nat.add_sub_cancel,hl]
  exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by omega) ▸ geo.localInput

/-- One native signed execution value per team uses the true initial row bits,
the original private instruction tables with the exact `n^25` cutoff, and its
actual finite-PC start. -/
noncomputable def scaleMachine (pub : Fin args → Word w) (regs : Fin reg → Word w) (rows : Fin teams → List Bool) :
    MachineInput w (TeamOpcode.State w pc reg) :=
  ⟨P.fetch pub (macros lib (n^25+1)),⟨P.base.entry,regs⟩,(List.ofFn rows).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn rows).flatten⟩

/-- Exact signed contraction on the real trusted processor at a fixed admissible scale,
for every external pin and all independent data literal choices. -/
def AtScale : Prop :=
  ∀ (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool)
    {d : ℕ} (pin : Fin d → Bool) (ib hb sb : Fin (other+1) → ℕ),
    let S := scaleData P lib mark geo pub regs advice free
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      ∑ ext, ∏ u, let rows := (G.processorFields u pin ext (ib u) (hb u) (sb u)).row
        nativeValue (scaleMachine (n := n) P lib (pub u) (regs u) rows) (ticks ξ teams n) (width n (1/2)) (n^25)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryFinalDirectory
section
/-! # Identifying a sorted sparse cell with its actual network directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

/-- The actual per-cell task constructed from its numeric source ranges,
externals, one-copy tables, and the site-major geometry output. -/
def Directory.placed (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool) : Placed Orig :=
  ⟨G.privateWires c,G.cellBoxes c,G.cellRecords c,G.reports c,slot,H,fs,pub,desc,ext,scratch,burst,external⟩

theorem actual_table (owner : Fin s → Fin C) (c : Fin C) (xs ys : Fin s → List A)
    (cells : ∀ i, owner i = c → xs i = ys i) :
    (owned c owner (List.finRange s)).flatMap xs = BankBoxOrdinal.table (fun i => (owner i).val) ys c.val := by
  rw [BankBoxOrdinal.table_eq_filtered]
  simp only [Fin.val_inj]
  apply List.flatMap_congr
  intro i hi
  exact cells i (of_decide_eq_true (List.mem_filter.mp hi).2)

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- Per-slot identification of the actually emitted tables and anchored record blocks
identifies the entire public/opaque cell directory. Empty geometry slots outside
this cell (in particular the inactive sentinel) impose no constraint. -/
theorem Directory.placed_final (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool)
    (ordered : G.sites=List.finRange s)
    (tables : ∀ i, G.owner i=c → (G.boxes i).map (Source.factors fs) =
      FinalCell.slots siteID (fun v => (state v).boxes) i)
    (records : ∀ i, G.owner i=c → G.rows i = FinalCell.slots siteID
      (fun v => (state v).placedRows (CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
        (FinalCell.firstBox siteID (fun z => (G.owner z).val) state v) ++
        FinalCell.binding N cell siteID edgeID portID state v) i) :
    (G.placed c H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c) := by
  let target := FinalCell.directory (fun z => (G.owner z).val) N cell siteID edgeID portID state c.val (G.reports c)
  have bx : (G.cellBoxes c).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes]
    simp only [Directory.cellBoxes,ordered,List.map_flatMap]
    exact actual_table G.owner c _ _ tables
  have rr : G.cellRecords c = target.records := by
    rw [FinalCell.directory_rows]
    simp only [Directory.cellRecords,ordered]
    exact actual_table G.owner c _ _ records
  change CellSparse.Directory.mk ((G.cellBoxes c).map (Source.factors fs)) (G.cellRecords c) (G.reports c) = target
  rw [bx,rr]
  rfl

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

/-- The actual supplemental call transports directly to the identified physical
network directory, preserving its private bank, external bits, and tail order. -/
theorem final_payload (p : Placed Orig) (D : Directory) (base : ℕ) (l : Layout) (extra : List Record)
    (physical : p.directory=D) :
    (task l p base extra).payload = Packet.input {D with records := D.records++extra} p.privateWires p.external := by
  have rr : p.rows = D.records := congrArg Directory.records physical
  rw [payload_eq,physical,rr]

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalSlots
section
/-! # Injecting each per-cell original site occurrence into the global source directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse Packet
variable {s C : ℕ} {Orig : Type}

/-- Original entries in global stable site and local box order, retaining the
physical final-cell label of each entry. Public paid boxes contribute no entry. -/
def Directory.originalRows (D : Directory (Fin s) Orig C) : List (Fin C × Orig) :=
  D.sites.flatMap fun i => ((D.boxes i).filterMap Sum.getRight?).map (Prod.mk (D.owner i))

/-- Stable input ordinals of the private entries read by the indicated cell. -/
def Directory.originalOrdinals (D : Directory (Fin s) Orig C) (c : Fin C) :
    List (Fin D.originalRows.length) :=
  (List.finRange D.originalRows.length).filter fun j => decide (D.originalRows[j.val].1 = c)

private theorem filter_map {U V : Type} (p : U → Bool) (f : U → V) (xs : List U) :
    (xs.filter p).map f = xs.filterMap (fun x => if p x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Selecting the real original ordinals recovers the opaque part of the
actual per-cell box table. This includes sites at arbitrary positions in a
mixed public/private geometry roster. -/
theorem Directory.original_select (D : Directory (Fin s) Orig C) (c : Fin C) :
    (D.originalOrdinals c).map (fun j => D.originalRows[j.val].2) =
      (D.cellBoxes c).filterMap Sum.getRight? := by
  let r := D.originalRows
  let extract (ls : List (Fin C × Orig)) := ls.filterMap fun z => if z.1=c then some z.2 else none
  have canon : (D.originalOrdinals c).map (fun j => r[j.val].2) = extract r := by
    have eqn := congrArg extract (List.map_get_finRange r)
    simp only [extract,List.filterMap_map,Function.comp_def,List.get_eq_getElem] at eqn
    change ((List.finRange r.length).filter (fun i => decide (r[i.val].1=c))).map (fun j => r[j.val].2) =
      r.filterMap (fun z => if z.1=c then some z.2 else none)
    simpa only [filter_map,decide_eq_true_eq] using eqn
  rw [canon]
  unfold r Directory.originalRows Directory.cellBoxes
  generalize D.sites=xs
  induction xs with
  | nil => simp [extract,owned]
  | cons i xs ih =>
    by_cases live : D.owner i=c <;> simp [extract,owned,live,List.filterMap_map] at ih ⊢ <;> exact ih

/-- The actual globally stable ordinal of the cell-local opaque box occurrence. -/
def Directory.originalIndex (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) : Fin D.originalRows.length :=
  let len : ((D.cellBoxes z.1).filterMap Sum.getRight?).length = (D.originalOrdinals z.1).length := by
    simpa only [List.length_map] using (congrArg List.length (D.original_select z.1)).symm
  (D.originalOrdinals z.1).get (z.2.cast len)

/-- A physically selected original source has both the requested cell owner
and the exact named one-copy box delivered by the private packet ABI. -/
theorem Directory.originalIndex_get (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) :
    D.originalRows[(D.originalIndex z).val] = (z.1,((D.cellBoxes z.1).filterMap Sum.getRight?).get z.2) := by
  have mem : D.originalIndex z ∈ D.originalOrdinals z.1 := List.get_mem ..
  have own := of_decide_eq_true (List.mem_filter.mp mem).2
  have sz : z.2.val < (D.originalOrdinals z.1).length := by
    have eqn := congrArg List.length (D.original_select z.1)
    simp only [List.length_map] at eqn
    omega
  have hit := List.getElem_of_eq (D.original_select z.1) (by simpa using sz)
  simp only [List.getElem_map] at hit
  exact Prod.ext own hit

/-- All actual cell-local original entries inject into the flat private roster,
without any assumption of distinct numerical payloads or opaque source words. -/
def Directory.originalEmbedding (D : Directory (Fin s) Orig C) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin D.originalRows.length where
  toFun := D.originalIndex
  inj' := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eqn
    have a := D.originalIndex_get ⟨c,i⟩
    have b := D.originalIndex_get ⟨d,j⟩
    have cd : c=d := congrArg Prod.fst (a.symm.trans ((congrArg D.originalRows.get eqn).trans b))
    subst d
    have dup : (D.originalOrdinals c).Nodup := (List.nodup_finRange _).filter _
    have equal := dup.get_inj_iff.mp eqn
    have ij : i=j := Fin.ext (congrArg (fun t : Fin (D.originalOrdinals c).length => t.val) equal)
    subst j
    rfl

/-- Named entry injection into the *actual* input type, when the transmitted
original name roster is a permutation of the physical flat entry indices. -/
def Directory.deliveryEmbedding {entries : ℕ} (D : Directory (Fin s) (Fin entries) C)
    (once : (D.originalRows.map Prod.snd).Nodup) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin entries where
  toFun z := D.originalRows[(D.originalIndex z).val].2
  inj' := by
    intro a b same
    apply D.originalEmbedding.injective
    let eqn := List.length_map (f := Prod.snd) (as := D.originalRows)
    let i := (D.originalIndex a).cast eqn.symm
    let j := (D.originalIndex b).cast eqn.symm
    have ij : (D.originalRows.map Prod.snd).get i = (D.originalRows.map Prod.snd).get j := by
      simpa [i,j,List.get_eq_getElem] using same
    exact Fin.ext (congrArg (fun t : Fin (D.originalRows.map Prod.snd).length => t.val) (once.get_inj_iff.mp ij))

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalRoster
section
/-! # One original opaque source entry at each genuine retained site host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- An original site receives its immutable one-copy description. All other
anchors contain only public one-copy factor tables in their prescribed order. -/
noncomputable def originalBoxes (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
    (i : Fin a) : List (Source.Box (Fin entries)) :=
  (Function.partialInv entry i).elim ((known i).map Sum.inl) fun j => [.inr j]

/-- Exactly the host in the original transmission schedule has this opaque box. -/
theorem originalBoxes_at (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (j : Fin entries) :
    originalBoxes entry known (entry j) = [.inr j] := by simp [originalBoxes,Function.partialInv_left entry.injective]

/-- Erasing public one-copy factors leaves precisely the inverse host lookup. -/
theorem originalBoxes_private (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor)) (i : Fin a) :
    (originalBoxes entry known i).filterMap Sum.getRight? = (Function.partialInv entry i).toList := by
  cases h : Function.partialInv entry i <;> simp [originalBoxes,h,List.filterMap_map]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 "G₀" => directory S L (originalBoxes entry known) sh lh priv rep args x y cells off box

/-- The full selected box roster in the actual final geometry contains precisely
the original transmission IDs in increasing host order. No birth, retention,
subdivision or final-binding row slot carries an additional private box. -/
theorem original_roster :
    (G₀).originalRows.map Prod.snd = (List.finRange a).filterMap (Function.partialInv entry) := by
  let G := G₀
  let keys (z : Slot a R U) := z.elim (fun i => (Function.partialInv entry i).toList) (fun _ => [])
  have each (i : Fin (roster a S L).length) :
      (((G.boxes i).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd =
        keys ((roster a S L).get i) := by
    change (((((roster a S L).get i).elim (originalBoxes entry known) (fun _ => [])).filterMap Sum.getRight?).map (Prod.mk (G.owner i))).map Prod.snd = _
    cases h : (roster a S L).get i <;> simp [keys,originalBoxes_private,List.map_map,Function.comp_def]
  change (G.originalRows.map Prod.snd) = _
  rw [Directory.originalRows,List.map_flatMap]
  change (List.finRange (roster a S L).length).flatMap _ = _
  refine (List.flatMap_congr (fun i _ => each i)).trans ?_
  have eqn := congrArg (List.flatMap keys) (List.map_get_finRange (roster a S L))
  simp only [List.flatMap_map] at eqn
  rw [eqn]
  simp [roster,List.flatMap_map,keys,List.filterMap_eq_flatMap_toList]

/-- In particular the source of every selected opaque box is an injectively
named entry of the actual distributed original-input directory. -/
theorem original_once : ((G₀).originalRows.map Prod.snd).Nodup := by
  rw [original_roster]
  apply List.Nodup.filterMap _ (List.nodup_finRange a)
  intro i j u left right
  exact ((entry.injective.isPartialInv u i).mp left).symm.trans ((entry.injective.isPartialInv u j).mp right)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOriginalInputs
section
/-! # Inputs for the original private-box directory of a packed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape SiteWords

/-- The two retained tape schemas and the input rows from which the packet
builder computes the directory of the original private boxes. -/
structure OriginalGeometry (entries cells : ℕ) where
  /-- Number of original site rows, including public site rows. -/
  nr : ℕ
  /-- Common upper bound on tags per tape row. -/
  cap : ℕ
  /-- Number of pin bits for each first-tape input. -/
  oldWidth : ℕ
  /-- Number of pin bits for each final binding input. -/
  tieWidth : ℕ
  /-- Type of row indices in the first tape schema. -/
  OldAT : Type
  /-- Type of input indices in the first tape schema. -/
  OldBT : Type
  /-- Type of row indices in the final binding schema. -/
  TieAT : Type
  /-- Type of input indices in the final binding schema. -/
  TieBT : Type
  /-- Arguments used by the cell-size and report columns. -/
  Scope : Type
  /-- Schema of the retained history rows. -/
  oldSchema : FrozenTape.Schema OldAT OldBT
  /-- Schema of the final binding rows. -/
  tieSchema : FrozenTape.Schema TieAT TieBT
  /-- Original site row occupied by each private transmission entry. -/
  inputEntry : Fin entries ↪ Fin nr
  /-- Public factor tables stored at the other original site rows. -/
  known : Fin nr → List (List CellSparse.Factor)
  /-- Every retained history row fits the common tag bound. -/
  oldCap : ∀ j, (oldSchema.tags j).length ≤ cap
  /-- Every final binding row fits the common tag bound. -/
  tieCap : ∀ j, (tieSchema.tags j).length ≤ cap
  /-- Source argument for the private-wire count at each cell. -/
  privateArgs : Fin (cells + 1) → Scope
  /-- Source arguments for the report digits at each cell. -/
  reportArgs : Fin (cells + 1) → List (List Scope)
  /-- Numeric value of a source argument. -/
  geometryArg : Scope → ℕ
  /-- Input assignment for the retained history rows. -/
  oldPins : Pins OldAT OldBT oldWidth → Bool
  /-- Input assignment for the final binding rows. -/
  tiePins : Pins TieAT TieBT tieWidth → Bool
  /-- Receiving cell of each original site row. -/
  originCell : Fin nr → Fin cells
  /-- Wire displacement for shifting the retained rows at each site. -/
  oldOff : Fin nr → ℕ
  /-- Box displacement for rebasing the retained rows at each site. -/
  oldBox : Fin nr → ℕ

/-- Build the packet directory, using the original transmission embedding to
distinguish a private box from a public table on each input row. -/
noncomputable def OriginalGeometry.directory {entries cells : ℕ} (g : OriginalGeometry entries cells) :
    SiteWords.Directory (Fin (roster g.nr g.oldSchema g.tieSchema).length) (Fin entries) (cells + 1) :=
  History.directory g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkReturn
section
/-! # Returning the root's work and extent at the scheduled row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {k oldV rootV newV w : ℕ}

/-- A public site state together with its work and extent words. -/
abbrev WithWidths (Geo : Type) (V w : ℕ) := Geo ⊕ (Fin V × Bool × Fin w)

/-- Read an assigned work or extent word without any gates. -/
noncomputable def assignedColumn {Geo : Type} [Fintype Geo] {V w : ℕ} (extent : Bool) :
    Frame (WithWidths Geo V w) (Fin V × Fin w) := Frame.initial fun z => .inr (z.1,extent,z.2)

def geometryPin : (Fin k × X) ⊕ Y → (Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w :=
  Sum.map (fun z => (z.1,.inl z.2)) Sum.inl

variable (geom : Frame ((Fin k × X) ⊕ Y) Z) (h : newV = rootV)

/-- Execute the terminal placement on the geometric inputs. Both width columns of its root
are returned at their scheduled row numbers by aliasing the root inputs. -/
noncomputable def returnFrame :
    Frame ((Fin k × WithWidths X oldV w) ⊕ WithWidths Y rootV w) (WithWidths Z newV w) :=
  (geom.subst (Frame.initial geometryPin)).withInput.select
    (Sum.elim Sum.inr (fun z => .inl (.inr (.inr (Fin.cast h z.1,z.2)))))

/-- Passing the two arrays through the post-frame has zero additional gate cost. -/
theorem returnFrame_size : (returnFrame (oldV := oldV) (w := w) geom h).size = geom.size := by simp [returnFrame]

variable (x : Fin k × WithWidths X oldV w → Bool) (y : WithWidths Y rootV w → Bool)

/-- The geometric columns use exactly the original terminal placement. -/
theorem returnFrame_geom (j : Z) : (returnFrame geom h).eval (Sum.elim x y) (.inl j) =
    geom.eval (Sum.elim (fun a => x (a.1,.inl a.2)) (y ∘ Sum.inl)) j := by
  have wire : (Frame.initial geometryPin).eval (Sum.elim x y) =
      Sum.elim (fun a : Fin k × X => x (a.1,.inl a.2)) (y ∘ Sum.inl) := by
    funext z; cases z <;> simp [geometryPin]
  simp only [returnFrame,Frame.select_eval,Sum.elim_inl,Frame.withInput_eval_inr,Frame.subst_eval,wire]

/-- The literal root bits are available at the successor's physical row number. -/
theorem returnFrame_width (i : Fin newV) (b : Bool) (j : Fin w) :
    (returnFrame geom h).eval (Sum.elim x y) (.inr (i,b,j)) = y (.inr (Fin.cast h i,b,j)) := by
  simp [returnFrame]

/-- Every occupied or vacant successor row carries the word from the identical terminal
directory row, after transporting the rectangle. -/
theorem returnFrame_covers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} {p : Pack D P bits K}
    {s : Shape} {E : ℕ} (hs : s = ⟨rootV,E⟩) (rows : Rows ⟨rootV,E⟩ p.layout)
    (n : p.layout.Site → ℕ) (b : Bool) (read : Covers rows.site n (assignedColumn b) y) :
    Covers (returnedRows (p := p) hs rows).site n (assignedColumn b)
      ((returnFrame geom (congrArg Shape.sites hs)).eval (Sum.elim x y)) := by
  subst s
  constructor
  · intro v
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.live v
  · intro i hi
    simpa only [returnedRows,assignedColumn,Frame.initial_eval,returnFrame_width,Fin.cast_refl,id_eq] using read.hole i hi

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsArenaBounds
section
/-! # The sparse fragment emitter in the signed cell and cube allocation

Every geometry operand and physical receiving-cell pointer precedes the
quad arena. The populated raw-row count controls the number of stores.
Both types of emitted intervals refer to addresses inside the true cell
bank, and control word 29 precedes the first output store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing RoutingOutputs Diagonal.ExternalSew.Fragments
open VPVNP.BurstRAM

/-- The public routing arrays, host directory and bank allocation all precede
the fragment output. The entire emitted capacity fits before the bucket
headers, including the reserved terminal row. -/
theorem arena_order (a : SignedTaskArena.Layout) :
    a.cube.header.header ≤ a.fragments.quads ∧ a.cube.hostDirectory+2*a.cube.cells ≤ a.fragments.quads ∧
    a.cube.stop ≤ a.fragments.quads ∧
    a.fragments.quads+4*(2*a.cube.cables+a.cube.maxRows) ≤ a.fragments.limit := by
  let c := a.cube
  have stop : c.stop ≤ a.fragments.quads := by
    change c.stop ≤ CubeConstants.arenaEnd c.stop a.id
    dsimp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have pair : c.records ≤ c.pairBase := by dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]; omega
  have low := c.group_order.1
  have mid := c.separated.2.2.2.1
  have bank := c.separated.2.2.2.2.2
  have pairBank : c.pairBase ≤ c.cellBank := by dsimp only [CubeArena.Layout.cellBank]; omega
  refine ⟨low.trans (mid.trans (pairBank.trans (bank.trans stop))),pair.trans (pairBank.trans (bank.trans stop)),stop,?_⟩
  rw [a.fragments.footprint]
  change a.fragments.start+4*(2*c.cables+c.maxRows) ≤ a.fragments.start+
    7*(2*c.cables+c.maxRows+1)+4*c.cells+c.cells*a.p.scratchStride+1
  omega

/-- The actual contiguous geometry output puts all 37 controls before the
secondary cube header, from the native count of routing and suffix words. -/
theorem controls_before_header {fresh u k o b w m C J A tail : ℕ}
    (outputs : m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(37+tail))) ≤ o) :
    let dest := GeometryAdvice.Allocation.dest fresh u k o b
    RoutingOutputs.controlsBase dest m C J A+37 ≤ GeometryAdvice.Allocation.stop fresh u k o b w := by
  intro dest
  dsimp only [controlsBase,bases,RoutingOutputs.count] at *
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change dest+m*3+m*2+C+C+J*2+2*A+C+J+C+37 ≤ dest+o+_+_
  omega

/-- Any source within a populated cell's fixed-stride bank is below the
cube's end and therefore below the fragment output reservation. -/
theorem cell_address {a : CubeArena.Layout} {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    a.cellBank+c*a.cellStride+slot < a.stop := by
  have h := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at h
  unfold CubeArena.Layout.stop; omega

/-- Physical bound of the real per-cell pointer, obtained from the native
cell writer for every label, independently of its owner's team. -/
theorem actual_cell_source (a : CubeArena.Layout) (mem : ℕ → ℕ)
    (bank : ∀ c<a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    mem (a.hostDirectory+2*c+1)+slot < a.stop := by
  rw [bank c hc]; exact cell_address hc hs

variable {w head origin J A : ℕ} (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
local notation "c" => a.cube
local notation "H" => HostScatter.Layout.fromFrame head mem
local notation "f" => Layout.fromFrame head mem

/-- True decoded scalar layout and real row geometry suffice for the native
fragment emission. All source-array separations are consequences of the
geometry-before-cube and cube-before-fragment reservations. -/
theorem fits_in_arena
    (header : RoutingOutputs.Header head origin (c).cables (c).cells J mem)
    (control : mem (head+92) = controlsBase origin (c).cables (c).cells J A)
    (quad : mem (mem (head+92)+28) = a.controls 28) (hosts : mem (head+72) = (c).hostDirectory)
    (base : head+112 ≤ origin) (deliveries : mem (head+8)+7*mem (head+9) ≤ origin)
    (lower : controlsBase origin (c).cables (c).cells J A+37 ≤ (c).header.header)
    (limit : a.fragments.limit < 2^w) (rows : mem (head+9) ≤ (c).maxRows)
    (ends : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < (c).cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ (c).cellStride)
    (data : LabelIndex.Endpoints (LabelIndex.layout head mem) mem)
    (sizes : ∀ i<(c).cells, mem ((f).supplied+i) ≤ (c).cellStride)
    (bank : ∀ i<(c).cells, mem ((c).hostDirectory+2*i+1) = (c).cellBank+i*(c).cellStride) :
    (f).Fits w mem := by
  have headID : (f).host.frame = head := rfl
  have cable : (f).host.cables = origin := header.cables
  have cnt : (f).host.count = (c).cables := header.edges
  have cells : (f).cells = (c).cells := header.cells
  have ptr : (f).host.cells = (c).hostDirectory := hosts
  have dr : (f).deliveries+7*(f).count ≤ origin := deliveries
  have nrows : (f).count ≤ (c).maxRows := rows
  have ct : (f).control = controlsBase origin (c).cables (c).cells J A := control
  have qq : (f).quads = a.fragments.quads := quad.trans rfl
  have sup : (f).supplied = origin+(c).cables*3+2*(c).cables := by
    change (H).relative+2*(H).count = _
    rw [show (H).relative = (bases origin (c).cables (c).cells J).ends from header.ends,
      show (H).count = (c).cables from header.edges]
    rfl
  have before : (f).control+37 ≤ a.fragments.quads := ct ▸ lower.trans (arena_order a).1
  have geom : origin+(c).cables*3+2*(c).cables+(c).cells ≤ (f).control := by
    rw [ct]; dsimp only [controlsBase,bases]; omega
  have endQ := (arena_order a).2.2.2
  have quadFit : (f).quads+4*(2*(f).host.count+(f).count) ≤ 2^w := by rw [qq,cnt]; omega
  have high := (arena_order a).2.2.1
  have hostRoom := (arena_order a).2.1
  have dataCells (i : ℕ) (hi : i<(f).count) : ((f).row mem i).cell < (c).cells := by
    rw [← cells]
    simpa only [Layout.row,Layout.fromFrame,LabelIndex.layout,LabelIndex.deliveryAt,Nat.mul_comm 7 i] using data.deliveries i hi
  constructor
  · rw [headID]; omega
  · omega
  · rw [cable,cnt]; omega
  · omega
  · rw [sup,cells]; omega
  · rw [ptr,cells]; omega
  · exact quadFit
  · intro i hi side nonzero _
    rw [cells]; exact (ends i hi side nonzero).1
  · intro i hi; rw [cells]; exact dataCells i hi
  · intro i hi side nonzero _
    change (H).width mem i ≠ 0 at nonzero
    obtain ⟨ci,off⟩ := ends i hi side nonzero
    have offSmall : mem ((H).relative+2*i+side.toNat) < (c).cellStride := by omega
    change mem ((H).cells+2*((H).cell mem i side)+1)+mem ((H).relative+2*i+side.toNat) < 2^w
    rw [show (H).cells = (c).hostDirectory from hosts]
    exact (actual_cell_source (c) mem bank ci offSmall).trans_le (by omega)
  · intro i hi q hq
    let row := (f).row mem i
    have ci : row.cell < (c).cells := dataCells i hi
    change live (fun j => mem ((f).supplied+j)) (fun j => mem ((f).host.cells+2*j+1)) row = some q at hq
    unfold live at hq
    split at hq
    next h =>
      cases Option.some.inj hq
      change mem ((f).host.cells+2*row.cell+1)+row.slot < 2^w
      rw [ptr]
      have bankFit := actual_cell_source (c) mem bank ci (h.1.trans_le (sizes row.cell ci))
      exact bankFit.trans_le (by omega)
    next => contradiction
  · intro z input
    left
    rcases input with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · rw [cable,cnt] at h; omega
    · omega
    · rw [sup,cells] at h; omega
    · rw [ptr,cells] at h; omega
  · left; omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsPublishedRoom
section
/-! # Native fragment allocation from the genuine routing and cell publications

The raw delivery scan uses the compacted rows at the reserved base. The
geometry supplies the cable endpoint ordinals and all cell lengths. The
cube's cell-bank writer supplies the physical pointers. Every output then
fits under the one signed-task word bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyAllocation DiagonalResidueRAM GeometryAdvice

/-- The final signed high-water word bounds the whole sparse fragment arena. -/
theorem fragment_limit_le (a : SignedTaskArena.Layout) (w u v k : ℕ) :
    a.fragments.limit ≤ a.endAddress w u v k := by
  have pre : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  have middle : a.before.limit ≤ a.after.start := by
    change a.before.limit ≤ a.before.limit+3*a.cube.cells+7*a.cube.cells+
      a.p.scratchStride*a.cube.cells+a.p.burstStride*a.cube.cells
    omega
  have upper : a.after.start ≤ a.after.localBase := by
    rw [AfterTasks.localBase,a.after.footprint]; omega
  exact (pre.trans (middle.trans upper)).trans (by
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits]; omega)

variable {w head J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val = c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width W tail : ℕ)

local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "control" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride
set_option maxHeartbeats 700000 in
/-- The actual preserved native routing and bank images discharge all
range and data-dependent source conditions for the fragment ISA program. -/
theorem fits_of_publication {geo input scheduled written mem : ℕ → ℕ} {readerIn readerGuess readerGates teams : ℕ}
    (word : a.endAddress W readerIn readerGuess readerGates < 2^W) (cube : a.cube.header.header = geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : RoutingOutputs.Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=control) (ctrl28 : mem (control+28)=a.controls 28)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory)
    (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head control axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) :
    (Layout.fromFrame head mem).Fits W mem := by
  have dataRoom := dir.directory_length_le pp lp
  have rawOrigin : firstFree ≤ origin := by dsimp only [Allocation.dest,Allocation.temp]; omega
  have limit := (fragment_limit_le a W readerIn readerGuess readerGates).trans_lt word
  have geometry := controls_before_header (fresh:=firstFree) (u:=profile) (k:=gates) (b:=width) (w:=W) complete
  have cable := FiniteEvaluator.CubeAllocation.host_ends_positive a.cube head mem N cell aux siteID edgeID portID F
    rep codes fits stride header image (fun z h₁ h₂ => keep z h₁ (by omega))
  apply fits_in_arena a mem header ctrl (ctrl ▸ ctrl28) host (by omega) (by rw [rawAt,count]; omega)
    (cube ▸ geometry) limit (count ▸ capacity) cable endpoints
  · intro i hi
    let j : Fin a.cube.cells := ⟨i,hi⟩
    have rel := header.ends
    have ctr := header.edges
    change mem (mem (head+87)+2*mem (head+7)+i) ≤ a.cube.cellStride
    rw [rel,ctr]
    have addr : (bases origin a.cube.cables a.cube.cells J).ends+2*a.cube.cables+i =
      (bases origin a.cube.cables a.cube.cells J).supplied+i := by dsimp only [bases]; omega
    rw [addr,keep _ (by dsimp only [bases]; omega) (by dsimp only [bases]; omega)]
    exact ((image.suppliedAt j).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fits j)).le.trans (stride j)
  · intro c hc
    rw [Nat.mul_comm 2 c,banks c hc]
    exact (assigned.hostRows c hc).2

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentBucketArena
section
/-! # Stable fragment bucket bounds and native control readback

The bucketer reads the populated count produced by the three native scans.
Its other operands refer to disjoint length-only reservations, which are
published by the same control vector as the fragment emitter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

open Diagonal.ExternalSew.Fragments FragmentRows Packing.BottomReports.Writer

/-- The physical bucket view after the emitter sets the occupied count. -/
def Layout.bucket (l : Layout) (occupied : ℕ) : FragmentBucket.Layout :=
  ⟨l.quads,occupied,l.cells,l.pairs,l.triples,l.cursors⟩

/-- The allocated capacity separates all four regions for every possible
occupied count, including the empty stream. -/
theorem Layout.bucket_fits (l : Layout) {w n : ℕ} (bound : n≤2*l.cables+l.deliveries)
    (word : l.limit<2^w) : (l.bucket n).Fits w := by
  have cap : n < l.capacity := by unfold capacity; omega
  have term := l.footprint
  have literal : 4<2^w := by
    have : 1≤l.capacity := by unfold capacity; omega
    omega
  have after : l.cursors+l.cells ≤ l.limit := by dsimp only [limit,counts,external]; omega
  have qt : l.quads+4*n ≤ l.pairs := by dsimp only [pairs]; omega
  have pt : l.pairs+2*l.cells ≤ l.triples := by rfl
  have tc : l.triples+3*n ≤ l.cursors := by dsimp only [cursors]; omega
  refine ⟨literal,?_,?_,?_,?_,?_,after.trans word.le,Or.inl qt,Or.inl ?_,Or.inl ?_,
    Or.inl pt,Or.inl ?_,Or.inl tc⟩ <;> dsimp only [bucket] <;> omega

/-- Words below the quads survive the emitter except for its single
publication at control word 29. -/
theorem image_below (f : FragmentRows.Layout) (m : ℕ → ℕ) (z : ℕ)
    (lo : z<f.quads) (ne : z≠f.control+29) : f.image m z=m z := by
  rw [FragmentRows.Layout.image,Function.update_of_ne ne,write_outside _ _ _ _ (Or.inl lo)]

/-- The native post-emitter bucket takes its count from the true compact
stream and its addresses from the preserved fixed allocation controls. -/
theorem bucket_after_emitter (a : SignedTaskArena.Layout) (m : ℕ → ℕ) {head ctl w u v k : ℕ}
    (ptr : m (head+92)=ctl) (words : ∀ i : Fin 37, m (ctl+i.val) = a.controls i.val)
    (low : head+112≤ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame head m).host.count = a.cube.cables)
    (raw : m (head+9) ≤ a.cube.maxRows) (high : a.endAddress w u v k < 2^w) :
    let f := FragmentRows.Layout.fromFrame head m
    let b := a.fragments.bucket (f.stream m).length
    b.Fits w ∧ b.Header head ctl (f.image m) ∧ head+92<2^w ∧ ctl+33<2^w := by
  intro f b
  have control : f.control=ctl := ptr
  have quad : f.quads=a.fragments.quads := by
    change m (m (head+92)+28)=_
    rw [ptr]
    exact (words (28 : Fin 37)).trans rfl
  have room := (fragment_limit_le a w u v k).trans_lt high
  have total : (f.stream m).length ≤ 2*f.host.count+f.count := by
    simpa only [FragmentRows.Layout.stream,List.length_map,List.length_range] using
      stream_length f.host m (fun c => m (f.supplied+c)) ((List.range f.count).map (f.row m))
  have cableCount : f.host.count = a.cube.cables := cables
  have cnt : f.count≤a.cube.maxRows := raw
  have real : b.Fits w := a.fragments.bucket_fits (by change _ ≤ 2*a.cube.cables+a.cube.maxRows; omega) room
  have keep (i : Fin 37) (h : i.val≠29) : f.image m (ctl+i.val) = a.controls i.val := by
    rw [image_below,words]
    · have hi := i.isLt; omega
    · omega
  have point : f.image m (head+92) = ctl := by rw [image_below,ptr] <;> omega
  have num : f.image m (ctl+29)=(f.stream m).length := control ▸ f.image_count m
  have ord := FragmentRows.arena_order a
  refine ⟨real,⟨point,(keep 28 (by decide)).trans rfl,num,(keep 30 (by decide)).trans rfl,
    (keep 31 (by decide)).trans rfl,(keep 32 (by decide)).trans rfl,(keep 33 (by decide)).trans rfl⟩,?_,?_⟩ <;> omega

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketProgram
section
/-! # The native sparse emitter and stable bucketer on one physical memory image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM Diagonal.ExternalSew.Fragments

/-- Consecutive linked stages of the physical cell-input preparation. -/
def emitBucket : Code := program.seq FragmentBucket.program

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
variable (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
local notation "mem" => readings m
local notation "head" => readings pub 0
local notation "f" => Layout.fromFrame head mem
local notation "b" => FragmentArena.Layout.bucket (SignedTaskArena.Layout.fragments a) (List.length (Layout.stream f mem))

/-- All genuine quadruples are collected and scattered on the same physical memory.
The proof exposes the actual intermediate trace and the image it produced. Its
dynamic occupied row count and the six bucketer operands come from that image. -/
theorem emitBucket_run (fit : (f).Fits w mem) (ptr : mem (head+92) = ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val) = a.controls i.val) (low : head+112 ≤ ctl)
    (below : ctl+37 ≤ a.fragments.quads) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11) = a.cube.cells)
    (high : a.endAddress w u v k < 2^w) :
    BoundedRun pub mac emitBucket s m (287+19*a.cube.cells+294*(2*a.cube.cables+a.cube.maxRows))
      (fun z => ∃ es r mr, Runs pub mac program s m es r mr ∧ readings mr=(f).image mem ∧
        traceCost es ≤ 256*(2*(f).host.count+(f).count+1) ∧
        FragmentBucket.Result b (Layout.bucketTag fit b rfl cellCount.symm)
          (fun i => fieldValue (Layout.bucketRow f mem b rfl i)) (.ofWords r mr) z) := by
  have cells : (b).cells=(f).cells := cellCount.symm
  have base : (b).quads=(f).quads := by
    change a.fragments.quads = mem (mem (head+92)+28)
    rw [ptr]
    exact (words ⟨28,by decide⟩).symm
  obtain ⟨es,r,mr,emit,et,read⟩ := program_run pub mac s m f rfl fit
  change readings mr = (f).image mem at read
  obtain ⟨bounds,header,fr,cr⟩ := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  have inp := Layout.bucket_input fit b base rfl cells
  obtain ⟨fs,t,mt,sc,st,result⟩ := FragmentBucket.program_runs pub mac r mr b _ _ head ctl bounds
    (read ▸ inp) rfl (read ▸ header) fr cr
  refine ⟨es++fs,t,mt,.seq emit sc,?_,es,r,mr,emit,read,et,result⟩
  have occupied : ((f).stream mem).length ≤ 2*(f).host.count+(f).count := by
    simpa only [Layout.stream,List.length_map,List.length_range] using
      stream_length (f).host mem (fun c => mem ((f).supplied+c)) ((List.range (f).count).map ((f).row mem))
  change (f).count ≤ a.cube.maxRows at raw
  change traceCost fs ≤ 31+19*a.cube.cells+38*((f).stream mem).length at st
  rw [Transmission.cost_append]
  omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FragmentRowsBucketStored
section
/-! # Reading each cell's actual sparse exterior from the published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments

variable {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
variable (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
local notation "tag" => l.bucketTag fit b count cells
local notation "row" => l.bucketRow m b count

/-- Enumerating the physically published ordinals gives the producer's true source list. -/
theorem Layout.bucket_enumeration (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) : List.ofFn (l.bucketRow m b count)=l.stream m := by
  rw [List.ofFn_congr count]
  exact List.ofFn_get (l.stream m)

/-- The actual global cell's original dense supplied pointer, width, compact header and
report suffix determine the native sparse exterior writer's row. -/
def Layout.bucketOwned (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) : SparseExterior.Owned :=
  ⟨c.val,m (l.host.cells+2*c.val+1),FragmentBucket.start tag c.val,
    ⟨m (l.supplied+c.val),spans (l.stream m) data c.val,tail⟩⟩

/-- A bucket result publishes the ordinal and number of the true source spans of the cell. -/
theorem Layout.bucket_header {before z : NatState} (data : ℕ → ℕ → Bool) (c : Fin b.cells)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z) :
    z.mem (b.pairs+2*c.val)=FragmentBucket.start tag c.val ∧
      z.mem (b.pairs+2*c.val+1)=(spans (l.stream m) data c.val).length :=
  SparseExterior.Native.cell_header row data c _ (l.bucket_enumeration m b count) (fun _ => rfl) result

/-- The sorted memory supplies every physical triple of the cell's genuine source stream.
The individual live and report bits are read from the same memory as the triples. -/
theorem Layout.bucket_stored {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tb : ℕ) (tail : List Bool)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before (.ofWords t mt))
    (read : ∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat)
    (report : CompactWrite.Source mt tb tail) :
    SparseExterior.Native.Stored mt (b.triples+3*FragmentBucket.start tag c.val) tb
      (spans (l.stream m) data c.val) tail := by
  apply SparseExterior.Native.stored_from_bucket row data c _ (l.bucket_enumeration m b count)
    (fun _ => rfl) result _ tb tail report
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,owner⟩ := List.mem_filter.mp hq
  exact Quad.span_reads _ _ _ (read q hm (of_decide_eq_true owner))

/-- The joined emitter and bucketer preserve each preceding physical word other
than the emitter's count publication. This applies to the original data lanes and the
guessed report suffix, as well as earlier header and task arrays. -/
theorem Layout.preserved_before_quads {before z : NatState} (image : before.mem=l.image m)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z)
    (a : ℕ) (clear : a≠l.control+29) (low : a<l.quads)
    (separate : l.quads≤b.pairs ∧ l.quads≤b.triples ∧ l.quads≤b.cursors) : z.mem a=m a := by
  rw [result.other a (Or.inl (low.trans_le separate.1)) (Or.inl (low.trans_le separate.2.1))
    (Or.inl (low.trans_le separate.2.2)),image]
  exact FragmentArena.image_below l m a low clear

/-- Populate the native per-owned-cell traversal input from the actual stable bucket
result and the original dense task and header words. -/
theorem Layout.bucket_initial {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) (batch : SparseExterior.Layout)
    (i : ℕ) (pair : batch.pairs=b.pairs) (triple : batch.triples=b.triples)
    (result : FragmentBucket.Result b tag (fun j => fieldValue (row j)) before (.ofWords t mt)) :
    let o := Layout.bucketOwned fit b count cells data c tail
    readings mt (batch.six+6*i)=c.val → readings mt (batch.six+6*i+2)=o.field.width →
    readings mt (batch.tasks+7*i+2)=o.dense → readings mt (batch.tasks+7*i+3)=o.field.width+tail.length →
    (∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat) →
    CompactWrite.Source mt (o.dense+o.field.width) tail → o.Fits batch i w →
    SparseExterior.Ordered o.field.width 0 o.field.spans →
    SparseExterior.Native.Room w (batch.triples+3*o.first) (o.dense+o.field.width) (o.dest batch)
      o.field.bytes.length o.field.spans o.field.tail →
    o.Initial batch i mt := by
  intro o num width base size read report bound order room
  obtain ⟨first,length⟩ := Layout.bucket_header fit b count cells data c result
  refine ⟨⟨num,width,base,size,?_,?_⟩,?_,bound,order,room⟩
  · exact pair ▸ first
  · exact pair ▸ length
  · exact triple ▸ Layout.bucket_stored fit b count cells data c (o.dense+o.field.width) tail result read report

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI
end
end
end

-- CLEAN MODULE OAI.Compact.P100
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTerminalEndpointFields
section


/-! # Physical endpoint fields at an intermediate stored history node

The incidence scan reads cable names and widths directly from the current
assigned rows. Port attachment numbers and widths are fixed by the public
tree rectangle. No staging widths or physical cell labels are inputs to
the scan.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Aliases to the emitted cable rows, with constant bits for the stable
external attachment pointers. Singleton-site incidence ignores the owner
and staging-width selectors. -/
def endpointFields : Fields V E n 1 k 0 w (σ ⊕ Bool) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr false
  ptr
    | .inl (.inl i),j => .inl (read (.inr (i,.inr (true,j))))
    | .inl (.inr i),j => .inl (read (.inr (i,.inr (false,j))))
    | .inr i,j => .inr ((host i).testBit (k-1-j.val))
  edgeWidth i j := .inl (read (.inr (i,.inl j)))
  auxWidth _ _ := .inr false
  portWidth i j := .inr ((width i).testBit (w-1-j.val))

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBankRoundRowSize
section


/-! # Scalar field count of every stored row throughout a crossing round

Retained cuts add equalities. The new profile sites draw their rows from the
fixed alphabet of the paid crossing identity, and the paid boxes add only
equalities and a box reference. A single row bound thus propagates through
all selected rounds without a factor depending on the number of rounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Rebasing the stored ordinal of a paid box preserves its number of fields. -/
@[simp] theorem Record.packet_length_rebaseBox (r : Record) (base : ℕ) :
    (Packet.record (r.rebaseBox base)).length = (Packet.record r).length := by cases r <;> rfl

end CellSparse

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical

/-- Bound on the number of fields passed to the individual public row printer. -/
def Site.RowBound (s : Site) (R : ℕ) : Prop := ∀ r ∈ s.rows, (Packet.record r).length ≤ R

/-- A retained site adds one nine-field equality per translated interval. -/
theorem Site.rowBound_retain (s : Site) {R : ℕ} (h : s.RowBound R) (hR : 9 ≤ R)
    (n : ℕ) (cuts : List Slice) : (s.retain n cuts).RowBound R := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact h r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact hR

/-- The absolute placement preserves the same per-row bound in the merged packet. -/
theorem Site.rowBound_placed (s : Site) {R : ℕ} (h : s.RowBound R) (off base : ℕ) :
    ∀ r ∈ s.placedRows off base, (Packet.record r).length ≤ R := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  simpa only [Record.packet_length_rebaseBox,Record.packet_length_shift] using h t ht

namespace PaidSite

/-- Every field list in a newly installed paid box is an equality or a single box reference. -/
theorem born_rowBound {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).RowBound 9 := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact Nat.le_refl 9
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact (by decide : 5 ≤ 9)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact Nat.le_refl 9

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)


variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A fixed coefficient chosen from the paid alphabet and initial grid rows
also bounds every actual row at every successor site. -/
theorem roundSites_rowBound {R : ℕ} (hR : 16*(e.count+1) ≤ R) (ho : ∀ v, (old v).RowBound R)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).RowBound R := by
  have h9 : 9 ≤ R := by omega
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).rowBound_retain (ho _) h9 _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact (origin_read_row_size m x first r h).trans hR
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact (terminal_read_row_size m x r h).trans hR
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact h9
  · intro r hr
    exact (PaidSite.born_rowBound _ _ _ _ _ r hr).trans h9

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedBottomGridRowSize
section


/-! # Public row sizes and references at the actual grid birth sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)
variable (copies capFine capReport : ℕ)

local notation "s" => born N cell position pack width owner lane aligned siteID edgeID portID channelID
  groupID v rules copies capFine capReport

/-- The bottom-grid row list has one five-field box reference at index zero,
followed only by nine-field equalities. This is the base case of the fixed
row bound carried through all crossing rounds. -/
theorem born_schema_rowBound : (s).Schema ∧ (s).RowBound 9 := by
  have rows (r : Record) (hr : r ∈ (s).rows) :
      (r.BoxRefFits (s).boxes.length ∧ r.ProfileWidthOK) ∧ (Packet.record r).length ≤ 9 := by
    simp only [born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
      List.singleton_append,List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨⟨by change 0 < 1; decide,trivial⟩,by change 5 ≤ 9; decide⟩
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      exact ⟨⟨trivial,trivial⟩,Nat.le_refl 9⟩
  exact ⟨fun r hr => (rows r hr).1,fun r hr => (rows r hr).2⟩

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellRowBounds
section


/-! # Fixed public row sizes in the final owner-sorted directory

The directory merges the live site programs in their physical order, then
ties the staged site input to the final incident wires. The following bounds
apply to the actual directory consumed by the private cell compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse InheritedBank CellAddresses

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (owner : Fin s → ℕ)
  (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))

local notation "dir" => directory owner N cell siteID edgeID portID state c reports

/-- The final translated rows have the same bound as the local rows. Each
extra incidence binding is a single equality occupying nine scalars. -/
theorem directory_rowBound {R : ℕ} (hR : 9 ≤ R) (h : ∀ v ∈ sites siteID owner c, (state v).RowBound R) :
    ∀ r ∈ (dir).records, (Packet.record r).length ≤ R := by
  intro r hr
  obtain ⟨v,hv,hmem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hmem with hp | ht
  · exact (state v).rowBound_placed (h v hv) _ _ r hp
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact hR

/-- All actual final profiles have selector widths admitted by the native
packet-to-statement compiler. Box relocation and final ties preserve this
property. -/
theorem directory_profileWidths (h : ∀ v ∈ sites siteID owner c, (state v).Schema) :
    (dir).ProfileWidths := by
  intro r hr
  obtain ⟨v,hv,hmem⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hmem with hp | ht
  · obtain ⟨t,hm,rfl⟩ := List.mem_map.mp hp
    have hw := (h v hv t hm).2
    cases t <;> exact hw
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact trivial

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedTableBoundSites
section


/-! # A fixed table bound across actual paid rounds and final merged cell directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Only the finitely many site types of the fixed paid identity enter this bound.
The constant eight includes the original degree-three gates and all staged unary rows. -/
noncomputable def tableLimit : ℕ := max 8 (Finset.univ.sup fun a : Fin e.count =>
  Finset.univ.sup fun v : (e.net a).Site => max (PaidBox.arity e a v) (2^PaidBox.arity e a v))

omit [NeZero D] in
/-- Every paid box stores exactly one copy of its fixed table, independently of its
repetition count, numeric position IDs and later cell placement. -/
theorem paid_tableBound (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).TableBound (tableLimit e) := by
  apply factor_mono (CellBox.factor_tableBound (e.net a) (PaidBox.ids e position a) v (PaidBox.laneOrder (e.net a) v) Fin.val)
  apply le_trans _ (le_max_right ..)
  exact (Finset.le_sup (s := Finset.univ) (f := fun z : (e.net a).Site => max (PaidBox.arity e a z) (2^PaidBox.arity e a z)) (Finset.mem_univ v)).trans
    (Finset.le_sup (s := Finset.univ) (f := fun b : Fin e.count => Finset.univ.sup fun z : (e.net b).Site =>
      max (PaidBox.arity e b z) (2^PaidBox.arity e b z)) (Finset.mem_univ a))

omit [NeZero D] in
/-- The same fixed template bound covers the initial routed grid. -/
theorem Site.TableBound.of_eight {s : Site} (h : s.TableBound 8) : s.TableBound (tableLimit e) :=
  fun fs hs f hf => factor_mono (h fs hs f hf) (le_max_left ..)

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)


variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One real shortening step transports all prior tables and inserts only the fixed
paid boxes. Origin and terminal histogram, shuffle and hook data are public records. -/
theorem roundSites_tableBound (prior : ∀ v, (old v).TableBound (tableLimit e)) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).TableBound (tableLimit e) := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact prior v
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.TableBound _
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.TableBound _
    simp
  · change ∀ fs ∈ [[PaidBox.tableFactor e position i v]], ∀ f ∈ fs, f.TableBound _
    simpa only [List.forall_mem_singleton] using paid_tableBound e position i v

end Packing.Inherited

namespace Packing.Inherited

open Crossing CellSparse
open scoped Classical

/-- The final stable per-cell merge preserves the table dimensions of all resident
sites. The actual relocated sparse records and report links do not alter the boxes. -/
theorem sortedDirectory_tableBound {D ns ne np M : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (owner : Fin ns → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (localBounds : ∀ v, (state v).TableBound M) :
    ∀ fs ∈ (FinalCell.directory owner N cell siteID edgeID portID state c reports).boxes, ∀ f ∈ fs, f.TableBound M := by
  intro fs h
  change fs ∈ (FinalCell.sites siteID owner c).flatMap (fun v => (state v).boxes) at h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  exact localBounds v fs hv

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedCompilerRows
section


/-! # Public and private row bounds fixed by one paid crossing identity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The row shapes needed by the actual packet compiler. Their two size
constants depend only on the chosen paid identity. -/
def Site.CompilerRows (s : Site) : Prop :=
  s.Schema ∧ s.RowBound (16*(e.count+1)) ∧ s.TableBound (tableLimit e)

/-- The degree-three initial table and scalar bottom row bounds instantiate
the joint invariant for any fixed paid identity. -/
theorem Site.CompilerRows.of_initial {s : Site} (h : s.Schema) (hr : s.RowBound 9) (ht : s.TableBound 8) :
    s.CompilerRows e :=
  ⟨h,fun r hx => (hr r hx).trans (by omega),Site.TableBound.of_eight e ht⟩

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)


variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual crossing transition preserves the joint compiler bounds,
including the histogram checks, the newly born paid sites, and all staged
old inputs. -/
theorem roundSites_compilerRows (h : ∀ v, (old v).CompilerRows e)
    (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).CompilerRows e :=
  ⟨roundSites_schema e p bin perm positive first q binName position siteID edgeID portID old cuts (fun j => (h j).1) v,
   roundSites_rowBound e p bin perm positive first q binName position siteID edgeID portID old cuts le_rfl
     (fun j => (h j).2.1) v,
   roundSites_tableBound e p bin perm positive first q binName position siteID edgeID portID old cuts
     (fun j => (h j).2.2) v⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFieldBoundSites
section


/-! # Independent local address and global identifier bounds after placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid table's actual key addresses are bounded by the fixed paid identity.
Only the binary global directory positions use the separate identifier bound. -/
theorem paid_splitFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) {V U : ℕ}
    (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U) :
    (PaidBox.tableFactor e position a v).FieldBound V ∧ (PaidBox.tableFactor e position a v).IDBound U := by
  have tab := factor_mono (paid_tableBound e position a v) localCap
  simp only [Factor.TableBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,List.length_ofFn] at tab
  simp only [Factor.FieldBound,Factor.TableBound,Factor.IDBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,
    List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨tab,fun i => i.isLt.le.trans tab.1⟩,fun _ => ids _⟩

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)


variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Transport the independent bounds through all actual constructors of a geometric
shortening stage. Record relocation and copy count affect neither stored field. -/
theorem roundSites_splitFields {V U : ℕ} (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U)
    (prior : ∀ v, (old v).SplitFields V U) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SplitFields V U := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact prior v
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ [[PaidBox.tableFactor e position i v]], ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U
    simpa only [List.forall_mem_singleton] using paid_splitFields e position i v localCap ids

/-- The final true compiler directory preserves both relative fields and the original
global paid-table identifiers through its stable table merge. -/
theorem sortedDirectory_splitFields {dim ns₁ ne₁ np₁ V U : ℕ} {P₁ : Type*} [Fintype P₁] {widths : P₁ → ℕ}
    (N : Network dim P₁ widths) (cell : N.Site → ℕ) (sites : N.Site ↪ Fin ns₁) (edges : N.Edge ↪ Fin ne₁)
    (ports : P₁ ↪ Fin np₁) (owner : Fin ns₁ → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (bounds : ∀ v, (state v).SplitFields V U) :
    ∀ fs ∈ (FinalCell.directory owner N cell sites edges ports state c reports).boxes,
      ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U := by
  intro fs h
  change fs ∈ (FinalCell.sites sites owner c).flatMap (fun v => (state v).boxes) at h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  exact bounds v fs hv

end Packing.Inherited

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0053
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankPrivateReplay
section
/-! # Induction on the original private-program replay

The property at a node is checked on its true normalized semantic state and
its actual saved private tapes. The base hypotheses are imposed independently
on each original leaf. No second enumeration of profiles or states is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

variable (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)

/-- Restriction of the actual initial parallel bank to one group of its leaves,
including the physical incidence-width identification. -/
noncomputable def subInitial (n : ℕ) (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout :=
  let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

/-- Base condition on the original leaves of the supplied parallel tape. -/
def LeavesWithin : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout → Prop
  | 0, a, initial => good 0 a (fun v => (initial v).castWidth (incoming_instances _ _))
  | n+1, a, initial => ∀ j, LeavesWithin n (a j) (subInitial (view := view) n a initial j)

set_option maxHeartbeats 1200000 in
/-- Induction through the literal existing replay. Each step uses the saved
programs of its selected children and its attained profile ordinal. -/
theorem replayPrivatePrograms_invariant
    (step : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
      (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout),
      (∀ j, good i.val (c j) (old j)) →
      good (i.val+1) (F.advance i c q) (F.savePrivatePrograms store rows number i c q old))
    (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (hleaf : LeavesWithin (view := view) good n a initial) (q : (F.system.histories n hn a).Index) :
    good n (RowTrace.state F.system n hn a q) (F.replayPrivatePrograms store rows number n hn a initial q) := by
  induction n with
  | zero => exact hleaf
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin b := ⟨n,hl⟩
    let c (j : Fin k) := RowTrace.state F.system n hl.le (a j) (q.1 j)
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n hl.le (a j)
      (subInitial (view := view) n a initial j) (q.1 j)
    apply step i c q.2 old
    intro j
    exact ih hl.le (a j) (subInitial (view := view) n a initial j) (hleaf j) (q.1 j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankCellStatic
section
/-! # Static private-cell compiler premises for the actual sorted packet

The reports use the real little-endian count fields at the end of the
assignment. The record-count estimate counts one row per live incident
binding, independently of the number of generated guard nodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank DiagonalTallyCellReports
open scoped Classical



variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

noncomputable abbrev load (c : ℕ) (ex : Bool) :=
  localRecords N ex (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun v => cell v = c)

/-- A public row contributes one entry before the guard is expanded. All final
physical incidence ties together contribute at most one more local record
count, even in a cell containing self-loops or empty cables. -/
theorem record_count_le (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    (directory owner N cell siteID edgeID portID state c reports).records.length ≤ 2*load N cell state c false := by
  let is := sites siteID owner c
  let rows (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
    binding N cell siteID edgeID portID state v
  change (is.flatMap rows).length ≤ _
  rw [List.length_flatMap]
  apply ordered_sum_le N state false (fun v => cell v = c) is (sites_nodup _ _ _) (fun v hv =>
    (ho v).symm.trans (site_owner siteID owner hv)) (fun v => (rows v).length) 2
  intro v _
  let one := localRecords N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun u => u = v)
  have h1 : (state v).rows.length ≤ one := by
    apply le_trans ?_ (site_load_le N state v).1
    unfold Site.staticNodes Directory.recordNodes
    omega
  have h2 := tieRows_le N false (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad) (fun _ => True) v
  let equiv : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  have cardEq : Fintype.card (Incident N v) + Fintype.card (Attached N v) = tieRows N (fun _ => True) v := by
    unfold tieRows
    apply congrArg₂ (· + ·) _ rfl
    convert! Fintype.card_congr equiv using 1
    congr! 2
  have ht : (binding N cell siteID edgeID portID state v).length ≤ one := by
    rw [binding,Placement.length_ties,cardEq]
    exact h2
  simp only [rows,List.length_append,Site.placedRows,List.length_map,two_mul]
  exact Nat.add_le_add h1 ht

/-- Report serialization contains exactly one fixed-width word per gadget. -/
theorem countFields_digits (base gadgets w : ℕ) :
    ((countFields base gadgets w).map List.length).sum = gadgets*w := by
  simp [countFields,List.map_ofFn,Function.comp_def]

/-- The actual compiler directory has its public, one-copy table, traversal
and list-length bounds at the paper's private-cell scales. -/
theorem compiler_static (c base gadgets digits M E : ℕ) (ho : ∀ v, owner (siteID v) = cell v)
    (schema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hw : digits ≤ M+1) :
    let dir := directory owner N cell siteID edgeID portID state c (countFields base gadgets digits)
    dir.StaticBounds 1026 M ∧ Packet.storedMass dir ≤ 1026*(M+1)^2 ∧
      dir.records.length ≤ 4*(M+E+1)^3 ∧ dir.reportedCounts.length ≤ 4*(M+E+1)^3 ∧ dir.visitCount ≤ M := by
  intro dir
  obtain ⟨rec,box,store,visit⟩ := directory_load owner N cell siteID edgeID portID state c _ ho schema
  have len := record_count_le N cell siteID edgeID portID owner state c (countFields base gadgets digits) ho
  have square : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos M)
  have hs : M ≤ 1026*(M+1)^2 := (Nat.le_succ M).trans (square.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hc : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) (M+E+1))
  have hreport : dir.reportedCounts.length = gadgets := countFields_length _ _ _
  have hdigits : dir.reportWidth = gadgets*digits := countFields_digits _ _ _
  refine ⟨⟨?_,?_,?_,?_⟩,store.trans (hpub.trans hs),?_,?_,visit.trans hexp⟩
  · have h := Nat.mul_le_mul_left 1026 hpub
    have t := Nat.mul_le_mul_left 1026 square
    change dir.recordMass ≤ 1026*load N cell state c false+1 at rec
    omega
  · exact box.trans ((Nat.add_le_add_right hpub _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  · rw [hdigits]
    exact (Nat.mul_le_mul hg hw).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by decide))
  · exact hreport.le.trans (hg.trans (Nat.le_mul_of_pos_left _ (by decide)))
  · exact len.trans ((Nat.mul_le_mul_left 2 hpub).trans (Nat.mul_le_mul (by decide) ((Nat.le_succ M).trans hc)))
  · exact hreport.le.trans (hg.trans (hc.trans (Nat.le_mul_of_pos_left _ (by decide))))

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicCell
section
/-! # Public geometry load of the true final sorted site packet

Only public row words, guards, and the references to one-copy boxes are
charged in this pass. A private bottom truth table can be large while its
box contributes a single public reference. The final incidence bindings
add one fixed public equality for each live incident word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse InheritedBank Finset
open scoped Classical




variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
  (owner : Fin s → ℕ) (state : N.Site → Site)

/-- The public row and box-reference load used by the stable geometry frame. -/
noncomputable def publicLoad (c : ℕ) :=
  localRecords N false (fun v => (state v).publicNodes) (fun _ => 0) (fun v => cell v = c)

noncomputable abbrev singleton (v : N.Site) :=
  localRecords N false (fun u => (state u).publicNodes) (fun _ => 0) (fun u => u = v)

private theorem group (c : ℕ) (ho : ∀ v, owner (siteID v) = cell v) (f : N.Site → ℕ) (C : ℕ)
    (one : ∀ v, f v ≤ C*singleton N state v) :
    ((sites siteID owner c).map f).sum ≤ C*publicLoad N cell state c := by
  let near := univ.filter fun v => cell v = c
  have h : (fun v => cell v = c) = (fun u => id u ∈ near) := by funext v; apply propext; simp [near]
  rw [publicLoad,h,localRecords_near,mul_sum,← List.sum_toFinset _ (sites_nodup siteID owner c)]
  apply (sum_le_sum (fun v _ => one v)).trans
  exact sum_le_sum_of_subset (fun v hv => by simpa [near] using (ho v).symm.trans (site_owner siteID owner (List.mem_toFinset.mp hv)))

private theorem site_le (v : N.Site) : (state v).publicNodes ≤ singleton N state v := by
  simp [singleton,localRecords,testedWidth,boxCost,recordCost]
  omega

/-- The public row-order cost of the final bindings uses the sparse structural
tile count, even if a previously supplied private factor table is much larger. -/
theorem binding_count_public (v : N.Site) :
    (binding N cell siteID edgeID portID state v).length ≤ singleton N state v := by
  rw [binding,Placement.length_ties]
  apply le_trans ?_ (tieRows_le N false (fun u => (state u).publicNodes) (fun _ => 0) (fun _ => True) v)
  unfold tieRows
  apply Nat.add_le_add_right
  let eq : Incident N v ≃ {z : N.Edge // True ∧ (N.src z = v ∨ N.dst z = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  convert! (Fintype.card_congr eq).le using 1
  congr! 2

/-- The actual final public wiring word sequence, its guard syntax, and all
stored-box *references* have linear size in the public-only physical load. -/
theorem directory_public_load (c : ℕ) (reports : List (List ℕ)) (ho : ∀ v, owner (siteID v) = cell v) :
    let dir := directory owner N cell siteID edgeID portID state c reports
    let M := publicLoad N cell state c
    (Packet.fieldList Packet.record dir.records).length ≤ 10*M+1 ∧
      dir.recordMass ≤ 1026*M+1 ∧ dir.boxes.length ≤ M := by
  intro dir M
  let is := sites siteID owner c
  let extra := binding N cell siteID edgeID portID state
  let rs (v : N.Site) := (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++ extra v
  have each (v : N.Site) :
      ((rs v).flatMap Packet.record).length ≤ 10*singleton N state v ∧
      Directory.recordNodes (rs v) ≤ 1026*singleton N state v ∧ (state v).boxes.length ≤ singleton N state v := by
    let s := state v
    let placed := s.placedRows (off N cell siteID state v) (firstBox siteID owner state v)
    have words : (placed.flatMap Packet.record).length = (s.rows.flatMap Packet.record).length := by
      simp [placed,Site.placedRows,List.length_flatMap,Function.comp_def]
    have guards : Directory.recordNodes placed = Directory.recordNodes s.rows := by
      simp only [placed,Site.placedRows,Directory.recordNodes,List.length_map,List.map_map,Function.comp_def,
        Record.rebaseBox_guardMassBound,guardShift]
    have h := equalityCosts (extra v) (by
      intro r hr; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr; exact ⟨_,_,_,_,rfl⟩)
    have links : (extra v).length ≤ singleton N state v := binding_count_public N cell siteID edgeID portID state v
    have ht := site_le N state v
    change (Packet.fieldList Packet.record s.rows).length + Directory.recordNodes s.rows + s.boxes.length ≤ _ at ht
    simp only [Packet.fieldList,List.length_cons] at ht
    change ((placed++extra v).flatMap Packet.record).length ≤ _ ∧ Directory.recordNodes (placed++extra v) ≤ _ ∧ s.boxes.length ≤ _
    rw [List.flatMap_append,List.length_append,words,h.1,Directory.recordNodes_append,guards,h.2]
    omega
  have words := group N cell siteID owner state c ho _ 10 (fun v => (each v).1)
  have guards := group N cell siteID owner state c ho _ 1026 (fun v => (each v).2.1)
  have boxes : (is.map (fun v => (state v).boxes.length)).sum ≤ M := by
    simpa only [one_mul] using group N cell siteID owner state c ho _ 1 (fun v => by simpa only [one_mul] using (each v).2.2)
  have records : dir.records = is.flatMap rs := rfl
  refine ⟨?_,(Directory.mergeSites_recordMass is _ rs reports).le.trans (Nat.add_le_add_right guards _),?_⟩
  · simp only [Packet.fieldList,List.length_cons,records,List.flatMap_assoc,List.length_flatMap]
    exact Nat.succ_le_succ (by simpa only [List.length_flatMap] using words)
  · change (is.flatMap fun v => (state v).boxes).length ≤ M
    exact (List.length_flatMap ..).le.trans boxes

/-- A site's marked geometry word tape occupies exactly its stored public
record word count, prior to final relocation. -/
theorem markedWords_le_public (s : Site) : s.markedWords.length ≤ s.publicNodes := by
  have h (r : Record) : (marked r).length = (Packet.record r).length := by
    have eq := congrArg List.length (marked_move 0 0 r)
    rw [List.length_map,recordWordLength] at eq
    exact eq
  have lengths : s.markedWords.length = (s.rows.flatMap Packet.record).length := by
    simp [Site.markedWords,List.length_flatMap,h]
  rw [lengths]
  have size := s.packetRows_le_publicNodes
  simp only [Packet.fieldList,List.length_cons] at size
  omega

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkHistogram
section
/-! # Work operands from the actual named histogram guess

The total count used by the origin and terminal programs is the sum of the
selected histogram. The individual paid counts are already wires of the
branch encoder. No new matched-count advice is required.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing ParseBatchSort VPVNP.VerifierNetwork Word Shortening Epoch Cover
open PackedHistoryCircuit.Normalized


open scoped Classical

variable {S σ : Type*} [Fintype S] [Fintype σ] {count w : ℕ} (hist : Frame σ (S × Fin count × Fin w))

private noncomputable def optional (z : S × Option (Fin count) × Fin w) : (S × Fin count × Fin w) ⊕ Unit :=
  match z.2.1 with
  | none => .inr ()
  | some i => .inl (z.1,i,z.2.2)

/-- Recover the matched total and every paid multiplicity from the shared
physical guess columns. The total needs only the width of the accepted word. -/
theorem exists_counts :
    ∃ f : Frame σ (S × Option (Fin count) × Fin w), f.size ≤ hist.size + 2 +
      Fintype.card S*(2*count+1)*(100*(w+1)^2) ∧
      ∀ x a, let h := fun i => value (fun j => hist.eval x (a,i,j))
        (∑ i, h i) < 2^w → ∀ i : Option (Fin count),
          value (fun j => f.eval x (a,i,j)) = i.elim (∑ t, h t) h := by
  let src := (parallelFrame hist OAI.Computability.BorderVNP.Packing.BankJoint.zero).select optional
  let expr := totalExpr (List.finRange count)
  obtain ⟨sum,hs,hf⟩ := exists_words (Frame.initial (id : S × Option (Fin count) × Fin w → _)) id (fun _ => expr)
  let pick (z : S × Option (Fin count) × Fin w) : (S × Option (Fin count) × Fin w) ⊕ (S × Fin w) :=
    z.2.1.elim (.inr (z.1,z.2.2)) (fun _ => .inl z)
  let f := (sum.withInput.select pick).subst src
  have hsrc : src.size ≤ hist.size+1 := by
    simpa only [src,Frame.select_size,parallelFrame_size] using Nat.add_le_add_left (OAI.Computability.BorderVNP.Packing.BankJoint.zero_size (σ := σ)) hist.size
  have cost : sum.size ≤ 1 + Fintype.card S*(2*count+1)*(100*(w+1)^2) := by simpa [expr,total_nodes] using hs
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    omega
  · intro x a h fit i
    cases i with
    | some i => simp [f,pick,src,optional,h]
    | none =>
      let env := fun i => value (fun j => src.eval x (a,i,j))
      have he (i : Fin count) : env (some i) = h i := by simp [env,h,src,optional]
      have hsum : ((List.finRange count).map (env ∘ some)).sum = ∑ t,h t := by
        rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => he i
      have hg := hf (src.eval x) a
      simp only [Frame.initial_eval,id_eq] at hg
      have hh := hg (total_fits env _ (hsum.trans_lt fit))
      simpa only [f,pick,Frame.subst_eval,Frame.select_eval,Option.elim_none,Frame.withInput_eval_inr]
        using hh.trans ((total_value env _).trans hsum)

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

/-- On the selected real histogram, the sum gate reads the matched count and
each paid template reads its own multiplicity. -/
theorem named_counts {src : Frame σ (((I → Deck (lev+1)) × B) × Fin e.count × Fin w)} {x : σ → Bool}
    (read : src.eval x = NamedReceipt.word s room q)
    (f : Frame σ (((I → Deck (lev+1)) × B) × Option (Fin e.count) × Fin w))
    (hf : ∀ a, let h := fun i => value (fun j => src.eval x (a,i,j))
      (∑ i, h i) < 2^w → ∀ t : Option (Fin e.count), value (fun j => f.eval x (a,t,j)) = t.elim (∑ i, h i) h) :
    ∀ a (t : Option (Fin e.count)), value (fun j => f.eval x (a,t,j)) = t.elim (s.matched a) (q a).val := by
  intro a t
  have h (i : Fin e.count) : value (fun j => src.eval x (a,i,j)) = (q a).val i := by
    rw [read]
    exact (NamedReceipt.word_value s room q a i).symm
  have ht : ∑ i, (q a).val i = s.matched a := (profile_iff_total (q a).val).mp (q a).property
  have hh := hf a
  dsimp only at hh
  simp only [h,ht] at hh
  exact hh (room a) t

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkStep
section
/-! # Permanent work/extent output of the actual named crossing node

The circuit reads the extents in the child rectangles, the physical guess
bits, and the stored cable rows. Its choice depends only on the static row
shapes and the port naming. Every attained dense output then has both
arithmetic words at its genuine site number.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)
local notation3 "sites" => siteCapacity e (k*V) n

/-- Pin aliases and static port attachment fields of the common gate input.
The geometry front-end and its validity bit may have been produced jointly
with other retained block operands. -/
structure NodeFields (B σ : Type) where
  /-- Input pin for one bit of the program extent at a given child site row. -/
  child : Fin k × Fin V × Fin w → σ
  /-- Input pin for a bit of the guessed multiplicity of a summand at a given seed. -/
  guess : A × Fin e.count × Fin w → σ
  /-- Input pins carrying the saved directory, including cable endpoints and widths. -/
  saved : Inputs B (siteCapacity e (k*V) n) E w w → σ
  /-- Site row to which each occupied external port slot is attached. -/
  host : Fin np → ℕ
  /-- Bit width of each external port slot, with zero width for unused slots on a valid input. -/
  width : Fin np → ℕ
  siteFit : siteCapacity e (k*V) n ≤ 2^w

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

noncomputable abbrev childRows := Frame.initial (Sum.inl ∘ a.child : Fin k × Fin V × Fin w → σ ⊕ Bool)
noncomputable abbrev guesses := Frame.initial (Sum.inl ∘ a.guess : A × Fin e.count × Fin w → σ ⊕ Bool)
noncomputable abbrev counts := (exists_counts (guesses e a)).choose
noncomputable abbrev work := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose
abbrev physical := TerminalCells.endpointFields a.siteFit a.saved a.host a.width
noncomputable abbrev words := (exists_directory (physical e a) (work e seed a)).choose

/-- Literal arithmetic side output for the common selected history node. -/
noncomputable def node : Frame σ (Fin (siteCapacity e (k*V) n) × Bool × Fin w) :=
  (words e seed a).subst (constants σ)

/-- Only one copy of the work circuit and the virtual incidence scan is charged. -/
theorem node_size : (node e seed a).size ≤ 7 +
    Fintype.card A*((2*e.count+1) + birthNodes e)*(100*(w+1)^2) +
    (Views.frame (physical e a)).size + sites*3*(100*(w+1)^2) := by
  have hc := (exists_counts (guesses e a)).choose_spec.1
  have hw := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose_spec.1
  have he := (exists_directory (physical e a) (work e seed a)).choose_spec.1
  have hz := constants_size σ
  change (counts e a).size ≤ _ at hc
  change (work e seed a).size ≤ _ at hw
  change (words e seed a).size ≤ _ at he
  simp only [guesses,childRows,parallelRows,Frame.initial_size,Frame.select_size,zero_add] at hc hw
  rw [Nat.mul_add (Fintype.card A) (2*e.count+1) (birthNodes e),Nat.add_mul]
  simp only [node,Frame.subst_size]
  omega

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
local notation3 "seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)
local notation3 "site" => siteRows e s.input (parallelName names) seedID
local notation3 "program" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => old z.1 z.2) cuts
local notation3 "savedN" => ((s.result e q).dense pdir.cables).pack.layout

/-- Specialization to the actual named branch, including its dense cable save.
The external site pointers, widths and holes come from the static public
port rectangle. No private work word is supplied for the successor. -/
theorem node_covers (room : ∀ t, s.matched t < 2^w) (x : σ → Bool)
    (hsite : pdir.sites = site)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents savedN pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (addr : ∀ p, src.host (port p) = (pdir.dense.sites ((savedN).attach p)).val)
    (sizes : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0) (space : ∀ v, (program v).size < 2^w) :
    Covers pdir.dense.sites (fun v => (program v).work) (column (node e seedID src) false) x ∧
      Covers pdir.dense.sites (fun v => (program v).size) (column (node e seedID src) true) x := by
  let y := (constants σ).eval x
  have prev := parallel_covers names (fun i v => (old i v).size) (childRows e src) y
    (fun i => by
      obtain ⟨hl,hh⟩ := childOK i
      constructor
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hl
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hh)
  have gg : (guesses e src).eval y = NamedReceipt.word s room q := by
    funext i
    simpa only [guesses,Frame.initial_eval,Function.comp_apply,y,constants_eval,Sum.elim_inl] using congrFun hist i
  have hh := named_counts e s room q gg (counts e src) ((exists_counts (guesses e src)).choose_spec.2 y)
  have cw := (exists_round e seedID (parallelRows (childRows e src)) (counts e src)).choose_spec.2 s.input s.label
    s.perm s.orient (0,false) q binName position (parallelName names) pdir.cables port _ cuts y prev hh (hsite ▸ space)
  have cp := TerminalCells.named_endpoints src.siteFit src.saved src.host src.width savedN pdir.dense.sites
    pdir.dense.cables pdir.dummy port x ready addr sizes fits holes
  simp only [Directory.dense_sites] at cp ⊢
  have hin (v) : (program v).incoming = incoming savedN v :=
    (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position pdir.sites pdir.cables port
      (fun z => old z.1 z.2) cuts v).trans (dense_incoming (s.result e q).pack.layout pdir.cables v).symm
  rw [← hsite] at cw
  have ⟨_,hw,he⟩ := (exists_directory (physical e src) (work e seedID src)).choose_spec
  have ok := directory_covers (physical e src) (work e seedID src) savedN pdir.sites pdir.dense.cables port cp
    program hin cw space (words e seedID src) (hw y) (he y)
  have transfer (b : Bool) (length : (savedN).Site → ℕ)
      (h : Covers pdir.sites length (column (words e seedID src) b) y) :
      Covers pdir.sites length (column (node e seedID src) b) x := by
    obtain ⟨live,unused⟩ := h
    constructor
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using live
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using unused
  exact ⟨transfer false _ ok.1,transfer true _ ok.2⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkJoint
section
/-! # Work-width side output of a shared geometric node

The old width words, selected histogram, and saved endpoint pointers are
literal aliases in the joint selected-node frame. The geometric pass runs
once, and its guard and directory remain available for the following node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]

/-- Previous geometry, both previous site widths and the current guessed profile. -/
abbrev WidthInput (Old A : Type) (k V count w : ℕ) :=
  (Fin k × (Old ⊕ (Fin V × Bool × Fin w))) ⊕ (A × Fin count × Fin w)

/-- Geometric result of the normalized saved node in its padded rectangles. -/
abbrev SavedPins (B : Type) (V E w : ℕ) := Fin E ⊕ Raw B V E w w

local notation3 "outV" => siteCapacity e (k*V) n
local notation3 "Pre" => WidthInput Old A k V e.count w
local notation3 "Geo" => SavedPins B outV E w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

/-- Read the extents from the child inputs, the actual guess from the current
node, and the endpoint fields from its newly emitted geometric directory. -/
def jointFields : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B
    (WidthInput Old A k V e.count w ⊕ (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit)) where
  child z := .inl (.inl (z.1,.inr (z.2.1,true,z.2.2)))
  guess z := .inl (.inr z)
  saved z := .inr (.inl (.inr (.inr z)))
  host := host
  width := width
  siteFit := fit

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

noncomputable abbrev shape : Frame Pre (Geo ⊕ Unit) := geom.subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The selected geometric circuit and its true width emitter, with one
common evaluation of the predecessor and newly saved endpoint pins. -/
noncomputable def jointNode : Frame (WidthInput Old A k V e.count w)
    ((SavedPins B (siteCapacity e (k*V) n) E w ⊕ (Fin (siteCapacity e (k*V) n) × Bool × Fin w)) ⊕ Unit) :=
  Retained.joint (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit))

theorem jointNode_size : (jointNode e seed host width fit geom).size =
    geom.size + (node e seed (jointFields (Old := Old) (B := B) (E := E) e host width fit)).size := by
  simp [jointNode,Retained.joint_size,shape]

/-- The stored widths are precisely the gate result on the assigned old rows,
current histogram, and selected saved geometry of this same node. -/
theorem jointNode_words (x : Pre → Bool) (i : Fin (siteCapacity e (k*V) n)) (b : Bool) (j : Fin w) :
    (jointNode e seed host width fit geom).eval x (.inl (.inr (i,b,j))) =
      (node e seed (jointFields e host width fit)).eval
        (Sum.elim x ((shape e geom).eval x)) (i,b,j) := by
  have h := Retained.joint_words (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit)) x (i,b,j)
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa only [jointNode,hx] using h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPorts
section
/-! # Static port columns throughout the work-width replay

An argument keeps its host row through a subdivision and dense save. When
child rectangles are concatenated its new public host row acquires only
the child's rectangle offset. Thus the incidence scan can use constant
argument pointer/width columns fixed before any histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Public exterior pointer and width columns, independent of the selected histogram. -/
structure Ports (n : ℕ) where
  /-- Site row stored as the attachment pointer for each port slot. -/
  host : Fin n → ℕ
  /-- Width in bits of the port at each slot, including zero-width vacant slots. -/
  width : Fin n → ℕ

/-- Physical correctness of the static port columns, including unoccupied
slots. The host field of an empty port is irrelevant to the virtual scan. -/
structure Ports.Reads {n V D : ℕ} (p : Ports n) {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (sites : N.Site ↪ Fin V) (id : P ↪ Fin n) : Prop where
  attach : ∀ a, p.host (id a) = (sites (N.attach a)).val
  size : ∀ a, p.width (id a) = bits a
  hole : ∀ i, i ∉ Set.range id → p.width i = 0

/-- The fixed port header of a parallel/sewn stage. The child pointer
offsets use the entire public site rectangle, including holes. -/
def Ports.parallel {n : ℕ} (p : Ports n) (k V : ℕ) : Ports (k*n) where
  host i := let z := finProdFinEquiv.symm i; z.1.val*V+p.host z.2
  width i := p.width (finProdFinEquiv.symm i).2

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

/-- Static exterior words of the selected dense output, obtained entirely
from the input columns and the fixed row-major placement. -/
theorem Ports.sewn (hs : pdir.sites = siteRows e s.input (parallelName names) seed)
    (old : ∀ i, p.Reads (child i).pack.layout (names i) id)
    (holes : ∀ i, i ∉ Set.range id → p.width i = 0) :
    (p.parallel k V).Reads ((s.result e q).dense pdir.cables).pack.layout pdir.dense.sites (Parallel.portRows k id) := by
  have pair (i : Fin k) (a : P) : finProdFinEquiv.symm (Parallel.portRows k id (i,a)) = (i,id a) :=
    finProdFinEquiv.symm_apply_apply _
  constructor
  · rintro ⟨i,a⟩
    simp only [Ports.parallel,pair,(old i).attach,Directory.dense_sites,hs]
    change i.val*V+(names i ((child i).pack.layout.attach a)).val = (names i ((child i).pack.layout.attach a)).val+V*i.val
    ac_rfl
  · rintro ⟨i,a⟩
    simpa only [Ports.parallel,pair] using (old i).size a
  · intro z hz
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr : r ∉ Set.range id := by rintro ⟨a,rfl⟩; exact hz ⟨(i,a),rfl⟩
    simpa only [Ports.parallel,Equiv.symm_apply_apply] using holes r hr

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

omit [NeZero D] in
/-- Subdivision leaves the argument pointers at the original retained sites. -/
theorem Ports.subdivide (old : p.Reads N rows.site id) :
    p.Reads (N.subdivide route) (rows.subdivide route extra fits).site id := by
  exact ⟨old.attach,old.size,old.hole⟩

omit [NeZero D] [Field K] in
/-- Flattening an inner epoch only changes the exterior argument type. Its
source header and all its numerical row values are reused. -/
theorem Ports.flatten {b : ℕ} (pack : Pack D (Port k P b) (Adaptive.width bits k b) K)
    (sites : pack.layout.Site ↪ Fin V) (port : Port k P b ↪ Fin np) (old : p.Reads pack.layout sites port) :
    p.Reads (flattenPack b pack).layout sites (Flat.portRows b port) := by
  constructor
  · intro a; exact old.attach ((portEquiv k P b).symm a)
  · intro a
    change p.width (port ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (old.size ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply old.hole i
    rintro ⟨u,rfl⟩
    apply hi
    exact ⟨portEquiv k P b u,congrArg port ((portEquiv k P b).symm_apply_apply u)⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
section
/-! # Fixed argument columns on all stages of an epoch

The public port directory at a stage consists of one copy of the previous
directory for every child. Only the static site rectangle size determines
its host displacements. Flattening retains the same integers and changes
their argument labels.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- A length-only port header with its public argument enumeration. -/
structure PortTable (P : Type) where
  /-- Number of allocated rows in the argument directory, including vacant rows. -/
  count : ℕ
  /-- Assign each argument its distinct public directory row. -/
  row : P ↪ Fin count
  /-- Stored attachment pointer and bit width for every allocated row. -/
  fields : Ports count

/-- Concatenate argument directories in the stage's child order. -/
def PortTable.parallel {P : Type} (p : PortTable P) (fan sites : ℕ) : PortTable (Fin fan × P) :=
  ⟨fan*p.count,Parallel.portRows fan p.row,p.fields.parallel fan sites⟩

/-- Fixed header for each of the recursively nested internal-stage argument types. -/
def PortTable.path {P : Type} (p : PortTable P) (fan : ℕ) (sites : ℕ → ℕ) :
    (j : ℕ) → PortTable (Port fan P j)
  | 0 => p
  | j+1 => (p.path fan sites j).parallel fan (sites j)

/-- Reindex the root's port labels by their row-major leaf, preserving its
physical slot header for the next outer epoch. -/
def PortTable.flatten {P : Type} {k : ℕ} (b : ℕ) (p : PortTable (Port k P b)) : PortTable (Fin (k^b) × P) :=
  ⟨p.count,Flat.portRows b p.row,p.fields⟩

/-- Static width words, including the unique zero width at each unused row. -/
structure PortTable.Widths {P : Type} (p : PortTable P) (bits : P → ℕ) (w : ℕ) : Prop where
  live : ∀ a, p.fields.width (p.row a) = bits a
  holes : ∀ i, i ∉ Set.range p.row → p.fields.width i = 0
  fit : ∀ i, p.fields.width i < 2^w

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

/-- The original widths and all unused slots survive flattening. -/
theorem PortTable.Widths.flatten {P : Type} {k b w : ℕ} {p : PortTable (Port k P b)} {bits : P → ℕ}
    (h : p.Widths (width bits k b) w) : (p.flatten b).Widths (fun a => bits a.2) w := by
  constructor
  · intro a
    change p.fields.width (p.row ((portEquiv k P b).symm a)) = bits a.2
    simpa only [Equiv.apply_symm_apply] using (h.live ((portEquiv k P b).symm a)).trans (width_portEquiv bits k b _)
  · intro i hi
    apply h.holes i
    rintro ⟨v,rfl⟩
    exact hi ⟨portEquiv k P b v,congrArg p.row ((portEquiv k P b).symm_apply_apply _)⟩
  · exact h.fit

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenOldPorts
section
/-! # Grouped port pointers on the actual parallel source, before shortening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Cover Crossing Shortening Shortening.PublicParallel PackedHistoryCircuit.Normalized
open scoped Classical

variable {D k V np lev w : ℕ} {P I K : Type} [Fintype I] {bits : P → ℕ}
    (children : Fin k → PlacedPack D P bits K I lev) (sites : ∀ j,(children j).pack.layout.Site ↪ Fin V)
    (port : P ↪ Fin np) (header : Ports np)

/-- Every original argument occupies its fixed parallel port slot. Its physical
host is the child's host displaced by the full child site rectangle. -/
theorem Ports.raw_parallel (old : ∀ j,header.Reads (children j).pack.layout (sites j) port)
    (width : (PortTable.mk np port header).Widths bits w) :
    (header.parallel k V).Reads (raw children).layout (parallelName sites) (Parallel.portRows k port) := by
  have full := width.parallel k V
  refine ⟨?_,full.live,full.holes⟩
  rintro ⟨j,p⟩
  change (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).1.val*V+
    header.host (finProdFinEquiv.symm (finProdFinEquiv (j,port p))).2 =
      (parallelName sites ⟨j,(children j).pack.layout.attach p⟩).val
  rw [finProdFinEquiv.symm_apply_apply,(old j).attach]
  change _+_ = _+V*j.val
  ac_rfl

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedInheritedWorkCapacity
section
/-! # Source record caps for the computed permanent work and extent words

The individual extent contains the work and one physical incidence area.
The merged cell additionally contains its canonical private and exterior
wires. Both fit the actual selected tile cap by fixed constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized CellAddresses InheritedBank


open scoped Classical

variable {D : ℕ} {P : Type} {T : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (state : N.Site → Site) (owner : N.Site → T) (bound : ℕ)

/-- The physical expanded-record budget pays for each work prefix and each
incidence bit at its owning tile. -/
theorem size_le_cap (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ t, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => owner v = t) ≤ bound) (v : N.Site) : (state v).size ≤ 2*bound := by
  let one := localRecords N true (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad) (fun u => u=v)
  have h1 : (state v).work ≤ one := (Nat.le_add_right _ _).trans (site_load_le N state v).2
  have h2 : (state v).incoming ≤ one := (hin v).le.trans
    (wireCapacity_le N id v (fun u => (state u).staticNodes) (fun u => (state u).expandedLoad))
  have hb : one ≤ bound := (localRecords_mono N true _ _ (fun u hu => congrArg owner (show u = v from hu))).trans
    (cap (owner v))
  exact (Nat.add_le_add (h1.trans hb) (h2.trans hb)).trans_eq (two_mul bound).symm

/-- The real merged cell directory with exactly the computed widths fits the
word addressing budget whenever three times the owning record cap fits. -/
theorem cell_room {C : Type} (cell : N.Site → C) (hin : ∀ v, (state v).incoming = incoming N v)
    (cap : ∀ c, localRecords N true (fun v => (state v).staticNodes) (fun v => (state v).expandedLoad)
      (fun v => cell v = c) ≤ bound) {w : ℕ} (fit : 3*bound < 2^w) (c : C) :
    guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w :=
  (merged_bank_capacity N state cell c hin).trans_lt ((Nat.mul_le_mul_left 3 (cap c)).trans_lt fit)

variable {K : Type*} {I : Type} [Fintype I] {lev w : ℕ} (p : PlacedPack D P bits K I lev)

/-- A true cumulative cap on the selected placed pack supplies the exact
word-fit hypothesis of the work circuit. -/
theorem size_lt_of_within (site : p.pack.layout.Site → Site)
    (hin : ∀ v, (site v).incoming = incoming p.pack.layout v)
    (h : RecordsWithin p ⟨fun v => (site v).staticNodes,fun v => (site v).expandedLoad⟩ true bound)
    (room : 2*bound < 2^w) (v : p.pack.layout.Site) : (site v).size < 2^w := by
  apply (size_le_cap p.pack.layout site (fun v => productAddress lev (p.site v)) bound hin _ v).trans_lt room
  intro t
  exact (Nat.le_add_left _ 1).trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedProgramBoxRoster
section
/-! # Public physical slot of each stored private factor

The rectangle for every seed is complete on every accepted histogram. Its
paid sites store one immutable template table even for multiplicity zero.
The old part of the rectangle keeps its original descriptors and its holes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.StaticRows Shortening.PublicParallel CellSparse
open scoped Classical

/-- Every retained program has precisely its birth site's one-copy factor tables. -/
theorem Site.Retention.boxes_eq {a s : Site} (h : a.Retention s) : s.boxes = a.boxes := by
  induction h <;> first | rfl | assumption

/-- All stages of this lineage refer to the same immutable factor bodies. -/
theorem Site.Lineage.boxes_eq_birth {w : ℕ} (s : Site.Lineage w) : s.program.boxes = s.birth.boxes :=
  s.retention.boxes_eq

namespace BoxRoster

/-- A fixed padded table specifies the real box bodies and fills every
unoccupied physical site with an empty list. -/
structure Realizes {X α : Type*} {s : ℕ} (row : X ↪ Fin s) (bodies : X → List α)
    (known : Fin s → List α) : Prop where
  live : ∀ v, known (row v) = bodies v
  hole : ∀ i, i ∉ Set.range row → known i = []

/-- Exact equality with the slot lookup used by the final sorted cell. -/
theorem Realizes.slots_eq {X : Type} {α : Type*} {s : ℕ} {row : X ↪ Fin s} {bodies : X → List α}
    {known : Fin s → List α} (h : Realizes row bodies known) (i : Fin s) :
    FinalCell.slots row bodies i = known i := by
  by_cases present : ∃ v, row v = i
  · obtain ⟨v,rfl⟩ := present
    rw [FinalCell.slots,Function.partialInv_left row.injective]
    exact (h.live v).symm
  · have hx : Function.partialInv row i = none := by
      cases he : Function.partialInv row i with
      | none => rfl
      | some v => exact (present ⟨v,(row.injective.isPartialInv v i).mp he⟩).elim
    rw [FinalCell.slots,hx,h.hole i present]
    rfl

/-- Reindex the padded public array along its scheduled capacity equality. -/
theorem Realizes.reindex {X α : Type*} {s t : ℕ} {a : X ↪ Fin s} {body : X → List α}
    {known : Fin s → List α} (h : Realizes a body known) (b : X ↪ Fin t) (f : Fin t ≃ Fin s)
    (eqn : ∀ v, f (b v) = a v) : Realizes b body (known ∘ f) := by
  constructor
  · intro v
    rw [Function.comp_apply,eqn,h.live]
  · intro r hr
    apply h.hole
    rintro ⟨v,hv⟩
    exact hr ⟨v,f.injective ((eqn v).trans hv)⟩

/-- Child-major rectangle of the previous public descriptors. -/
def parallel {α : Type*} {k s : ℕ} (known : Fin k → Fin s → List α) (r : Fin (k*s)) :=
  let z : Fin k × Fin s := finProdFinEquiv.symm r
  known z.1 z.2

/-- Each old slot stays live or empty at its exact parallel site index. -/
theorem Realizes.parallel {α : Type*} {k s : ℕ} {X : Fin k → Type*} {row : ∀ j, X j ↪ Fin s}
    {body : ∀ j, X j → List α} {known : Fin k → Fin s → List α} (h : ∀ j, Realizes (row j) (body j) (known j)) :
    Realizes (parallelName row) (fun v => body v.1 v.2) (BoxRoster.parallel known) := by
  constructor
  · rintro ⟨j,v⟩
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,row j v))) = _
    rw [Equiv.symm_apply_apply]
    exact (h j).live v
  · intro i absent
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    change (fun z : Fin k × Fin s => known z.1 z.2) (finProdFinEquiv.symm (finProdFinEquiv (j,r))) = []
    rw [Equiv.symm_apply_apply]
    apply (h j).hole
    rintro ⟨v,rfl⟩
    exact absent ⟨⟨j,v⟩,rfl⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The body fixed by each publicly named template. Its paid entry uses the
actual crossing identity's coefficient dictionary, for all profile counts. -/
noncomputable def template : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨a,v⟩) => [[PaidBox.tableFactor e number a v]]

/-- Static descriptor rectangle after a complete seed population is installed. -/
noncomputable def sewn {s n : ℕ} (known : Fin s → List (List Factor)) (i : Fin (siteCapacity e s n)) :=
  match (finSumFinEquiv.symm i : Fin s ⊕ Fin (n*Fintype.card (TemplateSite e))) with
  | .inl r => known r
  | .inr t => template e number ((Fintype.equivFin _).symm (finProdFinEquiv.symm t).2)

/-- The native site roster after the fixed sequence of inner rectangles. At
each combining step the same predecessor array appears once per physical child. -/
noncomputable def steps {b k : ℕ} {V : ℕ → ℕ} (seeds : Fin b → ℕ)
    (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (seeds i))
    (base : Fin (V 0) → List (List Factor)) : (j : ℕ) → Fin (V j) → List (List Factor)
  | 0 => base
  | j+1 => if h : j<b then fun r =>
      let ix : Fin b := ⟨j,h⟩
      sewn (s := k*V j) (n := seeds ix) e number
        (parallel (k := k) (s := V j) (fun _ => steps seeds rect base j)) (Fin.cast (rect ix) r)
    else fun _ => []

variable [NeZero D] {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
    (first : Fin D × Bool) (q : Counts e p bin perm) (names : A → ℕ) {s n ne np : ℕ}
    (oldSite : p.layout.Site ↪ Fin s) (seed : A ≃ Fin n) {ns : ℕ}
    (used : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edge : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- One actual physical combining step realizes the predetermined rectangle,
including all holes. No multiplicity or cable assignment enters its box roster. -/
theorem sewn_realizes (known : Fin s → List (List Factor)) (ho : Realizes oldSite (fun v => (old v).boxes) known) :
    let site := siteRows e p oldSite seed.toEmbedding
    Realizes site (fun v => (roundSites e p bin perm positive first q names number used edge port old cuts v).boxes)
      (sewn (n := n) e number known) := by
  intro site
  constructor
  · rintro (v|⟨a,t⟩)
    · have key : site (.inl v) = finSumFinEquiv (.inl (oldSite v)) := rfl
      simpa only [key,sewn,Equiv.symm_apply_apply,roundSites,Site.retain] using ho.live v
    · have key : site (.inr ⟨a,t⟩) = finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ t))) := rfl
      simp only [key,sewn,Equiv.symm_apply_apply]
      rcases t with ⟨⟩ | u | ⟨i,v⟩ <;> rfl
  · intro i hi
    obtain ⟨r,rfl⟩ := finSumFinEquiv.surjective i
    rcases r with r | z
    · rw [sewn,Equiv.symm_apply_apply]
      apply ho.hole
      rintro ⟨v,rfl⟩
      exact hi ⟨.inl v,rfl⟩
    · obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨a,rfl⟩ := seed.surjective a
      obtain ⟨t,rfl⟩ := (Fintype.equivFin (TemplateSite e)).surjective t
      exact (hi ⟨.inr ⟨a,t⟩,rfl⟩).elim

end BoxRoster
end Packing.Inherited

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Computability.BorderVNP.PackedFinalCellFields
section


/-! # Raw and local numeric bounds for the final sorted physical cell

The ordered private box directory keeps the original gadget identifiers. Only
the field bound on local wire addresses enters the expanded generator clock.
The public rows include each retained site program, its actual relocated box
prefix, and every physical cable/argument tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank BankBoxOrdinal DiagonalTallyCellReports
open scoped Classical



set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- All internally guessed cable bits and the allocated persistent site slabs. -/
noncomputable def privateBits (c : ℕ) := guessedSize N cell c + siteSize N cell c (fun v => (state v).size)

/-- The count block immediately follows all the physical external ports. -/
noncomputable def countBase (c : ℕ) := privateBits N cell state c + suppliedSize N cell c

private theorem count_addresses (b g w : ℕ) {bs : List ℕ} (h : bs ∈ countFields b g w) :
    bs.length = w ∧ ∀ x ∈ bs, x < b+g*w := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨List.length_ofFn,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  have h : (i.val+1)*w ≤ g*w := Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul,Nat.one_mul] at h
  have hj := j.isLt
  omega

private theorem firstBox_le {c : ℕ} {v : N.Site} (hv : v ∈ sites siteID owner c)
    (reports : List (List ℕ)) : firstBox siteID owner state v ≤
    (directory owner N cell siteID edgeID portID state c reports).boxes.length := by
  rw [directory_boxes,table_length,← site_owner siteID owner hv]
  unfold firstBox base
  apply Finset.sum_le_sum
  intro i _
  split_ifs with ha hb hb
  · rfl
  · exact False.elim (hb ha.1)
  all_goals exact Nat.zero_le _

private theorem mem_sum {i : ℕ} {xs : List ℕ} (h : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem factor_count (fs : List Factor) : fs.length ≤ (fs.map Factor.staticMass).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h : 1 ≤ f.staticMass := by
      cases f with
      | truth ws rs | sign ws rs | gadget ws rs => exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      | unary => exact le_refl 1
    simpa only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm fs.length 1] using Nat.add_le_add h ih

private theorem box_sizes (D : Directory) :
    D.boxes.length ≤ Packet.storedMass D ∧ ∀ fs ∈ D.boxes, fs.length ≤ Packet.storedMass D := by
  refine ⟨Nat.le_add_right ..,fun fs hs => (factor_count fs).trans ?_⟩
  let m := fun xs : List Factor => (xs.map Factor.staticMass).sum
  have hm : m fs ∈ D.boxes.map m := List.mem_map.mpr ⟨fs,hs,rfl⟩
  exact (mem_sum hm).trans (Nat.le_add_left _ D.boxes.length)

/-- The canonical cell subtotal word needs exactly the bits of a binary
integer up to the supplied cap. This bound applies directly to the selected,
merged and physically tied cell directory. -/
theorem directory_report_width (c gadgets cap order r : ℕ) (hr : 1 ≤ r) (hc : cap ≤ order) :
    ∀ bs ∈ (directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets (Nat.clog 2 (cap+1)))).reportedCounts,
      bs.length ≤ TeamScales.logWidth r order := by
  intro bs h
  rw [countField_length _ _ _ h,Packet.Emit.Finish.countWidth_eq]
  exact (Nat.size_le_size hc).trans (CellMacro.Generator.size_le_logWidth order r hr)

/-- The actual final merged packet meets both numeric restrictions of the
native compiler. The arbitrary global gadget ID bound occurs only in the
raw packet bound, which the native routine measures by its binary width. -/
theorem compiler_fields (c gadgets digits M E Z high : ℕ)
    (ho : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M)
    (hexp : load N cell state c true ≤ M) (hg : gadgets ≤ M+1) (hd : digits ≤ M+1)
    (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hfactors : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs,
      f.FieldBound (4*(M+E+1)^3) ∧ f.IDBound high) :
    let q := privateBits N cell state c
    let V := 4*(M+E+1)^3
    let dir := directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets digits)
    dir.CompactFields q V ∧ Packet.RawFields dir q (max V high) := by
  let q := privateBits N cell state c
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let dir := directory owner N cell siteID edgeID portID state c rs
  let V := 4*(M+E+1)^3
  change dir.CompactFields q V ∧ Packet.RawFields dir q (max V high)
  have hbank : base ≤ 3*M := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left _ hexp)
  have hq : q ≤ base := Nat.le_add_right ..
  have hW : 1 ≤ M+E+1 := by omega
  have hsquare : (M+1)^2 ≤ (M+E+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hW (by decide))
  have hM : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have cap : base+gadgets*digits ≤ V := by
    rw [pow_two] at hsquare
    have hgd := (Nat.mul_le_mul hg hd).trans hsquare
    dsimp only [V]; omega
  have hsmall : 3*M+1 ≤ V := by dsimp only [V]; omega
  have hstore := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.1.trans hpub
  have hvisit := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.2.trans hexp
  obtain ⟨_,_,hlen,hreports,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    ho hschema hpub hexp hg hd
  have length := box_sizes dir
  have box : ∀ fs ∈ dir.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound high := by
    intro fs hm
    refine ⟨(length.2 fs hm).trans (hstore.trans (by dsimp only [V]; omega)),?_⟩
    change fs ∈ (sites siteID owner c).flatMap (fun v => (state v).boxes) at hm
    obtain ⟨v,hv,hfs⟩ := List.mem_flatMap.mp hm
    exact hfactors v hv fs hfs
  have row : ∀ r ∈ dir.records, Packet.RecordFields r V := by
    intro r hr
    change r ∈ (sites siteID owner c).flatMap (fun v =>
      (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) at hr
    obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp hr
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    rcases List.mem_append.mp hr with hp | ht
    · have hf := siteBase_fits N cell (cell v) siteID (fun i => (state i).size) ⟨v,rfl⟩
      have h0 : off N cell siteID state v ≤ privateBits N cell state (cell v) :=
        (Nat.le_add_right _ _).trans hf
      rw [he] at h0
      have h1 := (firstBox_le N cell siteID edgeID portID owner state hv rs).trans (length.1.trans hstore)
      exact ((state v).placed_recordFields (hscalar v hv) _ _ r hp).mono
        ((Nat.add_le_add_right (max_le (h0.trans (hq.trans hbank)) (by omega : firstBox siteID owner state v ≤ 3*M)) Z).trans hz)
    · have h := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ (hin v) r ht
      change Packet.RecordFields r (countBase N cell state (cell v)+1) at h
      rw [he] at h
      exact h.mono ((Nat.add_le_add_right hbank 1).trans hsmall)
  have rep : ∀ bs ∈ dir.reportedCounts, bs.length ≤ V ∧ ∀ i ∈ bs, i ≤ V := by
    intro bs hb
    obtain ⟨hl,ha⟩ := count_addresses base gadgets digits hb
    exact ⟨hl.le.trans (hd.trans (by dsimp only [V]; omega)),fun i hi => (ha i hi).le.trans cap⟩
  have hqv := hq.trans (hbank.trans (by omega : 3*M ≤ V))
  refine ⟨dir.compact_of_local hqv (hvisit.trans (by omega)) row (fun fs hf =>
    ⟨(box fs hf).1,fun f h => ((box fs hf).2 f h).1⟩) rep,?_⟩
  have vl : V ≤ max V high := le_max_left ..
  refine ⟨hqv.trans vl,⟨length.1.trans (hstore.trans (by omega)),hlen.trans vl,hreports.trans vl⟩,?_,
    fun r hr => (row r hr).mono vl,fun bs hb => ⟨(rep bs hb).1.trans vl,fun i hi => ((rep bs hb).2 i hi).trans vl⟩⟩
  intro fs hm
  refine ⟨(box fs hm).1.trans vl,fun f hf => ?_⟩
  obtain ⟨hfield,hids⟩ := (box fs hm).2 f hf
  exact ⟨hfield.mono vl,hids.mono (le_max_right ..)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Compact.P105
section


-- ORIGINAL MODULE OAI.Computability.BorderVNP.CubeScatterSharedArenaEmission
section


/-! # The real shared-range writer from scheduled rows and published data demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.TeamContraction
open Transmission CubeLengths


/-- The same post-data memory supplies the actual source fields, the genuine
size/disjointness bounds, and the emitted seven words of every compact strict
row. Each returning shared-emitter execution has the specified image. -/
theorem Layout.shared_emission (a : Layout) {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (bank : Bank w) (team : ℕ) (axis : Fin (a.n+1)) (owner : Fin a.header.d → ℕ)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (m₀ m₁ m₂ : Memory w) (cells : CellBanks.Layout) (pairs : PairDirectory.Layout)
    (seed : a.ScannerWords (pub 0).val team axis.val owner (readings pub) (readings m₀) rows)
    (cellWords : readings m₁ = cells.written (readings m₀) cells.cells)
    (pairWords : PairDirectory.Image pairs (readings m₁) pairs.count (readings m₂))
    (frameLow : (pub 0).val+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (cellDir : cells.dest = a.hostDirectory) (pairDir : pairs.table = a.pairDirectory)
    (cap : ∀ p j, rows p j ≤ a.header.cap) (high : a.stop < 2^w) :
    let data := DataWriter.layout (readings pub) (readings m₂)
    let m := DataWriter.publish data pub m₂
    let g := a.sharedRows (pub 0).val axis.val data.count
    data.output = a.records → data.count+a.header.d.choose 2 ≤ a.maxRows →
      g.Fits w (readings m) ∧ g.Fields (readings m) ∧
        TestRun pub mac SharedRows.program bank m (SharedRows.budget a.header.d) True
          (fun z => g.Emitted (readings m) z.mem) := by
  intro data m g output space
  have table : StoredRows (readings m) (a.header.header+13+a.header.entries) rows := by
    intro x y j
    let k := entryOrder a.header.d (a.n+1) ((x,y),j)
    have key : k.val < a.header.d*a.header.d*(a.n+1) := k.isLt
    have below := a.declaration_before_schedule axes
    have low : a.header.header+13+a.header.entries+k.val < a.pairDirectory := by
      have ow := below.trans ((min_le_right ..).trans (min_le_right ..))
      unfold Layout.pairDirectory; omega
    have other : a.header.header+13+a.header.entries+k.val ≠ (pub 0).val+13 := by omega
    exact (public_image_word a (readings m₀) pub cells pairs data m₁ m₂ cellWords pairWords cellDir pairDir output _ low other).trans
      (seed.table x y j)
  have fits := a.shared_fits w (pub 0).val data.count axis (readings m) rows table cap frameLow axes space high
  have count : data.count < 2^w := by
    have hc := fits.countFit
    change data.count+a.header.d.choose 2 < _ at hc; omega
  have fields := a.shared_fields pub team axis.val owner rows m₀ m₁ m₂ cells pairs seed cellWords pairWords
    frameLow cellDir pairDir output count
  exact ⟨fits,fields,(SharedRows.run_program pub mac g bank m fits rfl fields).asTest (by decide)⟩

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI
end

-- ORIGINAL MODULE OAI.Fused.W0043
section


-- SOURCE OAI.Computability.BorderVNP.CubeScatterOwnedStaticWords
section
/-! # Transporting all earlier geometry and public table words to the physical host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- All source words below the public routing records that are outside the mutable
owned-group arrays survive the actual shared writer, transmission, constant installer,
and owned-group execution. This covers both the low geometric cable directory and the
higher public label, ordinal, pair and receiving-cell directories. -/
theorem SharedWriters.owned_output_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ g.frame+13) (directory : x ≠ readings (F.pub u) 0+46) :
    readings (F.output u) x = src u x := by
  have old : F.output u x = F.input u x := by
    rcases extent with low | high
    · exact CubeTriple.native_return_low (writer.owned_setup symbols handoff receipt u) (F.path u) x low directory
    · exact (writer.owned_readback symbols handoff receipt u).above x high
  have region := ar.writer_order
  have stop : ar.records ≤ ar.stop := (Nat.le_add_right ..).trans (region.2.2.2.2.2.2.1.trans region.2.2.2.2.2.2.2)
  obtain ⟨_,install⟩ := handoff.install u
  have kept := TeamHistory.install_before (H u) (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id (handoff.fits u) (handoff.fields u) install x (before.trans_le stop)
  exact (congrArg Fin.val old).trans ((congrArg Fin.val kept).trans
    (writer.returned_static ar (readings (H u).pub 0) count (handoff.table u) u x before emitter))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalExternalFragmentOwnedWords
section
/-! # Actual delivered cell-bank words across the cube installer and owned-group scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Preserve the word delivered by the returning transmission, at any high
cell-bank address outside the entire fixed cube-constant deck. -/
theorem SharedWriters.owned_delivery_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (high : ar.publicBase ≤ x)
    (outside : x < ar.stop ∨ CubeConstants.arenaEnd ar.stop id ≤ x) :
    F.output u x = (H u).history.val.2.2 x := by
  refine ((writer.owned_readback symbols handoff receipt u).above x high).trans ?_
  obtain ⟨_,installed⟩ := handoff.install u
  let deck := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  rcases outside with low | beyond
  · exact TeamHistory.install_before (H u) deck base id (handoff.fits u) (handoff.fields u) installed x low
  · have run := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
      deck base id (handoff.fits u) (handoff.fields u)
    have hit := (run.asTest (OAI.Computability.BorderVNP.RoutingISA.LocalRow.detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound installed
    have endIDs : base+(CubeConstants.ids id).length ≤ x := beyond
    have endRecipe : deck.recipes+(CubeConstants.recipes ar.n ar.b ar.h ar.K ar.s).length ≤ x :=
      (Nat.le_add_right base _).trans endIDs
    have after : ar.stop+2 ≤ x := (Nat.le_add_right _ _).trans endRecipe
    exact Fin.ext ((congrFun hit.2 x).trans (CubeConstants.image_outside deck base id _ x
      (by change x ≠ ar.stop; omega) (by change x ≠ ar.stop+1; omega) (.inr endRecipe) (.inr endIDs)))

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeISALocalRowGroupPrefix
section
/-! # Checked execution of the first seven public scheduling stages in the fixed arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader Finset

/-- From the physical primary words and copied declaration, execute label selection,
directed intervals, powers, the static and dynamic header, the first-minimum test and
checked group assignment. Surplus declaration codes reject before any group arithmetic. -/
theorem groupPrefix_of_arena {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (r X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s
    let labelTicks := labelPrefixCost frame (readings m)
    let wl := weightLayout a frame (readCode (a.n+1) decl.1)
    let tl := teamLayout a r
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 0 < a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = r+1 → a.teams = r+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(r+1) < 2^w →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ BootPins pub f ext raw selected ∧
        (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner r (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m
            ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
              (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
                (TeamBudget.setup.slots+(r+1)*(TeamBudget.row.slots+1)+1))))
            (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
            (fun z => GroupWeights.ScheduleResult wl tl input z.mem ∧
              a.ScannerWords (readings pub 0) f.team (readCode (a.n+1) decl.1) groupNo (readings pub) z.mem rows ∧
              ∀ x < a.header.header, z.mem x = readings m x) := by
  intro frame raw physical ext labelTicks wl tl pins eq primary extent alpha blocks stride high fitted count teams reserved budget million scaled
  obtain ⟨es,mid,selected,run,cost,atLabel,groups⟩ := groupPrefix_pinned pub f a old fresh gates outputs width off ell
    mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
  obtain ⟨low,cell⟩ := labelPrefix_preserved pub mac fitted run
  have limit := pins.arenaOperand a old fresh G.length gates outputs width off ell (k := 48)
    (value := a.publicBase) rfl (by have := a.separated; omega)
  change readings m (frame+48) = a.publicBase at limit
  refine ⟨es,mid,selected,run,cost,atLabel,fun x h => low x (limit ▸ h),?_⟩
  intro input groupNo rows mass
  by_cases valid : declarationInRange decl
  · have assigned := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected
      G claims pad decl r X atLabel eq primary extent (cell.trans count) teams reserved budget
      alpha blocks stride high million scaled valid (mass valid)
    exact groups wl tl X rfl assigned (mass valid) rfl rfl rfl rfl
  · obtain ⟨_,_,_,_,_,_,_,first⟩ := labelBoot_pinned pub f a old fresh gates outputs width off ell
      mac reg m G claims pad decl pins eq primary extent alpha blocks stride high fitted
    refine ⟨fun h => (valid h.1).elim,?_⟩
    intro fs u mu path
    let initial := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program]
    let remaining := [CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (initial++remaining)) reg m fs u mu at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp
      ((Runs.block_append_iff (by simp [initial]) (by simp [remaining])).mp path)
    exact (valid (first.sound early).1).elim

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalPrefix
section
/-! # The honest public group prefix at the rounded physical epoch parameters -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP.BurstRAM Crossing Physical MeanChoice LabelIndex TeamScales Filter
open RoutingISA RoutingISA.LocalRow RoutingISA.CubeHeaderInstall TeamContraction.JointHeader Tally

universe u v t

/-- The actual canonical seven-stage preparation returns at every sufficiently
large epoch. Its selected memory is reached by real label and cable-interval
code. Its final memory contains the physical chosen coordinate, all true
subtotals, and the actual greedy owners computed from the populated deliveries. -/
theorem PacketFormat.eventually_canonical_groupPrefix {F : Type u} [Field F] {n : ℕ} {η α ξ : ℝ}
    (p : PacketFormat F n η) (hη : 0 < η) (fixed : 100*(2/Real.sqrt (n+1)+η) < 1/10^6)
    (hα : 0 < α) (hξ : ξ < α/3) (hgap : 8*α*(n+1) < 1-ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ {netDim : ℕ} {P : Type v} {bits : P → ℕ} {Cell : Type}
      [Fintype Cell] [DecidableEq Cell] {A : Type t} [Fintype A] (r R w d blocks : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
      (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs slotWidth off ell : ℕ)
      (G : List Bool) (claims : List (List Bool)) (pad cells cables maxRows cellStride : ℕ)
      (select : Packet n d blocks → Selector n p.K p.h) (reg : Bank w)
      (producer : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (before : Memory w) (dest : ℕ)
      (N : Network netDim P bits) (cell : N.Site → Cell) (recv : A → Cell) (size : A → ℕ) (M : ℕ),
      let X := exterior ξ r k
      let frame := (pub 0).val
      let stat := geometryInputs fresh G.length gates outputs slotWidth w d n blocks p.b p.h p.s
      let a : CubeArena.Layout := ⟨stat,n,p.b,p.h,p.K,p.s,cells,cables,maxRows,R+1,cellStride⟩
      let m := Packing.Directory.ISA.publish before frame dest (producer.directory pp lp)
      let dir := LabelIndex.layout frame (readings m)
      let decl := broadcast p.b p.s select
      let raw := TeamContraction.JointHeader.padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
      let ext := jointFields (a.extension old) fresh G.length gates outputs slotWidth off ell d n blocks p.b p.h p.s
      let i := chosen p.b p.s select
      let wl := weightLayout a frame i.val
      let tl := teamLayout a R
      let clock := (labelPrefixCost frame (readings m)+publicBootCost a f.dst) +
        (minimumCost n+(ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1)))
      ∀ (fit : LabelPrefixFits frame w (readings m)) (cellNum : Cell ≃ Fin dir.cells)
        (edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount) (dataOrd : A ↪ Fin dir.deliveryCount),
        RowPlacement (networkRows N cell recv size) (fromTables dir (readings m) fit.endpoints) cellNum
          (edgeOrd.sumMap dataOrd) → PackedLabelBudget N cell recv size ((X*(R+1) : ℕ) : ℝ) M (d^(n+1)) →
        producer.teams = R+1 → producer.processors = r → producer.literal = literal α k →
        0 < producer.fields → 0 < producer.block → producer.fields ≤ 2 →
        producer.entries*producer.description ≤ producer.teams*producer.processors*(producer.literal/2) →
        dir.deliveries = dest → dir.deliveryCount = (producer.directory pp lp).length → frame+9 < dest →
        (∀ j : Fin (producer.directory pp lp).length, ∀ t ∈ (producer.directory pp lp)[j.val].words, t < 2^w) →
        1 ≤ r → (R+1 : ℝ) ≤ (k : ℝ)^(2*α) → d = alphabet α k →
        blocks = blocksFor (X*(R+1) : ℕ) (p.h*p.b) (d^(n+1)) →
        BootPins pub f ext raw m → frame+112 ≤ stat.header → f.dst+raw.length ≤ stat.header →
        0 < d → 0 < blocks → 0 < bankWidth n p.b p.h p.K p.s → a.stop < 2^w →
        readings m (frame+11) = cells → f.teams = R+1 → (old 0).val = X →
        1000000 < 2^w → 1000000*X*(R+1) < 2^w →
        ∃ es mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected ∧
          traceCost es ≤ labelPrefixCost frame (readings m) ∧
          let input := powerHeaderImage a f.dst (readings selected)
          let groupNo := fun g : Fin d => (TeamNative.owner R (wl.weight input) g.val).val
          (∑ j ∈ Finset.range d, wl.weight input j) < 2^w ∧ capacities wl tl X input ∧
          BoundedRun pub mac (groupPrefix n (selectorWidth n p.K p.h)) reg m clock (fun z =>
            ScheduleResult wl tl input z.mem ∧ a.ScannerWords frame f.team i.val groupNo (readings pub) z.mem
              (subtotals itemRow (crossCount p.b p.s select) i) ∧ ∀ x < stat.header, z.mem x = readings m x) := by
  filter_upwards [p.eventually_directory_capacity hη fixed hα hξ hgap] with k caps
  intro netDim P bits Cell _ _ A _ r R w d blocks pub mac f old fresh gates outputs slotWidth off ell G claims pad cells cables maxRows
    cellStride select reg producer pp lp before dest N cell recv size M X frame stat a m dir decl raw ext i wl tl
    clock fit cellNum edgeOrd dataOrd place labelBudget teams proc lit fields block f2 tails pd count floor fitted
    hr hR groups bCount pins primary extent positive bpos stride high cellCount processors budget million scaled
  have valid := broadcast_passes_minimum p.b p.s select
  have ix : readCode (n+1) decl.1 = i.val := by simp [decl,i,broadcast,readCode,writeCode]
  let D : LengthDeclaration n d := (i,fun u j => readCode _ (decl.2 u j))
  have passes : passesLengths p.b p.s select D := by
    apply (passesLengths_iff ..).mpr
    simp [D,decl,i,broadcast,readCode,writeCode]
  obtain ⟨es,mid,selected,ran,ticks,here,low,next⟩ := groupPrefix_of_arena pub f a old fresh gates outputs
    slotWidth off ell mac reg m G claims pad decl R X pins rfl primary extent positive bpos stride high fit
    cellCount processors rfl budget million scaled
  refine ⟨es,mid,selected,ran,ticks,?_⟩
  intro input groupNo
  have check := publicBoot_pinned a old fresh gates outputs slotWidth off ell mac mid G claims pad decl here
    rfl primary extent positive bpos stride high
  obtain ⟨_,bootReg,bootMem,_,_,decoded⟩ := check.complete valid.1
  have mem : readings bootMem = input := decoded.1
  have labelFit : a.alphabet < 2^w := by
    have hd : d ≤ d*d := Nat.le_mul_of_pos_right _ positive
    have growth := Nat.pow_le_pow_left hd (n+1)
    have enough : (d*d)^(n+1) ≤ (d*d)^(n+1)*2*blocks*bankWidth n p.b p.h p.K p.s := by
      calc _ ≤ _*2 := by omega
           _ ≤ _*blocks := Nat.le_mul_of_pos_right _ bpos
           _ ≤ _*bankWidth n p.b p.h p.K p.s := Nat.le_mul_of_pos_right _ stride
    have pk : d^(n+1) ≤ a.packetEnd := growth.trans (enough.trans (Nat.le_add_left ..))
    have b := arenaExtents a
    have si : a.packetEnd+8+a.h ≤ a.powerBase := b.2.1
    change d^(n+1) < 2^w
    omega
  have data := groupImage_pinned pub mac f a old fresh G.length gates outputs slotWidth off ell reg m pins ran fit high
    labelFit cellCount positive i decl (.ofWords bootReg bootMem) decoded
  have preEq : readings (Packing.Directory.ISA.publish before frame dir.deliveries (producer.directory pp lp)) = readings m := by
    rw [pd]
  have selectedCount : readings selected (frame+11) = cells := by
    have base : stat.header ≤ a.publicBase := header_le_publicBase a
    exact (low _ (by omega)).trans cellCount
  have mkFrame (mass : (∑ j ∈ Finset.range wl.groups, wl.weight (readings bootMem) j) < 2^w) :
      CheckedFrame wl tl (readings bootMem) w X := by
    have h := checkedFrame_of_pins pub f a old fresh gates outputs slotWidth off ell mac mid selected G claims pad decl
      R X here rfl primary extent selectedCount processors rfl budget positive bpos stride high million scaled valid.1
    rw [mem] at mass ⊢
    rw [ix] at h
    exact h mass
  have general := @caps netDim P bits Cell _ _ A _ r w wl tl blocks dir producer pp lp frame before N cell recv size cellNum edgeOrd dataOrd M D select
    pub mac bootReg bootMem
  dsimp only at general
  rw [preEq] at general
  have budgetRoom := budgetFits_of_arena a w frame R X rfl primary high million scaled
  have calcCap := general fit.endpoints cellCount.symm positive place labelBudget teams proc lit fields block f2 tails count
    (pd ▸ floor) fitted hr hR groups bCount passes (mem ▸ data) rfl budgetRoom mkFrame
  rw [mem] at calcCap
  refine ⟨calcCap.1,calcCap.2,?_⟩
  have execute := next (fun _ => by rw [ix]; exact calcCap.1)
  rw [ix] at execute
  apply (execute.complete ⟨valid.1,valid.2,calcCap.2⟩).mono le_rfl
  rintro z ⟨scheduled,words,rest⟩
  refine ⟨scheduled,?_,rest⟩
  have wraw : a.ScannerWords frame f.team (readCode (n+1) decl.1) groupNo (readings pub) z.mem
      (fun u j => readCode (a.header.cap+1) (decl.2 u j)) := ix ▸ words
  exact CubeArena.Layout.ScannerWords.of_canonicalBroadcast a select decl rfl rfl wraw

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalInput
section
/-! # Accepted group capacities on each real return from label selection -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- Inputs used by the signed writer schedule on an honest, already published
physical table. The budget refers to the memory reached by the native prefix. -/
structure CanonicalInput {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (ext : Fin 81 → Word w) (raw : List Bool)
    (R X index : ℕ) (reg : Bank w) (m : Memory w) : Prop where
  /-- The copied public broadcast and reference operands. -/
  boot : BootPins pub f ext raw m
  /-- Sparse endpoints, arithmetic and scratch room for label selection. -/
  fit : LabelPrefixFits (pub 0).val w (readings m)
  /-- Number of physical cells in the published frame. -/
  cells : readings m ((pub 0).val+11) = a.cells
  /-- The physical budget holds on every returned selected memory. -/
  guard : ∀ {tr mid selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    reg m tr mid selected →
    let input := powerHeaderImage a f.dst (readings selected)
    let wl := weightLayout a (pub 0).val index
    (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input

/-- The two public selection passes have unique returned memory, so a capacity
proof on one reached state covers every native return. -/
theorem canonicalInput_of_selected {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {f : BroadcastFrame} {a : CubeArena.Layout} {ext : Fin 81 → Word w} {raw : List Bool}
    {R X index : ℕ} {reg : Bank w} {m selected : Memory w} {tr mid}
    (boot : BootPins pub f ext raw m) (fit : LabelPrefixFits (pub 0).val w (readings m))
    (cells : readings m ((pub 0).val+11) = a.cells)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected)
    (bounds : let input := powerHeaderImage a f.dst (readings selected)
              let wl := weightLayout a (pub 0).val index
              (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input) :
    CanonicalInput pub mac f a ext raw R X index reg m := by
  refine ⟨boot,fit,cells,?_⟩
  intro es t mt other
  obtain ⟨_,_,rfl⟩ := other.unique_of_deterministic (by decide) run
  exact bounds

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePinnedEntry
section
/-! # Complete execution through the physical demand-compiler entry from the pinned cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader

/-- Charge for the two native directories between group assignment and the compiler for data demands. -/
def directoryTicks (a : CubeArena.Layout) (frame : ℕ) :=
  (CellBanks.setup.slots+a.cells*15+1)+(30+(a.pairWriter frame).count*(24+27*(a.n+1)))

/-- The actual header controls all nine public stages. Their success criterion includes
the binary declaration range, the first minimizing coordinate and the genuine team capacities.
Every successful return contains the physical owner words and retains the raw source directory. -/
theorem beforeWriters_pinned {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame)
    (a : CubeArena.Layout) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (TeamContraction.JointHeader.spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let axis := Fin.ofNat (a.n+1) index
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings m)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw m → a.header = physical → frame+112 ≤ a.header.header →
      f.dst+raw.length ≤ a.header.header → 2 ≤ a.header.d → 0 < a.header.blocks →
      0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w → LabelPrefixFits frame w (readings m) →
      readings m (frame+11) = a.cells → f.teams = R+1 → a.teams = R+1 → (old 0).val = X →
      1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings m (frame+92)=controls ∧ readings m (controls+9)=a.cellBank ∧ readings m (controls+10)=a.cellStride →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x = readings m x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let groupNo := fun g : Fin a.header.d => (TeamNative.owner R (wl.weight input) g.val).val
        let rows := fun p j => readCode (a.header.cap+1) (decl.2 p j)
        (declarationInRange decl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) s m ticks
          (declarationInRange decl ∧ declaredMinimum decl ∧ capacities wl tl X input)
          (fun z => NativeEntry a frame controls axis R input (readings m) z.mem ∧
            DirectorySources a frame controls axis (fun mem => a.ScannerWords frame f.team index groupNo (readings pub) mem rows) w z.mem) := by
  intro frame raw physical ext index axis wl tl labelTicks ticks pins shape primary extent two blocks bank room fit cells teams reserved budget million scaled ctl controlWords
  have alpha : 0 < a.header.d := by omega
  obtain ⟨tr,mid,selected,run,cost,atLabel,kept,first⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell mac s m G claims pad decl R X
    pins shape primary extent alpha blocks bank room fit cells teams reserved budget million scaled
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input groupNo rows mass
  have group := first mass
  by_cases valid : declarationInRange decl
  · have high : a.header.header ≤ a.publicBase := header_le_publicBase a
    have cellCount := (kept (frame+11) (by omega)).trans cells
    have checked := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac mid selected G claims pad decl R X
      atLabel shape primary extent cellCount teams reserved budget alpha blocks bank room million scaled valid (mass valid)
    have idx : axis.val = index := Nat.mod_eq_of_lt valid.1
    have cf : GroupWeights.CheckedFrame (weightLayout a frame axis.val) tl input w X := by
      rw [idx]; exact checked
    apply beforeWriters_test a controls axis input _ cf _ (DirectoryPointers.of_boot a old fresh G.length gates outputs width off ell controls pins controlWords room)
      two bank primary ctl room
    exact group.mono le_rfl Iff.rfl (fun _ z => ⟨by rw [idx]; exact z.1,z.2⟩)
  · refine ⟨fun h => (valid h.1).elim,?_⟩
    intro es t mt path
    let core := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
      install a.n (selectorWidth a.n a.K a.h),HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
    change Runs pub mac (.block (core++[CellBanks.install,PairDirectory.directory])) s m es t mt at path
    obtain ⟨_,_,_,_,_,early,_⟩ := Runs.seq_iff.mp ((Runs.block_append_iff (by simp [core]) (by simp)).mp path)
    exact (valid (group.sound early).1.1).elim

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteEmitterInputs
section
/-! # Physical writer operands obtained from the nine-stage group computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission Packing.Directory


variable {w R : ℕ}

/-- The true slotted input directory and geometric allocation for the native data writer. -/
structure SlottedWriter (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pins : Pins.Layout) (pub : Arg → Word w) (slotted : Memory w) (base : ℕ) {I : Type*} [Fintype I]
    (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ) where
  pinFrame : Pins.Frame pins (readings pub) (readings slotted)
  pointers : readings slotted ((pub 0).val+8)=base ∧ readings slotted ((pub 0).val+12)=ar.records ∧
    readings slotted ((pub 0).val+72)=ar.hostDirectory
  rawStart : (pub 0).val+112 ≤ base
  rawEnd : base+(D.directory pp lp).length*7 ≤ ar.header.header
  teams : D.teams = pins.teams
  fields : 0 < D.fields
  tailRoom : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)
  active : 0 < pins.teams
  processors : D.processors = pins.processors
  literal : D.literal = pins.literal
  tapeRoom : pins.processors*pins.stride ≤ ar.pairBase
  substituteRoom : pins.ibase+pins.count ≤ ar.pairBase
  /-- The typed slot of every compact delivery in its actual receiving-cell bank. -/
  placement : BankPlacement D pp lp I cell id width
  destinations : D.DestinationBounds
  slabs : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {slotted data : Memory w} {base controls team : ℕ}
variable {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "rawList" => D.directory pp lp
local notation "rawLen" => List.length (D.directory pp lp)
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "shared" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))

/-- Complete data and shared writer inputs at an actual prefix return. -/
structure PreparedEmission (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (m : Memory w) : Prop where
  demand : DemandInput ar D pp lp owner pub m
  pinLayout : (DataWriter.layout (readings pub) (readings m)).pins = pins
  sharedFields : let emit := DataWriter.layout (readings pub) (readings m)
                 (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fields
                   (readings (DataWriter.publish emit pub m))
  sharedFit : let emit := DataWriter.layout (readings pub) (readings m)
              (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Fits w
                (readings (DataWriter.publish emit pub m))
  symbols : let emit := DataWriter.layout (readings pub) (readings m)
            SymbolFrame (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length)
              (readings (DataWriter.publish emit pub m)) ar.header.blocks ar.K ar.h decl group

/-- The actual prefix image supplies every operand of both subsequent writers. Equality of
receiving owners is only required on the genuinely populated cells. -/
theorem SlottedWriter.emission (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (native : NativeEntry ar (pub 0).val controls decl.1 R input (readings initialRAM) (readings data))
    (sources : DirectorySources ar (pub 0).val controls decl.1 (fun m => ar.ScannerWords (pub 0).val team decl.1.val
      (fun x => (group x).val) (readings pub) m decl.2) w (readings data))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : rawLen+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    PreparedEmission ar D pp lp owner decl group pins pub data := by
  obtain ⟨dem,pk⟩ := native.demand ar controls decl.1 input D pp lp pins slotted data base P.pinFrame P.pointers
    P.rawStart P.rawEnd P.teams P.fields P.tailRoom ((Nat.le_add_right ..).trans rows) fit P.active P.processors
    P.literal P.tapeRoom P.substituteRoom P.placement P.destinations P.slabs
  have finalDem : DemandInput ar D pp lp owner pub data := by
    refine ⟨dem.ready,dem.records,dem.count,dem.raw,?_⟩
    intro i
    have bound := BankPlacement.populated_cell_lt P.placement P.destinations i
    simpa only [cells _ bound] using dem.cells i
  obtain ⟨ms,mc,scanner,bank,pair⟩ := sources
  let banks := ar.cellWriter (pub 0).val controls decl.1
  let pairs := ar.pairWriter (pub 0).val
  let emit := DataWriter.layout (readings pub) (readings data)
  have out : emit.output = ar.records := dem.records
  have count : emit.count = rawLen := dem.count.symm
  obtain ⟨ok,fields,_⟩ := ar.shared_emission pub mac reg team decl.1 (fun x => (group x).val) decl.2 ms mc data banks pairs
    scanner bank pair low axes rfl rfl cap fit out (count.symm ▸ rows)
  have continued := scanner.transfer axes low (out := readings (DataWriter.publish emit pub data))
    (fun x hx ne => public_image_word ar (readings ms) pub banks pairs emit mc data bank pair rfl rfl out x hx ne)
  have sy : SymbolFrame shared (readings (DataWriter.publish emit pub data)) ar.header.blocks ar.K ar.h decl group :=
    ⟨⟨rfl,rfl,rfl,continued.table,ar.rowSelectorBits_eq⟩,continued.owners⟩
  exact ⟨finalDem,pk,by simpa only [← count] using fields,by simpa only [← count] using ok,sy⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteGuardColumns
section
/-! # The exact source-row columns of the label and budget guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- All seven source columns fit before any group or data writer executes. -/
theorem SlottedWriter.source_words (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) (i : Fin (D.directory pp lp).length) :
    ∀ x ∈ (D.directory pp lp)[i.val].words, x < 2^w := by
  obtain ⟨_,_,_,_,_,_,_,stop⟩ := a.writer_order
  obtain ⟨_,_,_,_,bank,_⟩ := a.separated
  apply D.populated_words_fit_of_slabs pp lp P.destinations P.fields P.tailRoom
  · rw [P.teams,← P.pinFrame.teams]
    exact (slotted _).isLt.le
  · rw [P.processors,← P.pinFrame.processors]
    exact (slotted _).isLt.le
  · have fields := P.destinations.fields
    omega
  · rw [P.literal,← P.pinFrame.literal]
    exact (slotted _).isLt
  · intro k
    rw [P.placement.entry]
    have := (cell (P.placement.key k)).isLt
    obtain ⟨_,labels,grp,own,pair,host,rec,_⟩ := a.writer_order
    omega
  · intro k
    rw [P.placement.entry,← P.placement.width_eq k]
    have h := (DataSlabs.base_end_le cell id width (P.placement.key k)).trans (P.slabs _)
    have scale := Nat.le_mul_of_pos_left a.cellStride (Nat.zero_lt_of_lt (cell (P.placement.key k)).isLt)
    change a.cellBank+a.cells*a.cellStride < 2^w at arenaFit
    exact h.trans (by omega)

/-- Match each row in the actual pre-label publication with the true receiver and width used
by the group histogram. The source slab allocation supplies the original word bounds. -/
theorem SlottedWriter.guard_columns (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (arenaFit : a.stop < 2^w) :
    let rows := D.directory pp lp
    let frame := (pub 0).val
    let mem := ISA.publish slotted frame base rows
    let dir := LabelIndex.layout frame (readings mem)
    dir.deliveryCount=rows.length ∧ ∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings mem) i.val =
      (rows[i.val].cell,rows[i.val].width) := by
  intro rows frame mem dir
  have low := P.rawStart
  have high := P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have start : frame+9 < base := by dsimp only [frame]; omega
  have num : rows.length < 2^w := by change base+rows.length*7 ≤ _ at high; omega
  have f8 : dir.deliveries=base := by
    change readings mem (frame+8)=base
    have keep : mem (frame+8)=slotted (frame+8) := by
      rw [show mem=ISA.publish slotted frame base rows from rfl,ISA.publish,Function.update_of_ne (by omega : frame+8 ≠ frame+9),
        ISA.putWords_outside _ _ _ _ (.inl (by omega))]
    exact (congrArg Fin.val keep).trans P.pointers.1
  refine ⟨(congrArg Fin.val (ISA.publish_read slotted frame base rows start).1).trans (DiagonalResidueRAM.word_val _ _ num),?_⟩
  intro i
  have atRow := Packing.CableTriples.deliveryAt_publish slotted frame dir rows (by rw [f8]; exact start) i
    (P.source_words arenaFit i)
  rw [f8] at atRow
  exact atRow

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCompleteSchedule
section
/-! # Complete success and inverse readback of the physical public group schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical TeamContraction Transmission

variable {w R : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r : Bank w} {slotted : Memory w}
variable {base controls team ticks : ℕ} {decl : LengthDeclaration ar.n ar.header.d} {ok : Prop}
variable {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)} {pins : Pins.Layout} {input : ℕ → ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "entries" => List.length (D.directory pp lp)
local notation "g" => ar.sharedRows (Fin.val (pub 0)) (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "selectorBits" => Tally.selectorWidth ar.n ar.K ar.h

/-- The state properties discharged by the true first nine native passes. -/
def WriterSources (ar : CubeArena.Layout) (frame controls team R : ℕ) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (args : Arg → ℕ) (input orig m : ℕ → ℕ) (w : ℕ) : Prop :=
  NativeEntry ar frame controls decl.1 R input orig m ∧
    DirectorySources ar frame controls decl.1
      (fun z => ar.ScannerWords frame team decl.1.val (fun x => (group x).val) args z decl.2) w m

/-- The actual shared writer and the true source inventory retained by a normal native return. -/
structure ReturnedWriters (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
    {m mt : Memory w} {es : List (TeamRAM.Event w)}
    (H : WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) pub mac r m es t mt) : Prop where
  emission : PreparedEmission ar D pp lp owner decl group pins pub H.dataInput
  low : ∀ x < ar.header.header, H.dataInput x = m x
  written : (ar.sharedRows (pub 0).val decl.1.val (D.directory pp lp).length).Emitted
    (readings H.sharedInput) (readings mt)

/-- Final shared writer source facts, on the actual reached intermediate RAM. -/
theorem ReturnedWriters.shared_inputs {t : Bank w} {mt : Memory w} {es : List (TeamRAM.Event w)}
    {H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt}
    (cert : ReturnedWriters ar D pp lp owner decl group pins H) :
    (g).Fields (readings H.sharedInput) ∧ (g).Fits w (readings H.sharedInput) ∧
      SymbolFrame g (readings H.sharedInput) ar.header.blocks ar.K ar.h decl group := by
  rw [H.dataImage cert.emission.demand.ready]
  exact ⟨cert.emission.sharedFields,cert.emission.sharedFit,cert.emission.symbols⟩

/-- Successful native executions are exactly those admitted by the real prefix. Both directions
use the slotted input, decoded group/cell/label-pair directories and physically computed writer addresses. -/
theorem SlottedWriter.complete_schedule (P : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (first : TestRun pub mac (.block (beforeWriters ar.n selectorBits)) r initialRAM ticks ok (fun z =>
      WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) z.mem w))
    (cells : ∀ c < ar.cells, ar.receivingOwner (pub 0).val decl.1 R input c = owner c)
    (low : (pub 0).val+112 ≤ ar.header.header) (axes : ar.header.a = ar.n+1)
    (cap : ok → ∀ p j, decl.2 p j ≤ ar.header.cap)
    (rows : entries+ar.header.d.choose 2 ≤ ar.maxRows) (fit : ar.stop < 2^w) :
    (ok → ∃ es t mt, ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H ∧
      traceCost es ≤ ticks + (DataWriter.setup.slots+entries*(DataWriter.step.slots+1)+5+SharedRows.budget ar.header.d)) ∧
    (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n selectorBits) r initialRAM es t mt → ok ∧
      ∃ H : WriterHistory ar.n selectorBits pub mac r initialRAM es t mt, ReturnedWriters ar D pp lp owner decl group pins H) := by
  have cert {dataReg : Bank w} {data : Memory w} (pass : ok)
      (entry : WriterSources ar (pub 0).val controls team R decl group (readings pub) input (readings initialRAM) (readings data) w) :=
    P.emission mac dataReg entry.1 entry.2 cells low axes (cap pass) rows fit
  constructor
  · intro pass
    obtain ⟨ps,u,mu,rs,cost,entry⟩ := first.complete pass
    have out := cert (dataReg := u) pass entry
    let emit := DataWriter.layout (readings pub) (readings mu)
    let sharedInput := DataWriter.publish emit pub mu
    have rd := out.demand.ready
    obtain ⟨ds,v,dataRun,dataTicks⟩ := DataWriter.program_runs pub mac u mu rd.frame rd.teams rd.stride rd.output rd.separate rd.rows
    obtain ⟨ss,t,mt,sharedRun,sharedTicks,emitted⟩ :=
      SharedRows.run_program pub mac g v sharedInput out.sharedFit rfl out.sharedFields
    let H := WriterHistory.mk (n := ar.n) (bits := selectorBits) u mu v sharedInput ps ds ss rs dataRun sharedRun rfl
    have kept (x : ℕ) (hx : x < ar.header.header) : mu x = initialRAM x := Fin.ext (entry.1.low x hx)
    refine ⟨ps++(ds++ss),t,mt,H,⟨out,kept,emitted⟩,?_⟩
    rw [cost_append,cost_append]
    have count : emit.count = entries := out.demand.count.symm
    change traceCost ds ≤ DataWriter.setup.slots+emit.count*(DataWriter.step.slots+1)+5 at dataTicks
    rw [count] at dataTicks
    change traceCost ss ≤ SharedRows.budget ar.header.d at sharedTicks
    omega
  · intro es t mt run
    obtain ⟨H⟩ := scheduleGroups_writerHistory run
    obtain ⟨pass,entry⟩ := first.sound H.prefixRun
    have out := cert (dataReg := H.dataRegs) pass entry
    have shared := H.emitted out.demand.ready g rfl out.sharedFit out.sharedFields
    rw [← H.dataImage out.demand.ready] at shared
    exact ⟨pass,H,out,fun x hx => Fin.ext (entry.1.low x hx),shared⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRoutePinnedSchedule
section
/-! # Pinned execution and rejection of the eleven-stage public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- The exact success criterion, clock and written row inventory for the native schedule at one team. -/
def PublicSchedule (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (ticks : ℕ) (pass : Prop) : Prop :=
  (pass → ∃ es t mt, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
    ReturnedWriters ar D pp lp owner decl group pins H ∧ traceCost es ≤ ticks) ∧
  (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) reg m es t mt → pass ∧
    ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H)

/-- Charge of both real descriptor writers after the public cell and pair directories. -/
def writerTicks (dataCount groups : ℕ) : ℕ :=
  DataWriter.setup.slots+dataCount*(DataWriter.step.slots+1)+5+SharedRows.budget groups

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule_with_sources (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
            (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,test⟩ := beforeWriters_pinned pub f a old fresh gates outputs width off ell controls
    mac reg initialRAM G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget
    million scaled control pointers
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input group owner pass mass
  let Q := fun z : NatState => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w
  have before : TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass Q := by
    by_cases good : declarationInRange rawDecl
    · have ix : axis.val = index := Nat.mod_eq_of_lt good.1
      exact (test mass).mono le_rfl Iff.rfl (fun z h => ⟨h.1,by simpa only [Q,decl,ix] using h.2⟩)
    · exact ⟨fun passed => (good passed.1).elim,fun path => (good ((test mass).sound path).1.1).elim⟩
  have axes : a.header.a = a.n+1 := by rw [shape]; rfl
  exact ⟨before,P.complete_schedule before (fun _ _ => rfl) low axes
    (fun passed p j => Nat.lt_succ_iff.mp (passed.1.2 p j)) rows fit⟩

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget million
    scaled control pointers rows
  exact ⟨tr,mid,selected,run,cost,kept,fun mass => (full mass).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteScheduledGuard
section
/-! # The actual checked-budget subtrace of the returned group program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube VPVNP.BurstRAM

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- The physical check runs on the same RAM that the group prefix returns. Its event
stream is a genuine chronological suffix of the group's public event stream. -/
theorem groupPrefix_budget_return (run : Runs pub mac (LocalRow.groupPrefix n bits) r m es t mt) :
    ∃ prior tail u, es = prior++tail ∧ Runs pub mac TeamBudget.check u mt tail t mt := by
  let first := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum]
  change Runs pub mac (.block (first++[GroupWeights.checkedSchedule])) r m es t mt at run
  obtain ⟨v,mv,fs,gs,h,_,group⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : first ≠ []) (by decide : [GroupWeights.checkedSchedule] ≠ [])).mp run)
  obtain ⟨u,mu,ds,hs,k,_,guard⟩ := Runs.seq_iff.mp group
  have back := guard.memory_eq_of_storeFree (by decide)
  subst mu
  exact ⟨fs++ds,hs,u,by rw [h,k,List.append_assoc],guard⟩

/-- The actual group, capacity check and directory continuation within a return of the entire schedule. -/
theorem WriterHistory.groupBudget (H : WriterHistory n bits pub mac r m es t mt) :
    ∃ v mv first rest u prior guard,
      H.prefixTrace = first++rest ∧ Runs pub mac (LocalRow.groupPrefix n bits) r m first v mv ∧
      first = prior++guard ∧ Runs pub mac TeamBudget.check u mv guard v mv ∧
      Runs pub mac (.seq CellBanks.install PairDirectory.directory) v mv rest H.dataRegs H.dataInput := by
  let ps := [LabelIndex.directoryProgram,NativeIntervals.prepare,CubePowers.install,
    CubeHeaderInstall.install n bits,HeaderDecode.program,CubeLengths.minimum,GroupWeights.checkedSchedule]
  have split : Runs pub mac (.block (ps++[CellBanks.install,PairDirectory.directory])) r m H.prefixTrace H.dataRegs H.dataInput :=
    H.prefixRun
  obtain ⟨v,mv,fs,gs,whole,first,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : ps ≠ []) (by decide : [CellBanks.install,PairDirectory.directory] ≠ [])).mp split)
  obtain ⟨prev,guard,u,sub,pass⟩ := groupPrefix_budget_return (n := n) (bits := bits) first
  exact ⟨v,mv,fs,gs,u,prev,guard,whole,first,sub,pass,tail⟩

/-- Numeric room and the physical frame of the guard on the actual post-assignment memory. -/
theorem scheduled_budget_frame {l : GroupWeights.Layout} {team : TeamNative.Layout} {X : ℕ}
    {orig : ℕ → ℕ} (checked : GroupWeights.CheckedFrame l team orig w X)
    (assigned : GroupWeights.ScheduleResult l team orig (readings mt)) (base : (pub 0).val = l.frame) :
    let budget : TeamBudget.Layout := ⟨team.r+1,X,team.totals⟩
    budget.Fields (readings pub 0) (readings mt) ∧ budget.Fits (readings pub 0) w := by
  intro budget
  change budget.Fields (pub 0).val (readings mt) ∧ budget.Fits (pub 0).val w
  rw [base]
  have keep (j : ℕ) (hj : j ∈ [1,31,76]) : readings mt (l.frame+j) = orig (l.frame+j) :=
    assigned.other _ (checked.keepBudget j hj).1 (checked.keepBudget j hj).2.1 (checked.keepBudget j hj).2.2
  exact ⟨⟨(keep 1 (by decide)).trans checked.budgetFields.teams,(keep 31 (by decide)).trans checked.budgetFields.X₀,
    (keep 76 (by decide)).trans checked.budgetFields.totals⟩,checked.budgetFits⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0060
section


-- SOURCE OAI.Computability.BorderVNP.CubeRouteNativeGuardInput
section
/-! # Binding the native group-budget guard to the real compacted source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical

/-- Renumber the finite data inventory while retaining each receiving cell and width. -/
theorem PhysicalImage.comp {l : Layout} {orig : ℕ → ℕ} {n blocks b K h : ℕ} {decl : LengthDeclaration n l.groups}
    {label : Fin l.cells → Label (n+1) l.groups} {A B : Type*} [Fintype A] [Fintype B]
    {recv : A → Fin l.cells} {width : A → ℕ} (im : PhysicalImage l orig blocks b K h decl label recv width)
    (order : B ≃ A) : PhysicalImage l orig blocks b K h decl label (recv ∘ order) (width ∘ order) :=
  { im with demands := fun c => (im.demands c).trans (order.sum_comp (fun i => if recv i=c then width i else 0)).symm }

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset

/-- The real compact data directory, decoded header and label-prefix run construct every numerical
and state input required by the table capacity theorem. In particular, the receiving owner is
read at the actual published cell of each positive-width source row. -/
theorem native_guard_inventory {w : ℕ} (pub : Arg → Word w) (f : BroadcastFrame) (a : CubeArena.Layout)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (m : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast a.n a.header.d a.header.cap)
    (R X : ℕ) (rows : List Packing.Directory.Row) (selected : Memory w) {es mid}
    (labelRun : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m es mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) rawDecl.1)
    let D : LengthDeclaration a.n a.header.d := ⟨axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j)⟩
    let dir := LabelIndex.layout frame (readings m)
    let wl := weightLayout a frame axis.val
    let tl := teamLayout a R
    let orig := powerHeaderImage a f.dst (readings selected)
    let group := fun g : Fin a.header.d => TeamNative.owner R (wl.weight orig) g.val
    let owner := a.receivingOwner frame axis R orig
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → declarationInRange rawDecl →
      (∑ i ∈ range a.header.d, wl.weight orig i) < 2^w → dir.deliveryCount=rows.length →
      (∀ i : Fin rows.length, LabelIndex.deliveryAt dir (readings m) i.val=(rows[i.val].cell,rows[i.val].width)) →
      ∃ (label : Fin a.cells → Label (a.n+1) a.header.d) (recv : Fin rows.length → Fin a.cells),
        PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv (fun i => rows[i.val].width) ∧
        CheckedFrame wl tl orig w X ∧ (∀ i : Fin rows.length, (recv i).val=rows[i.val].cell ∧
          owner rows[i.val].cell=group (label (recv i) axis)) ∧
        ∀ {t mt fs}, Runs pub mac (groupPrefix a.n (selectorWidth a.n a.K a.h)) reg m fs t mt →
          ScheduleResult wl tl orig (readings mt) ∧ ∀ x : Fin a.header.d, readings mt (a.ownerBase+x.val)=(group x).val := by
  intro frame raw physical ext axis D dir wl tl orig group owner pins shape low copied positive blocks bank fit labels cells
    teams reserved budget million scaled valid mass rowCount cols
  have axisEq : axis.val=readCode (a.n+1) rawDecl.1 := Nat.mod_eq_of_lt valid.1
  obtain ⟨tr,t,ms,first,_,atLabel,kept,seven⟩ := groupPrefix_of_arena pub f a old fresh gates outputs width off ell
    mac reg m G claims pad rawDecl R X pins shape low copied positive blocks bank fit labels cells teams reserved budget million scaled
  have terminal := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  have preserved := (kept (frame+11) (by have := header_le_publicBase a; omega)).trans cells
  have actualMass : (∑ i ∈ range a.header.d, (weightLayout a frame (readCode (a.n+1) rawDecl.1)).weight orig i) < 2^w := by
    rw [← axisEq]
    exact mass
  have setup := checkedFrame_of_pins pub f a old fresh gates outputs width off ell mac t selected G claims pad rawDecl
    R X atLabel shape low copied preserved teams reserved budget positive blocks bank fit million scaled valid actualMass
  have boot := publicBoot_pinned a old fresh gates outputs width off ell mac t G claims pad rawDecl atLabel shape low copied
    positive blocks bank fit
  obtain ⟨_,out,mout,_,_,decoded⟩ := boot.complete valid
  have alphaFit : a.alphabet < 2^w := by
    have large : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  let label := directoryLabel (l := wl) (dir := dir) (before := readings m) cells.symm positive labels.endpoints a.n
  let recv := directoryRecv (l := wl) (dir := dir) (before := readings m) cells.symm labels.endpoints
  let order := finCongr rowCount.symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have image : PhysicalImage wl orig a.header.blocks a.b a.K a.h D label recv size :=
    groupImage_pinned pub mac f a old fresh G.length gates outputs width off ell reg m pins labelRun labels fit alphaFit
      cells positive axis rawDecl (.ofWords out mout) decoded
  have eqWidth : size ∘ order=fun i : Fin rows.length => rows[i.val].width := by
    funext i
    exact congrArg Prod.snd (cols i)
  have eqCell (i : Fin rows.length) : (recv (order i)).val=rows[i.val].cell := congrArg Prod.fst (cols i)
  refine ⟨label,recv ∘ order,eqWidth ▸ image.comp order,?_,?_,?_⟩
  · change CheckedFrame (weightLayout a frame axis.val) tl orig w X
    rw [axisEq]
    exact setup
  · intro i
    refine ⟨eqCell i,?_⟩
    change TeamNative.owner R (wl.weight orig) (wl.symbol orig rows[i.val].cell)=TeamNative.owner R (wl.weight orig) (label (recv (order i)) axis).val
    rw [← eqCell i,image.symbol_eq]
  · intro t' mt fs prefixRun
    obtain ⟨sched,scanner,_⟩ := ((seven (fun _ => actualMass)).sound prefixRun).2
    constructor
    · change ScheduleResult (weightLayout a frame axis.val) tl orig (readings mt)
      rw [axisEq]
      exact sched
    · intro x
      change readings mt (a.ownerBase+x.val)=(TeamNative.owner R ((weightLayout a frame axis.val).weight orig) x.val).val
      rw [axisEq]
      exact scanner.owners x

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteRawHistogram
section
/-! # Every in-range raw candidate has a fitted weight accumulator before its capacity check -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical Finset

/-- Summing over the real cell table counts each physical source delivery exactly once. -/
theorem PhysicalImage.sum_demands {l : Layout} {m : ℕ → ℕ} {n blocks b K h : ℕ}
    {D : LengthDeclaration n l.groups} {label : Fin l.cells → Label (n+1) l.groups}
    {A : Type*} [Fintype A] {recv : A → Fin l.cells} {size : A → ℕ} (im : PhysicalImage l m blocks b K h D label recv size) :
    ∑ c ∈ range l.cells, m (l.demands+c) = ∑ i, size i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [im.demands]
  rw [sum_comm]
  simp

end Cube.GroupWeights

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeHeaderInstall CubeArena GroupWeights
open TeamContraction.JointHeader Finset Transmission Packing.Directory

variable {w : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- Reconstruct the entire incoming column and the decoded declaration directly from the slotted
geometry. This bound applies before any capacity guard or row checker runs, including at false
declarations whose values fit the header cap. -/
theorem SlottedWriter.raw_histogram_room (P : SlottedWriter a D pp lp pins pub slotted base cell id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ) (mac : TeamOpcode.Macros w 8)
    (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (decl : Broadcast a.n a.header.d a.header.cap) :
    let frame := (pub 0).val
    let rows := D.directory pp lp
    let m := ISA.publish slotted frame base rows
    let raw := padded (spelling (G++DeclarationBits.spelling decl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs bitWidth off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) decl.1
    let wl := weightLayout a frame index
    BootPins pub f ext raw m → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      0 < a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings m) → readings m (frame+11)=a.cells → 0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      ∀ {fs out selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m fs out selected →
        declarationInRange decl → ∑ s ∈ range a.header.d, wl.weight (powerHeaderImage a f.dst (readings selected)) s < 2^w := by
  intro frame rows m raw physical ext index wl boot shape low copied positive blocks stride arenaFit fit count
    processors block two room es out selected labelRun valid
  obtain ⟨tr,r,ms,first,_,_,_,decodedTest⟩ := labelBoot_pinned pub f a old fresh gates outputs bitWidth off ell
    mac reg m G claims pad decl boot shape low copied positive blocks stride arenaFit fit
  have memEq := (first.unique_of_deterministic (by decide) labelRun).2.2
  subst ms
  obtain ⟨_,z,mz,_,_,decoded⟩ := decodedTest.complete valid
  let dir := LabelIndex.layout frame (readings m)
  let axis := Fin.ofNat (a.n+1) index
  have alphaFit : a.alphabet < 2^w := by
    have bound : a.alphabet ≤ a.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,stop⟩ := a.writer_order
    omega
  have image := groupImage_pinned pub mac f a old fresh G.length gates outputs bitWidth off ell reg m boot
    labelRun fit arenaFit alphaFit count positive axis decl (.ofWords z mz) decoded
  obtain ⟨nrows,columns⟩ := P.guard_columns arenaFit
  let order := finCongr (show dir.deliveryCount=rows.length from nrows).symm
  let size := fun i : Fin dir.deliveryCount => (LabelIndex.deliveryAt dir (readings m) i.val).2
  have volume : (∑ i, size i) = (rows.map Row.width).sum := by
    rw [← order.sum_comp size]
    have col (i : Fin rows.length) : size (order i)=rows[i.val].width := congrArg Prod.snd (columns i)
    simp_rw [col]
    conv_rhs => rw [← List.ofFn_get rows,List.map_ofFn,List.sum_ofFn]
    rfl
  have source := D.populated_width pp lp processors P.fields block P.tailRoom
  have data : ∑ c ∈ range a.cells, readings mz (a.demands+c) ≤ 3*D.teams*(D.processors*D.literal) := by
    rw [show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1]
    have sumD : (∑ c ∈ range a.cells, powerHeaderImage a f.dst (readings selected) (a.demands+c))=∑ i, size i := image.sum_demands
    rw [sumD,volume]
    calc
      _ ≤ D.teams*((D.fields+1)*(D.processors*D.literal)) := source
      _ ≤ D.teams*(3*(D.processors*D.literal)) := by gcongr; omega
      _ = _ := by ring
  have rawCap := rawHistogram_le a (readings pub) f.dst frame index decl (readings selected) (.ofWords z mz) decoded
    valid valid.1 positive
  change (∑ s ∈ range a.header.d, wl.weight (readings mz) s) ≤ 1000000*(a.stop+∑ c ∈ range a.cells,
    readings mz (a.demands+c))+2*a.stop at rawCap
  rw [← (show readings mz=powerHeaderImage a f.dst (readings selected) from decoded.1)]
  exact rawCap.trans_lt ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left data _)) _).trans_lt room)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteAllDeclarations
section
/-! # The real public schedule on every binary candidate declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w : ℕ}
variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- The native eleven-pass schedule succeeds exactly when the raw range, least coordinate and
physical load guards hold. All histogram words fit prior to the guards from the concrete geometry
and literal source room, including at incorrect row declarations. -/
theorem SlottedWriter.raw_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      0 < D.processors → 0 < D.block → D.fields ≤ 2 →
      1000000*(a.stop+3*D.teams*(D.processors*D.literal))+2*a.stop < 2^w →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
          (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit
    dirFit cellNum teams reserved budget million scaled control pointers processors block fields rawRoom rows
  obtain ⟨tr,mid,selected,run,cost,keep,finish⟩ := P.pinned_schedule_with_sources f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum
    teams reserved budget million scaled control pointers rows
  have mass := P.raw_histogram_room f old fresh gates outputs width off ell mac reg G claims pad rawDecl boot shape
    low copied (by omega) blocks bank fit dirFit cellNum processors block fields rawRoom run
  exact ⟨tr,mid,selected,run,cost,keep,finish mass⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorRouteScheduleOwners
section
/-! # Advertised group ownership on the finite field network

The native histogram uses the advertised crossing lengths and the actual sparse delivery
columns. At the public cell enumeration the label scan picks the same labels as the mean
packet plan. Consequently the greedy team for each group agrees before the shared payload
has been checked. Vacant rows and deliveries of width zero make no contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex

variable {l : Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D n : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Each native delivery contributes its exact width to the selected coordinate of
its original receiving cell. This includes zero-width rows with relocated dummy endpoints. -/
theorem directory_incoming_eq (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (size : A → ℕ)
    (number : C ≃ Fin dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount} (place : RowPlacement (networkRows N cell recv size)
      (fromTables dir before ep) number (edgeOrd.sumMap dataOrd)) (cells : l.cells=dir.cells)
    (positive : 0 < l.groups) (axis : Fin (n+1)) (s : Fin l.groups) :
    incomingWidth (directoryLabel cells positive ep n) (directoryRecv cells ep)
        (fun j => (deliveryAt dir before j.val).2) axis s =
      incomingWidth (meanPackedLabel N cell recv size ((List.finRange dir.cells).map number.symm) n l.groups positive)
        recv size axis s := by
  symm
  apply Fintype.sum_of_injective dataOrd dataOrd.injective
  · intro j miss
    have zero := place.unused (.inr j) (by
      rintro ⟨e|a,eq⟩
      · contradiction
      · exact miss ⟨a,Sum.inr.inj eq⟩)
    change (deliveryAt dir before j.val).2=0 at zero
    simp [zero]
  · intro a
    have row := place.live (.inr a)
    change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
      (.delivery (number (recv a)) (size a)) at row
    rcases row with eq | ⟨zs,zt⟩
    · obtain ⟨dst,sz⟩ := Traffic.delivery.inj eq
      have key : finCongr cells (directoryRecv cells ep (dataOrd a)) = number (recv a) :=
        Fin.ext (congrArg Fin.val dst)
      simp only [directoryLabel,key,sz,decoded_tableCodes N cell recv size dir before ep number place]
    · change (deliveryAt dir before (dataOrd a).val).2=0 at zs
      change size a=0 at zt
      simp [zs,zt]

end Cube.GroupWeights

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM


variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride

/-- The native schedule on any in-range advertised declaration uses exactly the greedy
teams of the finite field plan. The placement refers to the original public RAM and the
label/interval run is the one returned by the public scheduling prefix. -/
theorem pinned_declared_team (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (reg : Bank w) (mem : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : L.Declaration) {log mid selected}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg mem log mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let dir := LabelIndex.layout frame (readings mem)
    let input := powerHeaderImage ar f.dst (readings selected)
    BootPins pub f ext raw mem → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ positive : 0 < L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings mem), readings mem (frame+11)=cells →
      declarationInRange rawDecl →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings mem) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm) L.dimension L.alphabet positive →
      (fun g : Fin L.alphabet => TeamNative.owner R ((weightLayout ar frame index).weight input) g.val) =
        declaredTeam ar decl L.label V.recv V.dataWidth R := by
  intro frame raw physical ext index axis decl dir input boot shape low copied positive blocks bank stop fit count
    valid number edgeOrd dataOrd placement labels
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad rawDecl boot shape low copied positive blocks bank stop fit
  have same := (first.unique_of_deterministic (by decide) run).2.2
  subst out
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : (ar).alphabet < 2^w := by
    have bound : (ar).alphabet ≤ (ar).alphabet^2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,lim⟩ := (ar).writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem boot run
    fit stop alphabetFit count positive axis rawDecl (.ofWords endRegs endMem) read
  have weights (g : Fin L.alphabet) :
      wl.weight input g.val=declarationWeight L.blocks L.bitWidth L.alternatives L.copies decl L.label V.recv V.dataWidth g.val := by
    rw [image.weight_eq g]
    simp only [declarationWeight,dite_eq_left g.isLt,Fin.eta]
    apply congrArg (fun k => TeamNative.scaledWeight (incidentWidth L.blocks L.alternatives L.copies decl g) k
      (groupRaw (L.blocks*(L.copies*L.bitWidth)) axis g))
    exact (directory_incoming_eq N L.cell V.recv V.dataWidth number placement (l:=wl) count.symm positive axis g).trans
      (congrArg (fun lab => incomingWidth lab V.recv V.dataWidth axis g) labels.symm)
  have ordinal : axis.val=index := Nat.mod_eq_of_lt valid.1
  rw [← ordinal]
  funext g
  apply congrArg firstMinimum
  exact loads_congr R g.val _ _ (fun j hj => weights ⟨j,hj.trans g.isLt⟩)


open RoutingISA.Evaluator RoutingISA.Transmission

variable {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
variable {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}
local notation "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

/-- Run the complete native scheduling and descriptor-writing program at the declared
teams of the field network. Out-of-range candidates have no schedule return, even if
some decoded coordinate is represented by a wrapped machine index. -/
theorem field_schedule (placement : SlottedWriter ar dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let group := declaredTeam ar decl L.label V.recv V.dataWidth R
    let dir := LabelIndex.layout frame (readings initialRAM)
    let wl := weightLayout ar frame index
    let tl := teamLayout ar R
    let ticks := ((labelPrefixCost frame (readings initialRAM)+publicBootCost ar f.dst)+(minimumCost L.dimension+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks ar frame
    BootPins pub f ext raw initialRAM → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ alphabet : 2 ≤ L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings initialRAM), readings initialRAM (frame+11)=cells →
      f.teams=R+1 → (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w →
      controls+10 < header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=(ar).cellBank ∧
        readings initialRAM (controls+10)=(ar).cellStride →
      0 < dirLayout.processors → 0 < dirLayout.block → dirLayout.fields ≤ 2 →
      1000000*((ar).stop+3*dirLayout.teams*(dirLayout.processors*dirLayout.literal))+2*(ar).stop < 2^w →
      (rows).length+L.alphabet.choose 2 ≤ maxRows →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings initialRAM) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm)
        L.dimension L.alphabet (by omega) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelPrefixCost frame (readings initialRAM) ∧
        (∀ x < (ar).publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage ar f.dst (readings selected)
        let owner := (ar).receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters L.dimension (selectorWidth L.dimension L.alternatives L.copies))) reg initialRAM
          ticks pass (fun z => WriterSources ar frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule ar dirLayout pp lp owner decl group pins pub mac reg initialRAM
          (ticks+writerTicks (rows).length L.alphabet) pass := by
  intro frame raw physical ext index axis decl group dir wl tl ticks boot shape low copied two blocks bank stop
    fit count team budget million scaled control pointers processors block fields rawRoom rowRoom number edgeOrd dataOrd
    traffic labels
  obtain ⟨tr,mid,selected,run,clock,keep,before,full⟩ := placement.raw_schedule f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank stop fit count team rfl
    budget million scaled control pointers processors block fields rawRoom rowRoom
  refine ⟨tr,mid,selected,run,clock,keep,?_⟩
  intro input owner pass
  by_cases valid : declarationInRange rawDecl
  · have same := V.pinned_declared_team R header profile cells cables maxRows stride pub mac f old fresh gates outputs
      width off ell reg initialRAM G claims pad rawDecl run boot shape low copied (by omega) blocks bank stop fit count
      valid number edgeOrd dataOrd traffic labels
    change (fun g : Fin L.alphabet => TeamNative.owner R (wl.weight input) g.val)=group at same
    rw [← same]
    exact ⟨before,full⟩
  · exact ⟨⟨fun h => (valid h.1).elim, fun h => (valid (before.sound h).1.1).elim⟩,
      fun h => (valid h.1).elim, fun h => (valid (full.2 h).1.1).elim⟩

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal

/-- The plan used by the actual ascending mean scan satisfies the label identity
in the advertised-team schedule at its original, possibly permuted cell numbers. -/
theorem meanPlan_directory_labels {D m d cells : ℕ} {P : Type} {bits : P → ℕ} {F : Type*} [Field F]
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (size : A → ℕ) (edgeOrd : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (unique : cs.Nodup) (cover : cs.toFinset=Finset.univ) (cube : FixedCube F)
    (positive : 0<d) {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv size W M (d^(cube.pred+1)))
    (number : C ≃ Fin cells) (ascending : (List.finRange cells).map number.symm=cs) :
    (meanPlan N cell recv size edgeOrd cs unique cover cube positive budget).label =
      meanPackedLabel N cell recv size ((List.finRange cells).map number.symm) cube.pred d positive := by
  rw [ascending]
  rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteRouteNumberedImage
section
/-! # Original finite cell and delivery numbers in the public histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex RoutingISA

variable {l : Layout} {dir : LabelIndex.Layout} {before m : ℕ → ℕ} {ep : Endpoints dir before}
    {D n blocks b K h : ℕ} {P : Type*} {bits : P → ℕ} {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → Fin l.cells) (recv : A → Fin l.cells) (width : A → ℕ)
    (same : l.cells=dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv width) (fromTables dir before ep)
      (finCongr same) (edgeOrd.sumMap dataOrd))

private theorem finRange_cast {x y : ℕ} (e : x=y) :
    (List.finRange y).map (finCongr e).symm = List.finRange x := by
  subst y
  exact List.map_id _

include placed in
/-- Reading the emitted fixed-order rows recovers exactly the source operands'
widths at each original numeric cell and its ascending conditional-mean label.
Slots in the native allocated directory which carry zero bits contribute zero. -/
theorem numbered_directory_image (pos : 0<l.groups) (decl : LengthDeclaration n l.groups)
    (native : PhysicalImage l m blocks b K h decl (directoryLabel same pos ep n)
      (directoryRecv same ep) (fun j => (deliveryAt dir before j.val).2)) :
    PhysicalImage l m blocks b K h decl
      (meanPackedLabel N cell recv width (List.finRange l.cells) n l.groups pos) recv width := by
  refine ⟨native.axes,native.axis,native.rows,native.selectors,native.alphabet,native.blockCount,
    native.blockWidth,?_,?_⟩
  · intro c
    have code := decoded_tableCodes N cell recv width dir before ep (finCongr same) placed n l.groups pos c
    rw [finRange_cast same] at code
    exact (native.labels c).trans (congrArg (fun value => (finFunctionFinEquiv value).val) code)
  · intro c
    rw [native.demands c]
    symm
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j unused
      have empty := placed.unused (.inr j) (by
        rintro ⟨i|a,eq⟩
        · contradiction
        · exact unused ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2=0 at empty
      simp [empty]
    · intro a
      have correct := placed.live (.inr a)
      change rowEquivalent
        (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
        (.delivery ((finCongr same) (recv a)) (width a)) at correct
      rcases correct with eq | ⟨empty,zero⟩
      · obtain ⟨dest,size⟩ := Traffic.delivery.inj eq
        have index : directoryRecv same ep (dataOrd a) = recv a := Fin.ext (congrArg (fun j : Fin dir.cells => j.val) dest)
        rw [index,size]
      · change (deliveryAt dir before (dataOrd a).val).2=0 at empty
        change width a=0 at zero
        simp only [empty,zero,ite_self]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedPrepRange
section
/-! # Range, minimum and load guards forced by the actual signed public phase

Cut an arbitrary returning preparation at its physical geometry, directory
and group-schedule instructions. The genuine pinned prefix consumes no
private bits, so its returned registers and published directory are the ones
in this run. The eleven-stage schedule then excludes every malformed raw
declaration before routing or private cells can return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {s reg : Bank w} {m input : Memory w}

/-- Cut the actual profile return at the end of the genuine pinned geometry
and private-directory publication, retaining every event of the group suffix. -/
theorem groups_after_pinned {n K h : ℕ} {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg input)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule n K h) pub mac s m) :
    ∃ suffix, Runs pub mac (scheduleGroups n (selectorWidth n K h)) reg input suffix r.val.2.1 r.val.2.2 ∧
      r.val.1=pre++suffix := by
  have cut : Runs pub mac (.seq (.seq epochPlacement Packing.Directory.ISA.program) (scheduleGroups n (selectorWidth n K h)))
      s m r.val.1 r.val.2.1 r.val.2.2 :=
    (Runs.block_append_iff (a := [epochPlacement,Packing.Directory.ISA.program])
      (b := [scheduleGroups n (selectorWidth n K h)]) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp r.property
  obtain ⟨t,mt,es,fs,trace,prior,post⟩ := Runs.seq_iff.mp cut
  let orig : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(pre,reg,input),prefixRun⟩
  let observed : Returns (.seq epochPlacement Packing.Directory.ISA.program) pub mac s m := ⟨(es,t,mt),prior⟩
  have eqn := return_eq_of_empty pub mac (show (Code.seq epochPlacement Packing.Directory.ISA.program).nativeOnly=true by decide)
    orig observed noBits
  obtain ⟨rfl,rfl,rfl⟩ : pre=es ∧ reg=t ∧ input=mt :=
    ⟨congrArg (fun z => z.val.1) eqn,congrArg (fun z => z.val.2.1) eqn,congrArg (fun z => z.val.2.2) eqn⟩
  exact ⟨fs,post,trace⟩

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
variable (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
variable (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
variable (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
variable (R X : ℕ)

local notation3 "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 "raw" => padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
local notation3 "physical" => geometryInputs fresh G.length gates outputs width w ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s
local notation3 "ext" => jointFields (ar.extension old) fresh G.length gates outputs width off ell ar.header.d ar.n ar.header.blocks ar.b ar.h ar.s

/-- Physical input words and numeric room for the raw scheduler on the pinned
processor. All fields are prior to any range or minimum test of the declaration. -/
structure PinnedRawInput : Prop where
  boot : BootPins pub f ext raw published
  geometry : ar.header=physical
  frameSpace : (pub 0).val+112 ≤ ar.header.header
  copied : f.dst+(raw).length ≤ ar.header.header
  alphabet : 2 ≤ ar.header.d
  blocks : 0 < ar.header.blocks
  bank : 0 < bankWidth ar.n ar.b ar.h ar.K ar.s
  arena : ar.stop < 2^w
  labels : LabelPrefixFits (pub 0).val w (readings published)
  cells : readings published ((pub 0).val+11)=ar.cells
  teamCount : f.teams=R+1
  teamArena : ar.teams=R+1
  budget : (old 0).val=X
  million : 1000000 < 2^w
  scaled : 1000000*X*(R+1) < 2^w
  controlLow : controls+10 < ar.header.header
  pointers : readings published ((pub 0).val+92)=controls ∧ readings published (controls+9)=ar.cellBank ∧
    readings published (controls+10)=ar.cellStride
  processors : 0 < D.processors
  payload : 0 < D.block
  fields : D.fields ≤ 2
  rawSpace : 1000000*(ar.stop+3*D.teams*(D.processors*D.literal))+2*ar.stop < 2^w
  records : (D.directory pp lp).length+ar.header.d.choose 2 ≤ ar.maxRows

variable (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
  f old fresh gates outputs width off ell controls G claims pad rawDecl R X)

local notation3 "wl" => weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)
local notation3 "tl" => teamLayout ar R

include P room in
/-- A complete signed profile return forces the declared coordinate and every
row word in range, the actual least coordinate, and all team and global load
guards on the genuine native chooser and interval image. -/
theorem raw_guards {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[]) (r : Returns (schedule ar.n ar.K ar.h) pub mac s m) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ x < ar.publicBase, readings selected x=readings published x) ∧
      capacities wl tl X (powerHeaderImage ar f.dst (readings selected)) := by
  obtain ⟨es,actual,_⟩ := groups_after_pinned prefixRun noBits r
  obtain ⟨tr,mid,selected,chooser,_,low,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad rawDecl R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨range,least,cap⟩,_⟩ := test.2 actual
  exact ⟨range,least,tr,mid,selected,chooser,low,cap⟩

include P room in
/-- An out-of-range coordinate or row word, or a wrong least coordinate, has
an empty fiber of complete signed preparations at these original pinned inputs. -/
theorem visits_empty_of_bad_raw {pre : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.seq epochPlacement Packing.Directory.ISA.program) s m pre reg published)
    (noBits : pre.flatMap TeamRAM.Event.choices=[])
    (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (bad : ¬(declarationInRange rawDecl ∧ declaredMinimum rawDecl)) :
    IsEmpty (Visits table pub mac s m) := by
  refine ⟨fun visit => bad ?_⟩
  obtain ⟨range,least,_⟩ := raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room
    prefixRun noBits visit.profile
  exact ⟨range,least⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISASignedAdmittedWriters
section
/-! # The complete native group writer for an admitted signed broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing TeamContraction CubeHeaderInstall VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LocalRow JointHeader

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells}
  {id : I ↪ ℕ} {widths : I → ℕ} (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "published" => Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "dec" => Prod.mk axis (fun p j => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "initial" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings published)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "owners" m => fun j : Fin ar.header.d => TeamNative.owner R ((wl).weight (initial m)) j.val

include P in
/-- A declaration passing the true label and histogram guards yields a physical
eleven-stage return with its writer receipts and measured charge. Its first
label memory is available for comparison across different exterior assignments. -/
theorem admitted_writers
    (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad word R X)
    (range : declarationInRange word) (minimum : declaredMinimum word)
    (admitted : ∀ {es z m}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg
      published es z m → capacities wl tl X (initial m)) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase, readings selected j=readings published j) ∧
      TestRun pub mac (.block (beforeWriters ar.n (selectorWidth ar.n ar.K ar.h))) reg published
        ticks (declarationInRange word ∧ declaredMinimum word ∧ capacities wl tl X (initial selected))
        (fun h => WriterSources ar (pub 0).val controls f.team R dec (owners selected) (readings pub)
          (initial selected) (readings published) h.mem w) ∧
      ∃ events endReg out, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published events endReg out,
        ReturnedWriters ar D pp lp (ar.receivingOwner (pub 0).val axis R (initial selected)) dec (owners selected)
          pins H ∧ traceCost events ≤ ticks+writerTicks (D.directory pp lp).length ar.header.d := by
  obtain ⟨es,z,selected,run,cost,low,source,forward⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  exact ⟨es,z,selected,run,cost,low,source,forward.1 ⟨range,minimum,admitted run⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalHostDataTerm
section
/-! # Applying the host reader to the returned slotted writer and its actual packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- The original writer fixes the slot type, its finite enumeration and the three address maps.
They are common to the teams whose returned writers will use them. -/
private meta def returnedSlotInventory (writers : Expr) : TermElabM (Array Expr) := do
  forallBoundedTelescope (← inferType writers) (some 1) fun teams writerType => do
    unless teams.size == 1 do throwError "expected one returned writer per team"
    let some writer ← whnfUntil writerType ``SlottedWriter | throwError "expected the returned SlottedWriter"
    let operands := writer.getAppArgs
    let inventory := operands.extract (operands.size - 5) operands.size
    unless inventory.size == 5 do throwError "incomplete slotted writer inventory"
    for operand in inventory do
      if operand.containsFVar teams[0]!.fvarId! then throwError "the slot inventory varies by team"
    return inventory

/-- The raw input records the common volume used when the pinned packet was opened. -/
private meta def returnedPacketVolume (rawInputs : Expr) : TermElabM Expr := do
  forallBoundedTelescope (← inferType rawInputs) (some 1) fun teams inputType => do
    unless teams.size == 1 do throwError "expected one raw input per team"
    let some input ← whnfUntil inputType ``PinnedRawInput | throwError "expected the returned PinnedRawInput"
    let volume := input.getAppArgs.back!
    if volume.containsFVar teams[0]!.fvarId! then throwError "the packet volume varies by team"
    return volume

/-- Supply the original host reader from the first slot after its capacity bound through the
shared read. The packet fixes the volume and decoded declaration. The actual writer receipt
fixes the register bank. The resulting reader takes the original pin inputs next. -/
elab (name := nativeHostDataTerm) "nativeHostData% " callee:ident
    &"from" "[" frames:term "," processors:term "," guess:term "," inputs:term "," team:term "," writes:term "]"
    &"buffer" "[" old:term "," fresh:term "," gates:term "," outputs:term "," width:term "," off:term "," ell:term ","
      ctl:term "," bits:term "," claims:term "," pad:term "," raw:term "]"
    &"opening" rawInput:term:max &"reports" reg:term:max issued:term:max &"reads" shared:term:max : term => do
  let read (source : Term) : TermElabM Expr := elabTerm source none
  let reader ← elabTerm (← `(@$callee)) none
  let writers ← read writes
  let inventory ← returnedSlotInventory writers
  let rawFields ← read rawInput
  let volume ← returnedPacketVolume rawFields
  let source := inventory ++ #[← read frames, ← read processors, ← read guess, ← read inputs, ← read team, writers]
  let packet := #[← read old, ← read fresh, ← read gates, ← read outputs, ← read width, ← read off, ← read ell,
    ← read ctl, volume, ← read bits, ← read claims, ← read pad, ← read raw, rawFields]
  let atDecode := mkAppN reader (source ++ packet)
  let .forallE name domain _ _ ← whnf (← inferType atDecode) | throwError "missing the decoded declaration"
  unless name.eraseMacroScopes == `decoded do throwError "expected the decoded declaration, got {name}"
  let some equality ← whnfUntil domain ``Eq | throwError "the decoded declaration must be an equality"
  let decoded ← mkEqRefl equality.getAppArgs[1]!
  let afterRead := mkAppN atDecode #[decoded, ← read reg, ← read issued, ← read shared]
  let .forallE next _ _ _ ← whnf (← inferType afterRead) | throwError "missing the native pin continuation"
  unless next.eraseMacroScopes == `input do throwError "expected the native pin input, got {next}"
  return afterRead

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockFinitePrefix
section
/-! # The finite field processor's physical clock before the private suffix

The eleven group-schedule fragments use the frame left by the delivery
publication. The subsequent transmission loop charges each incident row,
including local ones, and the two-hop validators use the rounded link capacity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical LocalRow Transmission TeamScales Filter Finset


/-- The precise clock returned by the real pinned schedule on a candidate declaration. -/
def rawScheduleTicks (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ) :=
  ((labelPrefixCost frame before+publicBootCost a saved)+(minimumCost a.n+
    (GroupWeights.ticks (weightLayout a frame index)+TeamNative.assignmentTicks (teamLayout a R)+
      (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame+writerTicks dataCount a.header.d

/-- The actual decoded cell count, number of product labels, populated demands,
and header coordinate count identify each native loop with its calibrated charge. -/
theorem rawScheduleTicks_eq (a : CubeArena.Layout) (frame saved index R dataCount : ℕ) (before : ℕ → ℕ)
    (cells : before (frame+11)=a.cells) (labels : before (frame+56)=a.alphabet) (rows : before (frame+9)=dataCount)
    (axes : a.header.a=a.n+1) :
    let l := LabelIndex.layout frame before
    rawScheduleTicks a frame saved index R dataCount before =
      descriptorTicks l before (l.labels-1) (a.n+1) (weightLayout a frame index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  intro l
  have c : l.cells=a.cells := cells
  have z : l.labels=a.alphabet := labels
  have d : l.deliveryCount=dataCount := rows
  change l.labels=a.header.d^(a.n+1) at z
  simp only [rawScheduleTicks,labelPrefixCost,publicBootCost,minimumCost,directoryTicks,writerTicks,
    descriptorTicks,declarationTicks,GroupWeights.checkedTicks,teamLayout,CubeHeaderInstall.Inputs.cost,
    CubeHeaderInstall.Inputs.decoder,CubeArena.Layout.pairWriter,PairDirectory.Layout.count,PairDirectory.Layout.Z]
  change _=LabelIndex.directoryTicks l (l.labels-1) before+_+_+_+_+(CellBanks.setup.slots+l.cells*15+1)+
    (30+(l.labels*l.labels)*(24+27*(a.n+1)))+(DataWriter.setup.slots+l.deliveryCount*(DataWriter.step.slots+1)+5)+
    SharedRows.budget a.header.d+_
  rw [c,d,z,axes]
  simp only [l,HeaderDecode.cost]
  ring

/-- The schedule run used in the finite return fiber is charged by the same
physical allowance on every returning path from these published words. -/
theorem rawSchedule_return {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)} {pins : Pins.Layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} {pass : Prop} (saved index : ℕ)
    (clocked : PublicSchedule a D pp lp owner decl group pins pub mac s m
      (rawScheduleTicks a (pub 0).val saved index R (D.directory pp lp).length (readings m)) pass)
    (cells : readings m ((pub 0).val+11)=a.cells) (labels : readings m ((pub 0).val+56)=a.alphabet)
    (rows : readings m ((pub 0).val+9)=(D.directory pp lp).length) (axes : a.header.a=a.n+1)
    (z : Returns (scheduleGroups a.n (Tally.selectorWidth a.n a.K a.h)) pub mac s m) :
    let l := LabelIndex.layout (pub 0).val (readings m)
    traceCost z.val.1 ≤ descriptorTicks l (readings m) (l.labels-1) (a.n+1) (weightLayout a (pub 0).val index) (teamLayout a R)+
      declarationTicks (a.header.decoder saved) a.n (Tally.selectorWidth a.n a.K a.h) := by
  obtain ⟨_,_,_,history,_,charge⟩ := clocked.1 (clocked.2 z.property).1
  rw [(z.property.unique_of_deterministic (OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.groups_deterministic ..) history.runs).1]
  exact charge.trans_eq (rawScheduleTicks_eq a _ _ _ _ _ _ cells labels rows axes)

/-- Bound the actual route setup and full endpoint transmission allowance.
Nonlocal traffic is bounded by the same scheduled source table used for
the real local and remote transmission bits. -/
theorem finiteRouteTicks_le {w base n : ℕ} {ξ : ℝ} (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Range w) (self : Word w) (u : Fin l.teams) (fit : f.Fits w base) (same : f.teams=l.teams)
    (link : f.link=TeamScales.link ξ f.teams n) (labels : ∀ i<l.count, (row i).first<l.teams ∧ (row i).second<l.teams)
    (sent : ℕ) (outgoing : 256*sent ≤ exterior ξ f.processors n)
    (endpoints : ∀ v : Fin l.teams, (∑ i ∈ range l.count, endpointWidth (row i) v.val) ≤ sent+exterior ξ f.processors n/256)
    (readback : (∑ i ∈ range l.count, (actual i).incident self) = ∑ i ∈ range l.count, endpointWidth (row i) u.val) :
    routeSetupBudget l row f+256*(1+l.count+∑ i ∈ range l.count, (actual i).incident self) ≤
      2048*(exterior ξ f.processors n+(l.teams+1)^3+l.count+1) := by
  let X := exterior ξ f.processors n
  have demand (v : Fin l.teams) : ∑ j, Routing.demand (l.widthMatrix row) v j ≤ X/64 := by
    rw [l.demand_sum_eq row labels]
    have le : (∑ i ∈ range l.count, (row i).exteriorWidth v.val) ≤ ∑ i ∈ range l.count, endpointWidth (row i) v.val := by
      apply sum_le_sum
      intro i _
      unfold TableRow.exteriorWidth endpointWidth
      split_ifs <;> omega
    have cap := le.trans (endpoints v)
    dsimp only [X]
    omega
  have checked := routingCheckTicks_le f l row fit same ξ n link demand
  have setup : routeSetupBudget l row f ≤ routingCheckTicks f l row := by unfold routeSetupBudget routingCheckTicks; omega
  have real := endpoints u
  rw [readback]
  omega

/-- Measured startup, geometry, publication and the native schedule/route leave
at least half the original integer clock for the private field computation. -/
theorem finitePrefix_remaining {front publication schedule route ticks : ℕ}
    (startup : 4*front ≤ ticks) (published : 8*publication ≤ ticks) (routed : 8*(schedule+route) ≤ ticks) :
    schedule+route ≤ ticks-(front+publication) ∧
      ticks/2 ≤ (ticks-(front+publication))-(schedule+route) := by omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedScheduledBudget
section
/-! # The native team budget on the scheduled RAM of a returned signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM


variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P room in
set_option maxHeartbeats 1200000 in
/-- The actual returning writer has passed the native group checks. They
control every realization of its exact greedy assignment on the same
returned label/interval output, including the one stored by NativeEntry. -/
theorem WriterHistory.pinned_budget_on_return {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg published)
    (select : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h)
    (spells : (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by
      rw [room.geometry]; rfl) ▸ raw = broadcast ar.b ar.s select) :
    let decl := Scatter.Assignment.Routed.trueDeclaration ar.b ar.s select
    let tl := teamLayout ar R
    let prof := powerHeaderImage ar f.dst (readings z.val.2.2)
    ∀ scheduled : ℕ → ℕ, GroupWeights.ScheduleResult (weightLayout ar (pub 0).val decl.1.val) tl prof scheduled →
      (TeamBudget.Layout.mk (R+1) X tl.totals).Passes scheduled := by
  intro decl tl prof scheduled elected
  obtain ⟨tr,mid,selected,chooser,_,_,_,test⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  obtain ⟨⟨_,_,cap⟩,_⟩ := test.2 W.runs
  obtain rfl : selected=z.val.2.2 := (chooser.unique_of_deterministic (by decide) z.property).2.2
  have shape : ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s := by rw [room.geometry]; rfl
  have axis : decl.1.val=readCode (ar.n+1) raw.1 := (canonicalRead select raw shape spells).1.symm
  apply (elected.passes_iff X).mpr
  rw [axis]
  exact cap

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CubeRouteCommonOwners
section
/-! # A common team assignment from the actual public data, labels and declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena Transmission Packing.Directory

variable (a : CubeArena.Layout) (frame : ℕ) (axis : Fin (a.n+1)) (R : ℕ)
local notation "weights" => weightLayout a frame axis.val

theorem array_word (m : ℕ → ℕ) (saved : ℕ) {x : ℕ} (lo : a.publicBase ≤ x) (hi : x < a.powerBase) :
    powerHeaderImage a saved m x = m x := by
  change headerImage a.header a.n _ _ (CubePowers.image a.header.d a.powerBase (a.n+1) m) x = _
  rw [headerImage_outside _ _ _ _ _ _ (.inr ((arena_label_arrays a).1.trans lo))]
  simp [CubePowers.image,show ¬a.powerBase ≤ x by omega]

/-- The power and header passes retain precisely the label and incoming demand of every cell. -/
theorem cell_words_after_header (m : ℕ → ℕ) (saved c : ℕ) (hc : c < a.cells) :
    powerHeaderImage a saved m (a.publicBase+c) = m (a.publicBase+c) ∧
      powerHeaderImage a saved m (a.demands+c) = m (a.demands+c) := by
  obtain ⟨_,endLabels,startData,endData,widths⟩ := arena_label_arrays a
  exact ⟨array_word a m saved (by omega) (by omega),array_word a m saved (by omega) (by omega)⟩

/-- The shared dense declaration seen by the physical group schedule is exactly the table
in the pinned nine-stage return. This holds through both intervening directory writers. -/
theorem NativeEntry.stored_rows {w controls : ℕ} {input orig final : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}
    (entry : NativeEntry a frame controls axis R input orig final)
    (sources : DirectorySources a frame controls axis P w final)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1)
    (table : ∀ m, P m → CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows) :
    CubeLengths.StoredRows input (a.header.header+13+a.header.entries) rows := by
  obtain ⟨assigned,res,im⟩ := entry.image
  obtain ⟨ms,mc,prop,cells,pairs⟩ := sources
  have stored := table (readings ms) prop
  intro u v j
  let x := a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).val
  have rowLt := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
  have below : x < a.header.packetBase := by
    change _ < a.header.d*a.header.d*(a.n+1) at rowLt
    simp only [x,CubeHeaderInstall.Inputs.packetBase,CubeHeaderInstall.Inputs.entries,axes]
    omega
  obtain ⟨hh,lab,grp,own,pair,host,rec,stop⟩ := a.writer_order
  have hp := (arena_label_arrays a).1
  have actual := scheduled_before a res im.pairRows ⟨rfl,rfl,rfl,rfl,rfl⟩ (x:=x) (by omega)
  have after := pairs.outside x (Or.inl (by change x < a.pairDirectory; omega))
  have c := (a.cellWriter frame controls axis).written_outside (readings ms) (a.cellWriter frame controls axis).cells x
    (Or.inl (by change x < a.hostDirectory; omega))
  change input x = _
  rw [← actual,after,congrFun cells x,c]
  exact stored u v j

private theorem row_word {m : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (stored : CubeLengths.StoredRows m (a.header.header+13+a.header.entries) rows)
    (s t : ℕ) (hs : s < a.header.d) (ht : t < a.header.d) :
    m ((weights).rowAddr s t) = rows (Sym2.mk ⟨min s t,(min_le_left s t).trans_lt hs⟩ ⟨max s t,max_lt hs ht⟩) axis := by
  let x : Fin a.header.d := ⟨min s t,(min_le_left s t).trans_lt hs⟩
  let y : Fin a.header.d := ⟨max s t,max_lt hs ht⟩
  have le : x ≤ y := (min_le_left s t).trans (le_max_left s t)
  have read := stored x y axis
  rw [CubeLengths.entryOrder_val,ite_eq_left le] at read
  simpa only [x,y,weightLayout,GroupWeights.Layout.rowAddr,Nat.add_assoc] using read

private theorem loads_prefix (left right : ℕ → ℕ) (k : ℕ) (eq : ∀ j < k, left j=right j) :
    TeamNative.loads R left k=TeamNative.loads R right k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [TeamNative.loads,TeamNative.loads,ih (fun j hj => eq j (by omega)),eq k (by omega)]

/-- The same physical declaration and actual native per-cell words force the same integer
histogram, greedy owner of each symbol and receiving team of each placed cell. -/
theorem common_owners {u v : ℕ → ℕ} (positive : 0 < a.header.d)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (first : CubeLengths.StoredRows u (a.header.header+13+a.header.entries) rows)
    (second : CubeLengths.StoredRows v (a.header.header+13+a.header.entries) rows)
    (cells : ∀ c < a.cells, u (a.publicBase+c)=v (a.publicBase+c) ∧ u (a.demands+c)=v (a.demands+c)) :
    (∀ s < a.header.d, (weights).weight u s=(weights).weight v s) ∧
      (∀ s : Fin a.header.d, TeamNative.owner R ((weights).weight u) s.val =
        TeamNative.owner R ((weights).weight v) s.val) ∧
      ∀ c < a.cells, a.receivingOwner frame axis R u c = a.receivingOwner frame axis R v c := by
  have symbol (c : ℕ) (hc : c < a.cells) : (weights).symbol u c = (weights).symbol v c := by
    change u (a.publicBase+c)/_ % _ = v (a.publicBase+c)/_ % _
    rw [(cells c hc).1]
  have same (s : ℕ) (hs : s < a.header.d) : (weights).weight u s=(weights).weight v s := by
    unfold GroupWeights.Layout.weight
    congr 1
    · apply Finset.sum_congr rfl
      intro q _
      have modLt := Nat.mod_lt q positive
      unfold GroupWeights.Layout.rowCharge
      rw [show (weights).groups = a.header.d from rfl]
      rw [row_word a frame axis first s (q%a.header.d) hs modLt,row_word a frame axis second s (q%a.header.d) hs modLt]
    · apply Finset.sum_congr rfl
      intro c hc
      have inside : c < a.cells := Finset.mem_range.mp hc
      unfold GroupWeights.Layout.dataCharge
      rw [symbol c inside]
      change (if _ then u (a.demands+c) else 0) = if _ then v (a.demands+c) else 0
      rw [(cells c inside).2]
  have owners (s : Fin a.header.d) : TeamNative.owner R ((weights).weight u) s.val =
      TeamNative.owner R ((weights).weight v) s.val :=
    congrArg firstMinimum (loads_prefix R _ _ s.val (fun j hj => same j (hj.trans s.isLt)))
  refine ⟨same,owners,fun c hc => ?_⟩
  unfold CubeArena.Layout.receivingOwner
  rw [symbol c hc]
  exact owners ⟨(weights).symbol v c,Nat.mod_lt _ positive⟩

/-- Reindex the data compiler's placement by the common receiver assignment, using
only cell numbers that actually occur in its positive-width directory. -/
theorem DemandInput.congr_owner {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {w : ℕ}
    {pub : Arg → Word w} {m : Memory w} {u v : ℕ → Fin (R+1)} (h : DemandInput a D pp lp u pub m)
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (place : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, u c=v c) : DemandInput a D pp lp v pub m := by
  refine ⟨h.ready,h.records,h.count,h.raw,fun i => ?_⟩
  have eq := same _ (BankPlacement.populated_cell_lt place bounds i)
  exact ⟨(h.cells i).1.trans (congrArg Fin.val eq),(h.cells i).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI
end
end
end
