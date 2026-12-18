module
-- Regrouped for the proof of MO-444412. See NOTICE and audit/.
public import OAI.Grouped.G052
public import OAI.Fused.W0074
public import OAI.Fused.W0088
public import OAI.Fused.W0087
public import OAI.Grouped.G039
public import OAI.Grouped.G034
public import OAI.Fused.W0069
public import OAI.Grouped.G001
public import OAI.Fused.W0085
public import OAI.Fused.W0086
public import OAI.Fused.B0357
public import OAI.Grouped.G040
public import OAI.Compact.P103
public import OAI.Grouped.G051
public import OAI.Fused.W0082
public import OAI.Grouped.G048
public import OAI.Grouped.G050
public import OAI.Grouped.G041
public import OAI.Grouped.G045
public import OAI.Grouped.G037
public import OAI.Compact.P119
public import OAI.Grouped.G054
public import OAI.Grouped.G055
public import OAI.Grouped.G042
public import OAI.Grouped.G049
public import OAI.Fused.W0072a
public import OAI.Fused.W0038

@[expose] public section

-- ORIGINAL MODULE OAI.Fused.W0107
section


-- SOURCE OAI.Computability.BorderVNP.RoutingISAScheduleClockPublishedFields
section
/-! # The geometry and signed-report words at each owned merge row

The geometry publication supplies the original descriptor, public and
private source sections. Each real report return supplies the two sidecar
counters and concatenated binding records. These words survive the
fragment directory, stable bucket and task-row writes in the fixed arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

private theorem records_le_words (rs : List Record) : rs.length ≤ (rs.flatMap record).length := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 1≤(record x).length := by cases x <;> simp [record]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- The complete binding records and both counters of the actual sampled
report are still present at the word memory returned by the task builder. -/
theorem supplement_at_builder {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)}
    {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings next) := by
  let c := cs[i]
  let cursor := (cs.take i.val).foldl (fun z c => c.after z) q
  let rows := bindingRows c.bundles (c.localStart cursor)
  have input := report_return_supplement alloc seed r i
  obtain ⟨source,number,length⟩ := input
  have keep (z : ℕ) (hz : a.fragments.limit ≤ z) (top : z<a.before.limit) :
      readings next z=readings r.val.2.2 z := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : z≠b.frame+90)]
    rw [b.image_outside _ _ le_rfl z (by
      rintro (h|⟨j,_,h⟩|h)
      · change b.tasks≤z ∧ _ at h; omega
      · change z=b.calls+3*j at h; omega
      · omega)]
    exact e.original z (by omega) (.inr hz)
  have mem : c∈cs := List.getElem_mem _
  have num := alloc.number_lt c mem
  have extent := alloc.supplements c mem
  have scaled := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt num)
  rw [Nat.succ_mul] at scaled
  have srcBase := alloc.supplement
  have stride := alloc.stride
  have ctrBase := alloc.counters
  have srcLo : a.fragments.limit≤a.before.supplement := Nat.le_add_right ..
  have srcEnd : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride=a.before.counters := rfl
  have ctrEnd : a.before.counters+2*a.before.bound.cells≤a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have width : (rows.flatMap record).length ≤ a.before.bound.supplementStride := (binding_words ..).le.trans extent
  change WordsAt (readings next) (rl.supplement+c.number*rl.supplementStride) (rows.flatMap record) ∧
    readings next (rl.counters+2*c.number)=rows.length ∧ readings next (rl.counters+2*c.number+1)=(rows.flatMap record).length
  refine ⟨?_,(keep _ (by omega) (by omega)).trans number,(keep _ (by omega) (by omega)).trans length⟩
  intro j
  have lt := j.isLt
  have dst := keep (rl.supplement+c.number*rl.supplementStride+j.val) (by omega) (by rw [srcBase,stride]; omega)
  exact dst.trans (source j)

/-- The final original descriptor, real private box sources and signed
sidecar words establish a merge row before compression. Only the two
needed scalar words of the original tail and the original chunk sources
are read from the geometry publication. -/
theorem MergeFields.ofPublished {Site : Type} {w table controls i exclusive description : ℕ}
    (o : Owned Site) (m : Memory w) (origin : ℕ → ℕ)
    (geo : CellMemory o.placed o.geometry exclusive origin) (row : o.typed.Stored m table i)
    (ctl : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (descKept : ∀ j : Fin (CellPacket.descriptors (Supplement.prefixChunks o.placed)).length,
      readings m (o.placed.descriptorBase+j.val)=origin (o.placed.descriptorBase+j.val))
    (pubKept : ∀ j : Fin ((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length,
      readings m (o.placed.publicBase+j.val)=origin (o.placed.publicBase+j.val))
    (geomKept : ∀ j : Fin (fieldList record o.placed.rows++fieldList vector o.placed.reports).length,
      readings m (o.geometry+j.val)=origin (o.geometry+j.val))
    (tailKept : ∀ j ∈ [1,2], readings m (o.layout.tail+j)=origin (o.layout.tail+j))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings m) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    {rl : ReportLayout} (c : ReportCell rl) (cursor : ReportCursor) (saved : c.SupplementStored cursor (readings m))
    (bindings : o.extra=bindingRows c.bundles (c.localStart cursor))
    (supplement : o.layout.supplement=rl.supplement+c.number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*c.number)
    (reports : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w)
    (separated : exclusive≤o.layout.merged)
    (geometryEnd : o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤o.layout.supplement)
    (supplementEnd : o.layout.supplement+(o.extra.flatMap record).length<2^w) : MergeFields o table controls i m := by
  have supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record) := by
    rw [bindings,supplement]; exact saved.1
  have source := geo.metadata o m descKept pubKept geomKept delivered bodies sizes supp
  have tail := geo.tail
  rw [endPrefix] at tail
  have ptr := (tailKept 1 (by decide)).trans (tail ⟨1,by simp⟩)
  have words := (tailKept 2 (by decide)).trans (tail ⟨2,by simp⟩)
  have count : readings m o.layout.counters=o.extra.length := by rw [bindings,counters]; exact saved.2.1
  have len : readings m (o.layout.counters+1)=(o.extra.flatMap record).length := by rw [bindings,counters]; exact saved.2.2
  have ex := geo.endAddress
  rw [endPrefix] at ex
  have last := tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix row
  have tailFit := last.symm.trans_lt (m (table+7*i+1)).isLt
  have head := records_le_words o.placed.rows
  have extra := records_le_words o.extra
  simp only [List.length_append,fieldList,List.length_cons] at geometryEnd
  refine ⟨row,ctl,ptr,?_,count,len,reports,endPrefix,source,⟨tailFit,counterFit,?_,?_⟩,Or.inr (ex ▸ separated)⟩
  · rw [reports]; exact words
  · change o.geometry+1+(o.placed.rows.flatMap record).length<2^w; omega
  · change o.placed.rows.length+o.extra.length<2^w; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedBuilderMergeFields
section
/-! # Reading the original and supplemental packets on a real signed builder return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f orig fit cells) (l : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=l.published (readings e.output))
    (calls : a.fragments.start≤l.calls) (tasks : a.fragments.start≤l.tasks)

include image calls tasks in
/-- The two stable fragment passes and compact task publisher retain each
original word below the fragment reservation, outside their two control stores. -/
theorem signedBuilder_original {addr : ℕ} (low : addr < a.fragments.start) (root : addr ≠ l.frame+90)
    (control : addr ≠ f.control+29) : readings next addr = readings orig addr := by
  rw [image,task_published_outside]
  · exact e.original addr control (Or.inl low)
  · rintro (h|⟨c,_,rfl⟩|h)
    · omega
    · change l.calls+3*c < a.fragments.start at low
      omega
    · exact root h

/-- The canonical descriptors, public geometry words and delivered opaque
strings survive the fragment emitter, stable bucket, and compact builder.
The final four-word source and the original seven-word row refer to the
same sampled report cursor. -/
theorem signedBuilder_mergeFields {Site : Type} {description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {cursor : ReportCursor}
    (allocation : ReportAllocation a.before a.after banks rl reports cursor)
    (seed : PreparedReportInput pub m reports cursor description)
    (r : Returns prepareCellReports pub mac s m) (j : Fin reports.length)
    {fit₀ : f.Fits w (readings r.val.2.2)} (emitted : FragmentRows.SparseEmission a f r.val.2.2 fit₀ cells)
    (built : readings next=l.published (readings emitted.output))
    (lowFrame : l.frame+112≤a.fragments.limit) (lowControl : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤l.calls ∧ a.before.limit≤l.tasks)
    {table four i endAddr : ℕ} (o : Owned Site) (geo : CellMemory o.placed o.geometry endAddr (readings r.val.2.2))
    (row : o.typed.Stored next table i)
    (controls : WordsAt (readings next) (four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (pubLow pubHigh : ℕ)
    (range : pubHigh≤a.fragments.start ∧ (l.frame+90<pubLow ∨ pubHigh≤l.frame+90) ∧
      (f.control+29<pubLow ∨ pubHigh≤f.control+29))
    (desc : pubLow≤o.placed.descriptorBase ∧ endAddr≤pubHigh)
    (words : pubLow≤o.placed.publicBase ∧ o.placed.publicBase+((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length ≤ pubHigh)
    (geom : pubLow≤o.geometry ∧ o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤pubHigh)
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings r.val.2.2) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (slot : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      let addr := o.placed.slot j
      addr+description≤a.fragments.start ∧ (l.frame+90<addr ∨ addr+description≤l.frame+90) ∧
        (f.control+29<addr ∨ addr+description≤f.control+29))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    (bindings : o.extra=bindingRows reports[j].bundles (reports[j].localStart ((reports.take j.val).foldl (fun z c => c.after z) cursor)))
    (supplement : o.layout.supplement=rl.supplement+reports[j].number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*reports[j].number)
    (reportWords : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w) (apart : endAddr≤o.layout.merged)
    (suppLo : pubHigh≤o.layout.supplement) (suppHi : o.layout.supplement+(o.extra.flatMap record).length<2^w) :
    MergeFields o table four i next := by
  have after : a.fragments.start ≤ a.before.limit := by
    rw [a.before.footprint]
    have top : a.fragments.start ≤ a.before.start := by
      change a.fragments.start ≤ a.fragments.limit
      rw [a.fragments.footprint]
      omega
    omega
  have fromOutput {addr : ℕ} (below : addr < a.fragments.start) (root : addr ≠ l.frame+90) (control : addr ≠ f.control+29) :
      readings next addr = readings r.val.2.2 addr :=
    signedBuilder_original emitted l next built (after.trans high.1) (after.trans high.2) below root control
  have read (addr : ℕ) (lo : pubLow≤addr) (hi : addr<pubHigh) : readings next addr=readings r.val.2.2 addr :=
    fromOutput (hi.trans_le range.1) (by rcases range.2.1 with h|h <;> omega) (by rcases range.2.2 with h|h <;> omega)
  have last := geo.endAddress
  have ptr := prefixEnd
  have saved := supplement_at_builder allocation seed r j emitted l next built lowFrame lowControl high
  refine MergeFields.ofPublished o next (readings r.val.2.2) geo row controls prefixEnd ?_ ?_ ?_ ?_ ?_
    bodies sizes reports[j] _ saved bindings supplement counters reportWords counterFit apart (geom.2.trans suppLo) suppHi
  · intro d
    exact read _ (desc.1.trans (Nat.le_add_right ..)) (by have := d.isLt; have := desc.2; omega)
  · intro d
    exact read _ (words.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le words.2)
  · intro d
    exact read _ (geom.1.trans (Nat.le_add_right ..)) (Nat.add_lt_add_left d.isLt _ |>.trans_le geom.2)
  · intro k hk
    have low₀ := desc.1
    have high₀ := desc.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rw [←prefixEnd]
    exact read _ (by omega) (by omega)
  · intro u member b used
    obtain ⟨before,root,control⟩ := slot u member
    have bit := b.isLt
    have eqn := fromOutput (addr := o.placed.slot u+b.val) (by omega) (by rcases root with h|h <;> omega)
      (by rcases control with h|h <;> omega)
    exact eqn.trans (delivered u member b used)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables
section
/-! # The terminal OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site table for the native history-operand lookup

A single batched read decodes the terminal raw owner pins. The same decoded bus
feeds a segmented box-prefix scan whose per-OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site widths come from the public box
schedule. One address-view frame provides the bit starts and remains available
in full to the other consumers of terminal geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)


variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

include F in
omit [Fintype σ] in
theorem cellRoom : C ≤ 2^k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F.cells F.cells.injective

def decoded (v : ℕ) : ℕ := ∑ c : Fin C, if (F.cells c).val=v then c.val else 0

omit [Fintype σ] in
private theorem decoded_at (c : Fin C) : decoded F (F.cells c).val = c.val := by
  classical
  simp [decoded,Fin.val_inj,F.cells.injective.eq_iff]

omit [Fintype σ] in
theorem decoded_small (cpos : 0<C) (v : ℕ) : decoded F v < C := by
  by_cases valid : ∃ c, (F.cells c).val=v
  · obtain ⟨c,rfl⟩ := valid
    exact (decoded_at F c) ▸ c.isLt
  · have miss (c : Fin C) : (F.cells c).val≠v := fun h => valid ⟨c,h⟩
    simpa [decoded,miss] using cpos

/-- Finite cell of every raw padded OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site key. Missing cell codes decode to zero. -/
def cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) : Fin C :=
  ⟨decoded F (value (x ∘ F.owner i)),decoded_small F cpos _⟩

/-- Decode all OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site rows by querying the public cell-code directory once. -/
noncomputable def owners : Frame σ (Fin a × Fin k) :=
  queries (layout (Fin C) (Fin a)) (fun c => fixed (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j))

private theorem owner_value (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (owners F).eval x (i,j)) = (cell F cpos x i).val := by
  have fits (v : ℕ) : decoded F v < 2^k := (decoded_small F cpos v).trans_le (cellRoom F)
  simpa only [owners,cell,decoded,wordValue,fixed,StatementCircuit.Expr.eval,value_encode,Fin.val_castLE,Function.comp_def]
    using queries_value (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
      (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) x
      (by intro v; simpa only [decoded,fixed_value,Fin.val_castLE] using fits v) i

private theorem owners_size : (owners F).size ≤ lookupCost C a k k := by
  have h := queries_size (layout (Fin C) (Fin a)) (fun c => fixed (σ := σ) (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j)) 1 le_rfl
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [owners,lookupCost,Fintype.card_fin,Nat.mul_one] using h

noncomputable def counts (boxes : Fin a → List (Source.Box Orig)) :
    Frame (Fin a × Fin k) (BankBoxOrdinal.Input a k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (ij.1,j))
    (fixed (Fin.ofNat (2^w) (boxes ij.1).length))

private theorem counts_size (boxes : Fin a → List (Source.Box Orig)) :
    (counts (k := k) (w := w) boxes).size ≤ a*(k+w) := by
  unfold counts
  apply (Frame.step_size_le _ _ 1 (fun ⟨i,j⟩ => by cases j <;> exact le_rfl)).trans
  simp [BankBoxOrdinal.Input]

noncomputable def boxBank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ ((Fin a × Fin k) ⊕ (Fin a × Fin w)) :=
  (((BankBoxOrdinal.frame a k w).subst (counts boxes)).withInput).subst (owners F)

/-- Shared output bank for physical addresses, decoded owner keys and box ordinals. -/
abbrev Outputs (a m n C k w : ℕ) :=
  (CellAddressViews.View a m n C × Fin w) ⊕ ((Fin a × Fin k) ⊕ (Fin a × Fin w))

/-- Evaluate the actual address-view frame and the box-prefix frame from the same
terminal input. The address, port, and region views survive for downstream users. -/
noncomputable def bank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ (Outputs a m n C k w) := parallelFrame (CellAddressViews.frame F) (boxBank F boxes)

/-- Physical pin selection used as the table field of the history's native access. -/
def pin (i : Fin a) : Column k w → Outputs a m n C k w
  | .inl j => .inr (.inl (i,j))
  | .inr (false,j) => .inl (.inr (.inl i),j)
  | .inr (true,j) => .inr (.inr (i,j))

/-- Install the table-pin selection on the joint raw-plus-terminal frame used by
the native lookup. The immutable history, binding, scalar, and validity pins
are retained from the same upstream computation. -/
def access {R B U V E : Type} {h t : ℕ} (historical : Pins R B h → σ) (binding : Pins U V t → σ)
    (field : E × Fin w → σ) (valid zero : σ) :
    Access R B U V E (σ ⊕ Outputs a m n C k w) a h t k w where
  history z := .inl (historical z)
  binding z := .inl (binding z)
  table i z := .inr (pin i z)
  field z := .inl (field z)
  valid := .inl valid
  zero := .inl zero

variable (boxes : Fin a → List (Source.Box Orig))

/-- Reading the owner column identifies the actual real cell on every padded OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site ID. -/
theorem bank_cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inl j))) = (cell F cpos x i).val := by
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inl]
    using owner_value F cpos x i

/-- Actual bit-start operand of any table row, including the zero-width padded rows. -/
noncomputable def bitStart (x : σ → Bool) (i : Fin a) :=
  value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl i),j))

/-- The bit-start pin reads the terminal physical address scan at its stable OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site ID. -/
theorem bank_bits (x : σ → Bool) (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (false,j)))) = bitStart F x i := by
  simp only [bank,pin,parallelFrame_eval_inl,bitStart]

/-- The merged box prefix of the actual static one-copy tables at the decoded cell keys. -/
def boxStart (cpos : 0<C) (x : σ → Bool) (i : Fin a) :=
  BankBoxOrdinal.base (fun j => (cell F cpos x j).val) (fun j => (boxes j).length) i

private theorem counts_values (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w) :
    let z := (counts (w := w) boxes).eval ((owners F).eval x)
    (∀ i, BankBoxOrdinal.ownerWord z i = (cell F cpos x i).val) ∧
      ∀ i, BankBoxOrdinal.countWord (w := w) z i = (boxes i).length := by
  intro z
  constructor
  · intro i
    simpa only [z,counts,BankBoxOrdinal.ownerWord,Frame.step_eval,Sum.elim_inl,StatementCircuit.Expr.eval,
      Frame.initial_eval,id_eq] using owner_value F cpos x i
  · intro i
    have small := Finset.single_le_sum (s := Finset.univ)
      (f := fun u : Fin a => if (cell F cpos x u).val=(cell F cpos x i).val then (boxes u).length else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have fits := room (cell F cpos x i).val
    rw [BankBoxOrdinal.table_length] at fits
    have len : (boxes i).length < 2^w := (by simpa only [ite_true] using small : (boxes i).length ≤ _).trans_lt fits
    simp only [z,counts,BankBoxOrdinal.countWord,Frame.step_eval,Sum.elim_inr,fixed,StatementCircuit.Expr.eval,
      value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt len]

/-- The physical box-prefix scan gives every padded OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site its true merged base,
using the raw owner inputs and the once-serialized box counts. -/
theorem bank_boxes (cpos : 0<C) (x : σ → Bool)
    (room : ∀ c, (BankBoxOrdinal.table (fun j => (cell F cpos x j).val) boxes c).length < 2^w)
    (i : Fin a) :
    value (fun j => (bank F boxes).eval x (pin i (.inr (true,j)))) = boxStart F boxes cpos x i := by
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have sums (c : ℕ) : (∑ u, if BankBoxOrdinal.ownerWord z u = c then BankBoxOrdinal.countWord z u else 0) < 2^w := by
    simpa only [z,ho,hc,BankBoxOrdinal.table_length] using room c
  have pre := BankBoxOrdinal.frame_value z sums i
  simpa only [bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,
    z,funext ho,funext hc,boxStart] using pre

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

omit [Fintype P] [Fintype σ] in
/-- On live sites, the raw physical representation identifies the decoded owner. -/
theorem cell_live (cpos : 0<C)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (v : N.Site) : cell F cpos x (siteID v) = actual v := by
  apply Fin.ext
  change decoded F (value (x ∘ F.owner (siteID v))) = _
  rw [physical.owner,decoded_at]

/-- The final typed private-bank address at a live OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site, expressed using the
natural cell names of the history initializer. -/
theorem bitStart_live
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (v : N.Site) : bitStart F x (siteID v) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ := by
  exact (CellAddressViews.site_value N actual _ siteID edgeID portID F physical fit v).trans
    (OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site N actual (actual v) siteID state ⟨v,rfl⟩).symm

omit [Fintype P] [Fintype σ] in
/-- For any resolved OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site table (in particular the original-box roster), the
computed merged prefix equals the one used by the genuine network's final cell. -/
theorem boxStart_live (cpos : 0<C) (x : σ → Bool) (fs : Orig → List CellSparse.Factor)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (v : N.Site) :
    boxStart F boxes cpos x (siteID v) = FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  have len (i : Fin a) := congrArg List.length (resolved i)
  simp only [List.length_map] at len
  simp only [boxStart,FinalCell.firstBox,funext len]

/-- The three columns of the real terminal OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site table on a represented physical
branch. Box room is measured in the true occupied network-OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site roster. -/
theorem bank_live (cpos : 0<C) (fs : Orig → List CellSparse.Factor)
    (physical : CellAddressPhysical.Represents N actual (fun v => (state v).size) siteID edgeID portID F x)
    (resolved : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (fit : ∀ c, guessedSize N actual c+siteSize N actual c (fun v => (state v).size)+suppliedSize N actual c < 2^w)
    (boxFit : ∀ c, (BankBoxOrdinal.table (fun i => (cell F cpos x i).val)
      (FinalCell.slots siteID (fun v => (state v).boxes)) c).length < 2^w) (v : N.Site) :
    let read := (bank F boxes).eval x
    value (fun j => read (pin (siteID v) (.inl j))) = (actual v).val ∧
    value (fun j => read (pin (siteID v) (.inr (false,j)))) =
      siteBase N (fun z => (actual z).val) (actual v).val siteID (fun z => (state z).size) ⟨v,rfl⟩ ∧
    value (fun j => read (pin (siteID v) (.inr (true,j)))) =
      FinalCell.firstBox siteID (fun j => (cell F cpos x j).val) state v := by
  intro read
  refine ⟨(bank_cell F boxes cpos x _).trans (congrArg Fin.val (cell_live F N actual siteID edgeID portID state cpos physical v)),
    (bank_bits F boxes x _).trans (bitStart_live F N actual siteID edgeID portID state physical fit v),?_⟩
  let z := (counts (w := w) boxes).eval ((owners F).eval x)
  have len (i : Fin a) : (boxes i).length = (FinalCell.slots siteID (fun v => (state v).boxes) i).length := by
    simpa only [List.length_map] using congrArg List.length (resolved i)
  have room (c : ℕ) : (BankBoxOrdinal.table (fun i => (cell F cpos x i).val) boxes c).length < 2^w := by
    simpa only [BankBoxOrdinal.table_length,len] using boxFit c
  obtain ⟨ho,hc⟩ := counts_values F boxes cpos x room
  have scan := FinalCell.firstBox_frame siteID (fun i => (cell F cpos x i).val) state z ho
    (fun i => (hc i).trans (len i)) boxFit v
  simpa only [read,bank,pin,parallelFrame_eval_inr,boxBank,Frame.subst_eval,Frame.withInput_eval_inr,z] using scan

/-- Gate count of the full physical table and its retained address views is
linear in the sewn OAI.Computability.BorderVNP.Packing.Inherited.FinalTies.site, edge, port, and cell rows times a cubic width factor. -/
theorem bank_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (bank F boxes).size ≤ 5500*R*(W+1)^3 := by
  have view := LayerRows.cellView_cubic F rows widths
  have addRows : C+a+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have sourceRows : a+1 ≤ R := by omega
  have wb := (Nat.clog_mono_right 2 (by omega : a ≤ R)).trans widths.2.2.2
  have wl := (Nat.clog_mono_right 2 (by omega : C+a ≤ R)).trans widths.2.2.2
  have own := (owners_size F).trans (lookupCost_cubic C a k k W wl widths.2.1 widths.2.1)
  have ownCap := own.trans (Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 1000 addRows))
  have per : BankBoxOrdinal.laneCost (Nat.clog 2 a) k w ≤ 500*(W+1)^3 := by
    unfold BankBoxOrdinal.laneCost
    calc
      _ ≤ ((W+W)+1+W)+W^2*(24*((W+W)+1+W)+1)+W*(60*W+40*W+63)+W^2*(24*(W+W)+1) := by
        obtain ⟨_,hk,hw,_⟩ := widths; gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have boxCap := (BankBoxOrdinal.frame_size a k w).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 sourceRows) per) 2)
  have kw : k+w ≤ 2*(W+1)^3 := by
    obtain ⟨_,hk,hw,_⟩ := widths
    nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3)]
  have cb := (counts_size (k := k) (w := w) boxes).trans (Nat.mul_le_mul (by omega : a≤R) kw)
  have unit : 1 ≤ R*((W+1)^3) := Nat.mul_le_mul (by omega : 1 ≤ R) (Nat.one_le_pow 3 (W+1) (by omega))
  simp only [bank,parallelFrame_size,boxBank,Frame.subst_size,Frame.withInput_size]
  rw [show 2*R*(500*(W+1)^3) = 1000*(R*((W+1)^3)) by ring] at boxCap
  rw [show R*(2*(W+1)^3) = 2*(R*((W+1)^3)) by ring] at cb
  simp only [Nat.mul_assoc] at view ownCap ⊢
  omega

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueTerminal
section
/-! # Reading original description addresses from the shared terminal table

The retained raw site-owner pins identify the receiving cell. The marker pins in
the shared terminal address view supply the actual cell sizes. Neither field
requires a RAM read of the completed private placement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

def wire (entry : Fin J → Fin a) : Input J C k w → σ ⊕ TerminalTable.Outputs a m n C k w
  | .inl (i,j) => .inl (F.owner (entry i) j)
  | .inr (c,b,j) => .inr (.inl (.inr (.inr (if b then 2 else 1,c)),j))

/-- Pointer producer on the joint input and terminal geometry pins. A caller can
attach it to a shared terminal frame while retaining that frame's other outputs. -/
noncomputable def fromBank (entry : Fin J → Fin a) (arena stride gap desc : ℕ) :
    Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (Fin J × Fin w) :=
  (frame F.cells (fun c => arena+stride*c.val+gap) desc).subst (Frame.initial (wire F entry))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include physical fit in
/-- Each genuine original key returns its absolute supplied-bank address at the
real retained terminal host, in the native private-placement row order. -/
theorem fromBank_live (boxes : Fin a → List (Source.Box Orig)) (entry : Fin J → Fin a) (host : Fin J → N.Site)
    (sites : ∀ i, entry i=siteID (host i)) (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)
    (arena stride gap desc : ℕ) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin J)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    value (fun j => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,j)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  let y := (Frame.initial (wire F entry)).eval ((TerminalTable.bank F boxes).withInput.eval x)
  have actual (j : Fin J) : value (fun b => y (.inl (j,b))) = (F.cells (cell (host j))).val := by
    simpa only [y,Frame.initial_eval,wire,Frame.withInput_eval_inl,sites,Function.comp_def] using physical.owner (host j)
  have width (c : Fin C) : extent y c = suppliedSize N cell c := by
    have supply := (SuppliedOffsets.size_value F x c).symm.trans
      (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F physical fit c)
    simpa only [extent,y,Frame.initial_eval,wire,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false,
      Frame.withInput_eval_inr,TerminalTable.bank,parallelFrame_eval_inl] using supply
  let base := fun c : Fin C => arena+stride*c.val+gap
  have within : base (cell (host i))+extent y (cell (host i))+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w := by rw [width]; dsimp [base]; omega
  have out := value_at F.cells base desc y (cell ∘ host) old owners actual hd room i within
  simp only [Function.comp_apply,base,width] at out
  rw [show arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap =
    arena+stride*(cell (host i)).val+gap+suppliedSize N cell (cell (host i)) by omega]
  simpa only [fromBank,Frame.subst_eval,y] using out

/-- Attaching the terminal pin selection costs no gates beyond the pointer frame. -/
theorem fromBank_cubic (entry : Fin J → Fin a) (arena stride gap desc R W : ℕ) (rows : C+J+1 ≤ R)
    (widths : k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (fromBank F entry arena stride gap desc).size ≤ 2500*R*(W+1)^3 := by
  simpa only [fromBank,Frame.subst_size,Frame.initial_size,zero_add] using
    frame_cubic (J:=J) (w:=w) F.cells (fun c => arena+stride*c.val+gap) desc R W rows widths

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometryOpaqueRuntime
section
/-! # Equality of the public opaque-address circuit and the native placement read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing CellAddressCircuit CellAddresses CellSparse.Packet RoutingISA
open ParseBatchSort VPVNP.VerifierNetwork

theorem count_room (l : PrivatePlacement.Layout) {w : ℕ} {before : ℕ → ℕ} (h : l.Fits w before)
    (n : ℕ) (hn : n≤l.entries) (c : ℕ) : PrivatePlacement.prefixCounts (l.owner before) l.desc n c < 2^w := by
  induction n with
  | zero => simp [PrivatePlacement.prefixCounts]
  | succ n ih =>
    by_cases key : l.owner before n=c
    · have value := (h.values n hn).2
      rw [key] at value
      simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] using value
    · simpa only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_false,Nat.add_zero] using ih (by omega)

variable {D J a m n C d k w A : ℕ} {P σ Orig : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (F : Fields a m n C d k w σ) (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (entry : Fin J → Fin a) (host : Fin J → N.Site) (sites : ∀ i, entry i=siteID (host i))
variable (live : Fin A → P) (head origin arena stride gap desc : ℕ) (before placed mem : ℕ → ℕ)
local notation "place" => RoutingOutputs.privateLayout head origin m C J desc gap

include physical code fit sites in
/-- The Boolean slot column returns exactly the received absolute pointer in the
native frame. The placement run supplies all segmented count and description
width bounds, including for empty cells. -/
theorem fromBank_runtime (boxes : Fin a → List (Source.Box Orig))
    (geo : RoutingOutputs.Image F (siteID ∘ host) (portID ∘ live) x origin before)
    (placedImage : (place).Image before J placed) (placedFit : (place).Fits w before)
    (j : Fin J) (ptr : mem (head+64)=(place).raw)
    (row : Directory.ISA.placement mem (place).raw j=Directory.ISA.placement placed (place).raw j)
    (receive : mem (mem (head+72)+2*(cell (host j)).val+1)=arena+stride*(cell (host j)).val)
    (address : opaqueFrameSlot mem head j < 2^w) :
    value (fun b => (fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (j,b)) =
      opaqueFrameSlot mem head j := by
  have src := geo.placed N cell aux siteID edgeID portID F physical code fit host live origin before
  have own (i : Fin J) : (place).owner before i.val=(cell (host i)).val := by
    simpa only [RoutingOutputs.privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm i.val 2]
      using congrArg Prod.fst (src.1 i)
  have totals (c : Fin C) : (∑ i : Fin J, if cell (host i)=c then desc else 0) < 2^w := by
    have bound := count_room place placedFit J le_rfl c.val
    simp only [PrivatePlacement.prefixCounts,← Fin.sum_univ_eq_sum_range] at bound
    simpa only [own,Fin.val_inj,show (place).desc=desc from rfl] using bound
  have width := (placedFit.values j.val j.isLt).2
  have hd : desc < 2^w := (Nat.le_add_left _ _).trans_lt width
  have actual := geo.opaqueFrameSlot N cell aux siteID edgeID portID F physical code fit host live head origin desc gap
    before placed mem placedImage placedFit (fun c => arena+stride*c.val) j ptr row receive
  rw [actual] at address ⊢
  exact fromBank_live F N cell aux siteID edgeID portID physical fit boxes entry host sites ((place).owner before)
    own arena stride gap desc hd totals j address

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.CellPacketGeometrySignedFields
section
/-! # Physical private sizes, signed count addresses, and original one-copy source pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]
variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
variable (arena stride gap desc g digits : ℕ)

noncomputable def view : Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (CellAddressViews.View a m n C × Fin w) :=
  Frame.initial (Sum.inr ∘ Sum.inl)

/-- Both real report fields and source addresses read a single terminal
address bank. The finite-field variant can transpose the two report indices. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (Spare.fields view (OpaqueSlots.fromBank F entry arena stride gap desc)).subst (TerminalTable.bank F boxes).withInput

/-- The pointer column alone, useful for comparison with the actual returned
original site metadata. -/
noncomputable def pointers : Frame σ (Fin entries × Fin w) :=
  (OpaqueSlots.fromBank F entry arena stride gap desc).subst (TerminalTable.bank F boxes).withInput

/-- Sharing the terminal view preserves the real report generator and all
received-base pointer values, bit for bit. -/
theorem frame_eval (x : σ → Bool) :
    (frame F boxes entry arena stride gap desc g digits).eval x =
      (Spare.fields (g := g) (digits := digits) (CellAddressViews.frame F)
        (pointers F boxes entry arena stride gap desc)).eval x := by
  have views : (view (σ := σ) (k := k)).eval ((TerminalTable.bank F boxes).withInput.eval x) =
      (CellAddressViews.frame F).eval x := by
    funext p; simp [view,TerminalTable.bank]
  funext p
  rcases p with ⟨(_|f)|j,b⟩
  · simp [frame,Spare.fields_eval]
  · simp only [frame,Frame.subst_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some,FinalReports.frame,Frame.step_eval,views]
  · simp [frame,Spare.fields_eval,pointers]

/-- Sparse public gate cost, charging the terminal address bank once. -/
theorem frame_size :
    (frame F boxes entry arena stride gap desc g digits).size ≤ (TerminalTable.bank F boxes).size +
      (C+C*g*digits)*w*(100*(w+1)) + (OpaqueSlots.fromBank F entry arena stride gap desc).size+2 := by
  have h := Spare.fields_size (g := g) (digits := digits) (view (σ := σ) (k := k)) (OpaqueSlots.fromBank F entry arena stride gap desc)
  simp only [view,Frame.initial_size,zero_add] at h
  simp only [frame,Frame.subst_size,Frame.withInput_size,view]
  omega

theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C≤R)
    (originals : C+entries+1≤R) (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*g*digits)*w*(100*(w+1))+2 := by
  have core := frame_size F boxes entry arena stride gap desc g digits
  have one := TerminalTable.bank_cubic F boxes R W rows widths
  have two := OpaqueSlots.fromBank_cubic F entry arena stride gap desc R W originals widths.2
  simp only [Nat.mul_assoc] at one two core ⊢
  omega

/-- The actual original site pointer stored at the packet's public operand pin. -/
theorem pointer_bits (x : σ → Bool) (i : Fin entries) (b : Fin w) :
    (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b) =
      (OpaqueSlots.fromBank F entry arena stride gap desc).eval ((TerminalTable.bank F boxes).withInput.eval x) (i,b) := by
  simp [frame,Spare.fields_eval]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (state : N.Site → Site) (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
variable (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
variable (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

include physical sizeFit in
/-- The public descriptor's payload pointer is the true supplied-bank address
of its retained original, including the address-only gap and earlier originals. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc<2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0)<2^w)
    (i : Fin entries)
    (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val<2^w) :
    value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (.inr i,b)) =
      arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
        RoutingISA.PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simp only [pointer_bits]
  exact OpaqueSlots.fromBank_live F N cell (fun v => (state v).size) sid edges ports physical sizeFit boxes
    entry host hosts old owners arena stride gap desc hd room i limit

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteEvaluatorGeometryFields
section
/-! # Actual bit-major field report pins and opaque original-site pointers

The shared terminal frame computes the private and supplied extents and all
opaque source pointers. Transposing the two count-address pins makes digit
the outer physical loop, while the report directory still groups bits by
field value. The skipped owner has zero private wires and no reports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.FiniteFields

open Crossing Packing Packing.Inherited FrozenTape CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork FinalReports FiniteEvaluator

open RoutingISA
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

variable {a m n C k w d entries : ℕ} {σ O : Type} [Fintype σ]

/-- Input pin of a scalar address in the shared digit-major address frame. -/
def transpose {g digits : ℕ} : Spare.Field C g digits (Fin entries) → Spare.Field C digits g (Fin entries)
  | .inl none => .inl none
  | .inl (some (.inl c)) => .inl (some (.inl c))
  | .inl (some (.inr (c,v,j))) => .inl (some (.inr (c,j,v)))
  | .inr i => .inr i

/-- The immutable private-wire pin of a physical owner, or the hole's literal zero. -/
abbrev priv (g digits : ℕ) : Fin (C+1) → Spare.Field C g digits (Fin entries) := Spare.priv

/-- One vector of little-endian count addresses per actual scalar ID; the hole has none. -/
abbrev rep (g digits : ℕ) : Fin (C+1) → List (List (Spare.Field C g digits (Fin entries))) := Spare.reports

/-- Native absolute pointer for the one-copy opaque description. -/
def pointerField (g digits : ℕ) (i : Fin entries) : Spare.Field C g digits (Fin entries) := .inr i

variable (F : Fields a m n C d k w σ) (boxes : Fin a → List (Source.Box O)) (entry : Fin entries → Fin a)
    (arena stride gap desc g digits : ℕ)

/-- The fully shared finite word frame, computing opaque pointers and
bit-major count addresses from the actual terminal geometry bank. -/
noncomputable def frame : Frame σ (Spare.Field C g digits (Fin entries) × Fin w) :=
  (SignedFields.frame F boxes entry arena stride gap desc digits g).select (fun p => (transpose p.1,p.2))

/-- The transposed bit selection costs no additional gates. -/
theorem frame_cubic (R W : ℕ) (rows : 1+CellAddressCircuit.count a m n C ≤ R) (originals : C+entries+1 ≤ R)
    (widths : d≤W ∧ k≤W ∧ w≤W ∧ Nat.clog 2 R≤W) :
    (frame F boxes entry arena stride gap desc g digits).size ≤
      8000*R*(W+1)^3+(C+C*digits*g)*w*(100*(w+1))+2 :=
  SignedFields.frame_cubic F boxes entry arena stride gap desc digits g R W rows originals widths

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (state : N.Site → Site)
    (sid : N.Site ↪ Fin a) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    {x : σ → Bool} (physical : Represents N cell (fun v => (state v).size) sid edges ports F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)

/-- Numeric operand value decoded from the physically emitted word. -/
noncomputable def operand (p : Spare.Field C g digits (Fin entries)) :=
  value (fun b => (frame F boxes entry arena stride gap desc g digits).eval x (p,b))
local notation3 "args" => operand F boxes entry arena stride gap desc g digits (x:=x)
local notation3 "privateN" c => guessedSize N cell c+siteSize N cell c (fun v => (state v).size)
local notation3 "baseN" c => (privateN c)+suppliedSize N cell c

include physical sizeFit in
/-- The true private wire count from the terminal marker column. -/
theorem private_read (c : Fin C) : args ((priv g digits) c.castSucc)=privateN c := by
  simpa only [operand,priv,Spare.priv,Fin.lastCases_castSucc,frame,Frame.select_eval,transpose,SignedFields.frame_eval,
    Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.private_value (g:=digits) (digits:=g) N cell _ sid edges ports F physical sizeFit c

include physical sizeFit in
/-- The emitted count bit for scalar v at binary place j lives at true
private size plus supplied size plus j times the alphabet size plus v. -/
theorem address_read (c : Fin C) (v : Fin g) (j : Fin digits)
    (room : (baseN c)+j.val*g+v.val < 2^w) :
    args (.inl (some (.inr (c,v,j))))=(baseN c)+j.val*g+v.val := by
  simpa only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_some] using
    FinalReports.address_value N cell _ sid edges ports F physical sizeFit c j v room

include physical sizeFit in
/-- Every one-copy source pointer is the actual private-placement address
in its retained host's receiving arena. -/
theorem pointer_read (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sid (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val) (hd : desc < 2^w)
    (room : ∀ c : Fin C, (∑ i : Fin entries, if cell (host i)=c then desc else 0) < 2^w)
    (i : Fin entries) (limit : arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val < 2^w) :
    args (pointerField g digits i)=arena+stride*(cell (host i)).val+suppliedSize N cell (cell (host i))+gap+
      PrivatePlacement.prefixCounts old desc i.val (cell (host i)).val := by
  simpa only [operand,frame,Frame.select_eval,pointerField,transpose] using
    SignedFields.pointer_read F boxes entry arena stride gap desc digits g N cell state sid edges ports x physical sizeFit
      host hosts old owners hd room i limit

variable {cap h t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (sx : Pins R B h → Bool) (ly : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => History.directory S L boxes sh lh (priv g digits) (rep g digits) args sx ly cells off box

private theorem countPins_major {g digits : ℕ} (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C)
    (base : ℕ) (atBit : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    (countPins (g:=g) (digits:=digits) c).map (List.map fun p => get (.inl (some p)))=Reports.fields base g digits := by
  simp only [countPins,Reports.fields,List.map_ofFn,Function.comp_def]
  apply congrArg List.ofFn
  funext v
  apply congrArg List.ofFn
  funext j
  have h := atBit v j
  simpa [Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem address_fit {base digits g bound : ℕ} (room : base+digits*g ≤ bound) (j : Fin digits) (v : Fin g) :
    base+j.val*g+v.val < bound := by
  have before := Nat.mul_le_mul_right g (show j.val+1 ≤ digits from j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at before
  have pos := v.isLt
  omega

private theorem directory_from_fields (get : Spare.Field C g digits (Fin entries) → ℕ) (c : Fin C) (work base : ℕ)
    (privateWord : get ((priv g digits) c.castSucc)=work)
    (bits : ∀ (v : Fin g) (j : Fin digits), get (.inl (some (.inr (c,v,j))))=base+j.val*g+v.val) :
    let D := History.directory S L boxes sh lh (priv g digits) (rep g digits) get sx ly cells off box
    D.privateWires c.castSucc=work ∧ D.reports c.castSucc=Reports.fields base g digits := by
  intro D
  have given := Spare.directory_real (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes sh lh sx ly cells off box get c
  simp only [priv,Spare.priv,Fin.lastCases_castSucc] at privateWord
  exact ⟨given.1.trans privateWord,given.2.trans (countPins_major get c base bits)⟩

include physical sizeFit in
/-- Private width and bit-major report words in the real physical cell entry. -/
theorem directory_real (c : Fin C) (room : (baseN c)+digits*g ≤ 2^w) :
    (G₀).privateWires c.castSucc= (privateN c) ∧ (G₀).reports c.castSucc=Reports.fields (baseN c) g digits := by
  exact directory_from_fields boxes g digits S L sh lh sx ly cells off box args c (privateN c) (baseN c)
    (private_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c)
    (fun v j => address_read F boxes entry arena stride gap desc g digits N cell state sid edges ports physical sizeFit c v j
      (address_fit room j v))

/-- Native directory fields of the inactive sentinel. -/
theorem directory_hole :
    (G₀).privateWires (Fin.last C)=0 ∧ (G₀).reports (Fin.last C)=[] := by
  obtain ⟨size,empty⟩ := Spare.directory_spare S L boxes sh lh sx ly cells off box args
  refine ⟨size.trans ?_,empty⟩
  simp only [operand,frame,Frame.select_eval,transpose,SignedFields.frame_eval,Spare.fields_eval,Sum.elim_inl,Option.elim_none,OAI.Computability.BorderVNP.Packing.Word.zero_value]

/-- The exact sparse source volume, charging the opaque slot words, the
real cells' count addresses and one empty directory entry. -/
theorem sourceVolume_eq :
    History.sourceVolume S L boxes (rep (C:=C) (entries:=entries) g digits)=
      1+a+C+S.rows.length+History.tagWords S+L.rows.length+History.tagWords L+
      (C+C*g*digits+1+entries)+(∑ i, (boxes i).length)+(∑ i, (SiteWords.boxWords (boxes i)).length)+
      (C*(1+g*(1+digits))+1) := by
  simpa only [rep,Fintype.card_fin] using
    (Spare.sourceVolume_eq (C:=C) (g:=g) (digits:=digits) (E:=Fin entries) S L boxes)

end CellPacketGeometry.History.Native.FiniteFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedOpaquePointerRange
section
/-! # The stored original-description pointer and its two protected native source regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open scoped Classical

/-- The occupied prefix ending at this real original lies in the complete
description allocation of its own receiving cell. -/
theorem prefixCounts_entry {C J : ℕ} (actual : Fin J → Fin C) (old : ℕ → ℕ)
    (owners : ∀ i, old i.val=(actual i).val) (desc : ℕ) (i : Fin J) :
    prefixCounts old desc i.val (actual i).val + desc ≤
      ∑ j : Fin J, if actual j=actual i then desc else 0 := by
  let x := fun j => if old j=(actual i).val then desc else 0
  have finish : prefixCounts old desc i.val (actual i).val + desc = ∑ j ∈ Finset.range (i.val+1), x j := by
    rw [Finset.sum_range_succ]
    simp only [prefixCounts,x,owners i,ite_true]
  have whole : (∑ j ∈ Finset.range J, x j) = ∑ j : Fin J, if actual j=actual i then desc else 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [x,owners j,Fin.val_inj]
  rw [finish,←whole]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono i.isLt) (fun _ _ _ => Nat.zero_le _)

end RoutingISA.PrivatePlacement

namespace CellPacketGeometry.History.Native.SignedFields

open Crossing Packing Packing.Inherited CellSparse Packet CellAddresses CellAddressPhysical
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {σ Orig Port : Type} [Fintype σ] [Fintype Port]
    {s m n d k w entries D : ℕ} {bits : Port → ℕ} (a : SignedTaskArena.Layout)
    (F : Fields s m n a.cube.cells d k w σ) (boxes : Fin s → List (Source.Box Orig)) (entry : Fin entries → Fin s)
    (N : Network D Port bits) (cell : N.Site → Fin a.cube.cells) (state : N.Site → Site)
    (sites : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : Port ↪ Fin n)
    (x : σ → Bool) (physical : Represents N cell (fun v => (state v).size) sites edge port F x)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^w)
    (host : Fin entries → N.Site) (hosts : ∀ i, entry i=sites (host i))
    (old : ℕ → ℕ) (owners : ∀ i, old i.val=(cell (host i)).val)

include physical sizeFit hosts owners in
/-- The genuine original-description address lies beyond the actual supplied
region and every bit of a returning report's reserved tail, while the whole
allocated description stays inside this same physical cell stride. -/
theorem pointer_report_gap (gap desc gadgets digits : ℕ)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    let c := cell (host i)
    let bank := a.cube.cellBank+a.cube.cellStride*c.val
    (∀ tail ≤ gap, bank+suppliedSize N cell c+tail ≤ slot) ∧ slot+desc ≤ bank+a.cube.cellStride ∧
      slot=bank+suppliedSize N cell c+gap+PrivatePlacement.prefixCounts old desc i.val c.val := by
  intro slot c bank
  let who := fun j : Fin entries => cell (host j)
  let head := a.cube.cellBank+a.cube.cellStride*c.val+suppliedSize N cell c+gap
  let prior := PrivatePlacement.prefixCounts old desc i.val c.val
  have bnd : prior+desc ≤ ∑ j, if who j=c then desc else 0 := PrivatePlacement.prefixCounts_entry who old owners desc i
  have cap := capacity c
  change suppliedSize N cell c+gap+(∑ j, if who j=c then desc else 0) ≤ a.cube.cellStride at cap
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have ending : head+prior+desc ≤ a.cube.stop := by
    change _ ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    dsimp only [head]
    omega
  have byCell (b : Fin a.cube.cells) : (∑ j, if cell (host j)=b then desc else 0) < 2^w := by
    have h := capacity b
    have stride := (Nat.le_mul_of_pos_left a.cube.cellStride (Nat.zero_lt_of_lt c.isLt)).trans
      (Nat.le_add_left (a.cube.cells*a.cube.cellStride) a.cube.cellBank)
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride < _ at wordFit
    omega
  have limit : head+prior < 2^w := ((Nat.le_add_right _ desc).trans ending).trans_lt wordFit
  have eqn : slot = head+prior := pointer_read F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits
    N cell state sites edge port x physical sizeFit host hosts old owners (by omega) byCell i limit
  rw [eqn]
  refine ⟨fun tail le => ?_,?_,rfl⟩
  · change bank+suppliedSize N cell c+tail ≤ bank+suppliedSize N cell c+gap+prior
    omega
  · change bank+suppliedSize N cell c+gap+prior+desc ≤ bank+a.cube.cellStride
    omega

include physical sizeFit hosts owners in
/-- The actual frozen scalar-field producer places every opaque pointer and
its whole allocated description before the sparse external writer. Its source
range is disjoint from the marker and new merged-count control words. Only
the descriptions owned by each cell enter its stride inequality. -/
theorem pointer_bank (frameBase ctl gap desc gadgets digits : ℕ) (safe : a.SparsePlacement frameBase ctl)
    (wordFit : a.cube.stop < 2^w)
    (capacity : ∀ c, suppliedSize N cell c + gap +
      (∑ j : Fin entries, if cell (host j)=c then desc else 0) ≤ a.cube.cellStride)
    (i : Fin entries) :
    let slot := value (fun j => (frame F boxes entry a.cube.cellBank a.cube.cellStride gap desc gadgets digits).eval x (.inr i,j))
    a.cube.cellBank ≤ slot ∧ slot+desc ≤ a.fragments.external ∧
      ∀ addr ≥ slot, addr ≠ frameBase+90 ∧ addr ≠ ctl+29 := by
  intro slot
  let c := cell (host i)
  let bank := a.cube.cellBank+a.cube.cellStride*c.val
  have inside := pointer_report_gap a F boxes entry N cell state sites edge port x physical sizeFit host hosts old owners
    gap desc gadgets digits wordFit capacity i
  have last := Nat.mul_le_mul_right a.cube.cellStride c.isLt
  rw [Nat.succ_mul,Nat.mul_comm c.val a.cube.cellStride] at last
  have bankEnd : bank+a.cube.cellStride ≤ a.cube.stop := by
    change a.cube.cellBank+a.cube.cellStride*c.val+a.cube.cellStride ≤ a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have ending : slot+desc ≤ a.cube.stop := inside.2.1.trans bankEnd
  have st := (a.sparse_order safe.cells).2.1
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have low : a.cube.cellBank ≤ slot := by
    have keep := inside.1 0 (Nat.zero_le gap)
    change bank+suppliedSize N cell c+0 ≤ slot at keep
    dsimp only [bank] at keep
    omega
  exact ⟨low,ending.trans (st.trans external),fun addr below => by
    have before := safe.beforeControl
    have after := safe.beforeBank
    omega⟩

end CellPacketGeometry.History.Native.SignedFields

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.FiniteCandidateOriginalBitDelivery
section
/-! # Charging each finite private box bit to its occupied physical delivery row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Packing

/-- The candidate's actual received operand numbers and widths locate every
positive-length published source row, in the order used by its finite field plan. -/
noncomputable def rowLocations {D C e p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin p)
    (dir : Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds) :
    let list := rows N cell edgeID portID dir original live gap
    Directory.RowLocations list Fin.val (receiver N cell edgeID portID dir original live gap bounds)
      (fun i : Fin list.length => list[i.val].width) :=
  ⟨Function.Embedding.refl _,receiver_val N cell edgeID portID dir original live gap bounds,fun _ => rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace CellPacketGeometry.History.Native.Terminal

open Crossing Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.RoutingOutputs
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History
open _root_.OAI.Computability.BorderVNP.Cube.TeamRowClock RoutingISA.CellPacket
open VPVNP.BurstRAM RoutingISA
open scoped Classical

variable {a C D n e depth k w cap d t : ℕ} {P σ R B U V E : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin e) (portID : P ↪ Fin n) (state : N.Site → Site)
    (F : CellAddressCircuit.Fields a e n C depth k w σ) (z : σ → Bool) (cp : 0<C)
    (physical : CellAddressPhysical.Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
    (dir : Packing.Directory.Layout) (original : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V)
    (boxes : Fin a → List (Source.Box (Fin dir.entries))) (known : Fin a → List (List Factor))
    (roster : boxes = originalBoxes (original.trans siteID) known)
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : FrozenTape.Pins R B d → Bool) (y : FrozenTape.Pins U V t → Bool) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "cells" => TerminalTable.cell F cp z
local notation3 (prettyPrint := false) "G₀" => directory S L boxes sh lh priv rep arg x y cells off box
local notation3 (prettyPrint := false) "sent" => NativeDemands.rows N cell edgeID portID dir original live gap

set_option maxRecDepth 5500 in
set_option maxHeartbeats 1600000 in
include physical roster in
/-- On the measured finite terminal, every bit of every original private
box in a real cell injects into a bit of the emitted seven-word demand
directory at that same cell. Known public factors and unused sites do not
enter this charge. The split includes boxes spanning two processor tails. -/
noncomputable def originalBitDelivery {A G : Type} (recv : A → Fin C) (incoming : A → ℕ)
    (installed : Packing.Directory.RowLocations sent Fin.val recv incoming)
    (tail : 0 < dir.literal/2) (short : dir.description ≤ dir.literal/2)
    {p h dest head : ℕ} (ptr : Fin dir.entries → G)
    (hf : (C+1)+(G₀).words.length+(C+1) ≤ 2^p)
    (hs : (C+1)+(Schema.coords ((G₀).referenceRows ptr).length).length+(C+1) ≤ 2^h)
    (mem : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (fs : Fin dir.entries → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool) :
    let places := atRanges (dest := dest) (H := head) G₀ ptr hf hs mem slot fs ext scratch burst external
    BitDelivery (fun j : (c : Fin C) × Fin ((places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => dir.description) recv incoming := by
  subst boxes
  intro places
  let entry := original.trans siteID
  let row := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  let realDir := directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
  let pos (c : Fin C) : (places ⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩).boxes =
      realDir.cellBoxes c.castSucc := by
    have idx : (⟨min c.val C,Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (C+1))=c.castSucc :=
      Fin.ext (min_eq_left c.isLt.le)
    rw [idx]
    rfl
  let castRows (c : Fin C) :=
    finCongr (congrArg (fun l : List (Source.Box (Fin dir.entries)) => (l.filterMap Sum.getRight?).length) (pos c))
  let localIndex := (Equiv.sigmaCongrRight castRows).toEmbedding
  let pp := NativeDemands.privatePair N cell edgeID portID dir original live gap
  let lp := NativeDemands.livePair N cell edgeID portID dir original live gap
  apply dir.privateBitDelivery pp lp _ (localIndex.trans row) Fin.valEmbedding recv incoming installed _ tail short
  intro j
  let i := row (localIndex j)
  have received : cells (entry i) = j.1 :=
    originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (localIndex j)
  have actual : cells (entry i)=cell (original i) :=
    TerminalTable.cell_live F N cell siteID edgeID portID state cp physical (original i)
  change (pp i.val).1 = j.1.val
  change (if h : i.val < dir.entries then _ else (0,0)).1 = _
  rw [dite_eq_left i.isLt]
  exact congrArg Fin.val (actual.symm.trans received)

end CellPacketGeometry.History.Native.Terminal

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPublishedRowLocations
section
/-! # The original demand ordinals in the installed private-placement output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Directory Directory.PrivateBank
open scoped Classical

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {s d k w word : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s ne np C d k w σ) (x : σ → Bool) (head origin : ℕ) (before after : ℕ → ℕ)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (width : ∀ p, bits (live p)=dir.block)
    (img : Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin ne C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin ne C dir.entries dir.description gap).Fits word before)
    (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "native" => rows N cell edgeID portID dir old live gap
local notation3 (prettyPrint := false) "recv" => receiver N cell edgeID portID dir old live gap bounds
local notation3 (prettyPrint := false) "span" => fun i : Fin (native).length => (native)[i.val].width
local notation3 (prettyPrint := false) "base" => bases origin ne C dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement after (base).privatePairs
local notation3 (prettyPrint := false) "lp" => ISA.placement after (base).livePairs

include net code fit width img run room in
/-- Recover the locations of the native operands in the directory emitted by this
geometry and private placement. Its compacted row numbers are the original demand
ordinals even when one opaque descriptor occupies several rows. -/
noncomputable def publishedRowLocations :
    RowLocations (dir.directory pp lp) Fin.val recv span := by
  let loc (emitted : List Row) := RowLocations emitted Fin.val recv span
  have same := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room
  exact (congrArg loc same).mp (rowLocations N cell edgeID portID dir old live gap bounds)

private theorem sameOrdinal {source target : List Row} {receiver : Fin source.length → Fin C}
    {size : Fin source.length → ℕ} (same : source=target) (origin : RowLocations source Fin.val receiver size)
    (ordered : ∀ i, (origin.ordinal i).val=i.val) (i : Fin target.length) :
    (((congrArg (fun data => RowLocations data Fin.val receiver size) same).mp origin).ordinal i).val=i.val := by
  subst target
  exact ordered i

/-- The physical output uses the native order on the occupied delivery rows. -/
theorem publishedRowLocations_ordinal (i : Fin (dir.directory pp lp).length) :
    ((publishedRowLocations N cell edgeID portID dir old live gap aux siteID F x head origin before after
      net code fit width img run room bounds).ordinal i).val=i.val :=
  sameOrdinal (rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit bounds width img run room) (rowLocations N cell edgeID portID dir old live gap bounds) (fun _ => rfl) i

include net code fit width img run room in
/-- The two words actually written for a private descriptor are its original
cell number and its bank-relative destination, including a zero-width descriptor
which contributes no occupied directory row. -/
theorem publishedPrivatePlacement (j : Fin dir.entries) :
    pp j.val = ((cell (old j)).val,(destination N cell edgeID portID dir old live gap (.inl j)).2) :=
  placed_destination N cell edgeID portID dir old live gap aux siteID F x head origin before after
    net code fit width img run room (.inl j)

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI
end
end

-- ORIGINAL MODULE OAI.Fused.W0100
section


-- SOURCE OAI.Computability.BorderVNP.PackedBankFullProgramFields
section
/-! # Full stored program size on the original normalized history

The full prior charges each one-copy table and its resolved sweeps. Its tile
budget starts from the stored bottom programs and is independent of the smaller
budget for public row words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Full stored one-copy program and the separately charged expanded work at
each physical site. -/
def Site.Programs.fullFields {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (pr : Site.Programs N) : Epoch.Round.RecordData N :=
  ⟨fun v => (pr v).program.staticNodes,fun v => (pr v).program.expandedLoad⟩

/-- Stored one-copy table and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem fullRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.staticNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.fullFields.prior pr.fullFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.fullFields] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

/-- All stored factor rows, emitted guard records and one-copy sweep entries of
an attained stage fit its full prior. -/
theorem privatePrograms_static_le (hold : ∀ j v, (old j v).program.staticNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.staticNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (previous u).expandedLoad)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨hold u.1 u.2,le_rfl⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.1

end PackedHistoryCircuit.Normalized.Stage

namespace PackedHistoryCircuit.Normalized.Program



open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Full stored programs at retained and fresh sites are dominated pointwise by the
full one-copy prior on the original selected normalized histogram. -/
theorem replayPrivatePrograms_static_le (n : ℕ) (hn : n ≤ rounds) (flat : Fin (k^n) → A 0)
    (data : ∀ i, RecordData (view 0 (flat i)).pack.layout) (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v) (q : F.FlatHist n hn flat) :
    let start := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) start q
    let fields := F.replayBankRecords store n hn flat data q
    ∀ v, (current v).program.staticNodes ≤ fields.prior v := by
  let R := fun (_ : ℕ) (s : Site) (p _ : ℕ) => s.staticNodes ≤ p
  exact F.replayPrivatePrograms_bankRelation store rows number R
    (fun i c q old fields h => (F.stage i c).privatePrograms_static_le e q old fields (rows.sites i c q)
      (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number h) n hn flat data _
    (nested_bankRelation (view := view) (R 0) n flat data pr base) q

/-- The same flattened private program satisfies the descriptor and expanded budgets
on its genuine final route, from its full stored program and its separate expanded load. -/
theorem flatPrivatePrograms_fullRecords {dst : ℕ} {L W X : ℝ} {H : ℕ} (C : Fin rounds → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (flat : Fin (k^rounds) → A 0) (data : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (base : ∀ i v, (pr i v).program.staticNodes ≤ (data i).prior v ∧ (pr i v).program.expandedLoad ≤ (data i).payload v)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (data i) ex T) (q : F.Hist flat)
    (out : SiteOutput (F.terminal flat q) dst L W X H) (tile) :
    let N := (flattenPack rounds (F.terminal flat q).pack).layout
    let current := F.flatPrivatePrograms store rows number flat pr q
    1+localRecords N ex current.fullFields.prior current.fullFields.payload
      (fun v => reduceMove dst (out.routes.flatten.origin v) = tile) ≤ (1+H)*(1+∑ i, loadMultiplier e*C i*k)^rounds*T := by
  let current := F.flatPrivatePrograms store rows number flat pr q
  let p := F.terminal flat q
  let N := (flattenPack rounds p.pack).layout
  let fields := F.replayBankRecords store rounds le_rfl flat data q
  let test (v : N.Site) := reduceMove dst (out.routes.flatten.origin v) = tile
  have fit : ∀ v, (current v).program.staticNodes ≤ fields.prior v :=
    F.replayPrivatePrograms_static_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).1) q
  have expanded : ∀ v, (current v).program.expandedLoad ≤ fields.payload v :=
    F.replayPrivatePrograms_expanded_le store rows number rounds le_rfl flat data pr (fun i v => (base i v).2) q
  let flatFields : RecordData N := ⟨fields.prior,fields.payload⟩
  have pub := fullRecords_le N current flatFields ex (fun v => ⟨fit v,expanded v⟩) test
  have history := F.replayBankRecords_bound store C cert ex T hT rounds le_rfl flat data old q
  have rounded := flat_output_record_bound p out fields ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hT) history tile
  exact (Nat.add_le_add_left pub 1).trans (rounded.trans_eq (by ring))


end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFullSubdivisionEpoch
section
/-! # Stored one-copy program charge of the actual epoch subdivision -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Subdivision PhysicalEpochs Diagonal.ExternalSew PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

private theorem full_subdivision_within {D d a m n np : ℕ} {P I K : Type} [fin : Fintype P] (outFin : Fintype P) [Fintype I] [Field K]
    {bits : P → ℕ} {L δ : ℝ} {hδ : 0 < δ} {leaf : PlacedPack D P bits K I d} (s : InitialSites leaf L hδ)
    {input : Pack D P bits K} (route : SiteRoutes input I a L)
    (hd : d = a) (hp : s.pack = input) (hr : HEq s.routes route)
    (old : @Site.Programs D P fin bits input.layout) (oldID : s.pack.layout.Edge ↪ Fin m)
    (newID : (s.pack.layout.subdivide (s.routes.routes δ)).Edge ↪ Fin n) (portID : P ↪ Fin np)
    (ex : Bool) (B : ℕ) (hc : @SiteCap D K P I fin _ bits a L input route (@Site.Programs.fullFields D P fin bits _ old) ex B) :
    let prior := @samePrivatePrograms D P fin bits _ _ (congrArg Pack.layout hp.symm) old
    let next := @subdividePrivatePrograms D m n np P outFin bits s.pack.layout (s.routes.routes δ) oldID newID portID
      (changePrivateInstance s.pack.layout (fin := fin) (fin' := outFin) prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ (congrArg (fun q => q.pack.layout) s.realizes.symm) next
    @RecordsWithin D d P I outFin _ bits K leaf (@Site.Programs.fullFields D P outFin bits _ actual) ex
      (1040*(1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*B) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst a
  subst input
  obtain rfl := eq_of_heq hr
  rcases s with ⟨input,r,rfl⟩
  have pos := hc 1
  have shift : 1+(B-1) = B := by omega
  intro prior next actual tile
  let data := Site.Programs.fullFields old
  have geom := (r.initial_tensor_records (h := δ) data.prior data.payload).2 ex (B-1)
    (fun t => Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hc t)) tile
  have load := privatePrograms_load_le input.layout (r.routes δ) oldID newID portID old data.prior data.payload
    (fun _ => ⟨le_rfl,le_rfl⟩) ex (fun v => productAddress d (r.physical δ v) = tile)
  rw [shift] at geom
  have scale (k : ℕ) : 1040+1040*k = 1040*(1+k) := by omega
  exact (Nat.add_le_add (by decide : 1 ≤ 1040) load).trans
    ((scale _).le.trans ((Nat.mul_le_mul_left 1040 geom).trans_eq (Nat.mul_assoc ..).symm))

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T}
    {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    (c : Fin (fan S) → Admissible good t) (old : ∀ i, Site.Programs (c i).val.pack.layout)

set_option maxHeartbeats 1400000 in
/-- Each tile of the installed subdivision satisfies the full one-copy and expanded bank
cap, measured on this child's actual integral routes and native saved leaf. -/
theorem installedPrivatePrograms_full_within (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).fullFields ex B) (i : Fin (fan S)) :
    RecordsWithin (E.view 0 ((E.run c).flat i)) (E.installedPrivatePrograms rows c old i).fullFields ex
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) := by
  let run := E.run c
  let s := run.initialSites i
  let raw := RowTrace.sameRows (congrArg Pack.layout (run.originalPack i).symm) (c i).val.rows
  let new := raw.siteRoutes s.routes S.radius
  have hd := (S.start_level (offset S start t)).trans (levels S deep ht).2.2
  have hr := (run.originalRoutes i).trans (reindexRoutes_heq (levels S deep ht).2.2.symm (c i).val.route)
  exact full_subdivision_within (P := Port (fan S) P t) (fin := portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) s (c i).val.route hd (run.originalPack i) hr (old i)
    raw.edge new.edge (rows.ports 0) ex B (cap i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankPublicBottom
section
/-! # Bank and scalar bounds of the routed finite-field seed

The physical field directory stores one scalar gadget per fine site, followed by
the actual fine ties and padding checks. Its single box reference and grouped
equalities give the public charge independently of the field table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing Inherited BottomGridBank BottomReports CellAddresses GridBoxes CellSparse
open scoped Classical


variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable {F : Type*} [Field F] [Fintype F] (table : N.Tables F) (copies capFine cap : ℕ)
local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "inc" => incoming G v

omit [Field F] in
private theorem finiteBody_length (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    (scalarFactors N cell v siteID edgeID portID table ++
      wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine).length ≤ cap := by
  have padding := (GridPadding.factors_length_le pack v
    (channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine)).trans
    (channelVolume N cell position width owner channelID groupID v)
  simp only [wiring,scalarFactors,List.length_append,List.length_map,siteList_length,
    fineTies,List.length_ofFn,fineZeros,List.length_range]
  unfold GridBoxes.stride at fit ⊢
  omega

omit [Field F] in
/-- Resource bounds for an arbitrary finite-field fine table in its true birth program.
The scalar bound includes the published copy stride even when there are zero copies. -/
theorem finiteBorn_bankBounds (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap) :
    let s := finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit
    s.publicNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v)) ∧ s.expandedLoad ≤ copies*(2*cap) ∧
      s.ScalarBound (max (max 2 (max copies cap)) (max 1 s.size)) := by
  intro s
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length := finiteBody_length N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
    table capFine cap fit room
  have slab : capFine+inc ≤ cap := (Nat.le_add_left ..).trans room
  refine ⟨BottomRepeat.bornWith_publicNodes G channelID groupID v copies capFine (capFine+inc) box,
    BottomRepeat.bornWith_expandedLoad G channelID groupID v copies capFine (capFine+inc) box cap slab length,?_⟩
  intro a ha
  have h := BottomRepeat.bornWith_scalarBound G channelID groupID v copies capFine (capFine+inc) box le_rfl a ha
  change a.2 ≤ max 2 (max copies (max (capFine+inc) s.size)) at h
  omega

omit [Field F] in
/-- Full one-copy cost of the trivalent finite-field seed, including the stored comparison
matrix for each gadget and the resolved factor sweep of the private box. -/
theorem finiteBorn_staticNodes (fit : GridBoxes.stride N cell v ≤ capFine)
    (room : Fintype.card {u : N.Site // cell u = v} + (capFine+inc) ≤ cap)
    (degree : ∀ u, Fintype.card (FieldDirectory.Lane N u) ≤ 3) :
    (finiteBorn N cell position pack width owner lane aligned siteID edgeID portID channelID groupID v
      table copies capFine fit).staticNodes ≤ 1036*(1+Fintype.card (BottomRepeat.Row G v))+12+810487*cap := by
  let box := scalarFactors N cell v siteID edgeID portID table ++
    wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v capFine
  have length : box.length ≤ cap := finiteBody_length N cell position pack width owner lane aligned siteID edgeID
    portID channelID groupID v table capFine cap fit room
  have mass (f : Factor) (mem : f ∈ box) : f.staticMass ≤ 81 := by
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      simp only [scalarFactor,Factor.staticMass,scalarAddresses,FieldDirectory.rowIds,List.length_ofFn]
      have w := degree u.val
      have size := Nat.pow_le_pow_right (by decide : 0 < 2) w
      exact (Nat.mul_le_mul (Nat.succ_le_succ w) (Nat.succ_le_succ size)).trans (by decide)
    · simp only [wiring,List.mem_append,fineTies,List.mem_ofFn,fineZeros,List.mem_map,GridPadding.factors] at h
      rcases h with ((⟨k,rfl⟩|⟨k,_,rfl⟩)|⟨k,_,rfl⟩) <;> simp [compareUse,GridPadding.zeroFactor,Factor.staticMass]
  have static := (bound_sum box Factor.staticMass 81 mass).trans (Nat.mul_le_mul_left _ length)
  have sweep := (bound_sum box (fun f => 10000*f.staticMass) 810000
    (fun f h => Nat.mul_le_mul_left _ (mass f h))).trans (Nat.mul_le_mul_left _ length)
  apply BottomRepeat.bornWith_static_charge G channelID groupID v copies capFine (capFine+inc) box cap
  · rw [BottomRepeat.bornWith_storedMass]
    omega
  · rw [BottomRepeat.bornWith_boxMass]
    omega

end Packing.FiniteBottom

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

/-- Use the routed grid's equality instance in the public incidence directories. -/
noncomputable local instance finiteSeedDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n axes d
local notation "lane₀" => GridHosts.wiredLane G V₀ Fintype.card_pos
local notation "pack₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "fineCap" => 3*seedSiteCapacity n r axes d
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin V₀))

/-- The finite-field seed table on the schedule's published repeated grid. -/
noncomputable abbrev finiteSeedPack :=
  FiniteBottom.bottomPack K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) table copies

/-- Actual finite-field bottom lineages with the seed frame's channel and group row names. -/
noncomputable abbrev finiteSeedPrograms :=
  FiniteBottom.bottomPrograms K (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) siteID edgeID portID channels groups table copies fineCap (W.seed_stride_le position)

local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

set_option maxHeartbeats 1200000 in
/-- Both tile caps and the scalar invariant at the actual finite-field bottom. Each
physical tile uses the full cell's width and exactly the visits of its own repeated box. -/
theorem finiteSeedPrograms_bounds :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.bankFields pr) false (seedPublicBase degree) ∧
    SiteCap route (Site.Programs.bankFields pr) true
      (seedPublicBase degree + copies*(2*cap₀+(2*degree+1)*H₀)) ∧
    ∀ v, (pr v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (pr v).program.size)) := by
  intro route
  have metric (v) := FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) (show _ ≤ cap₀ from by
      change Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
        (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀
      have h := W.seedBorn_room position v
      unfold bottomStride at h
      omega)
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  have test (tile) : (fun v => reduceMove (d+1) (route.origin v) = tile) = (fun v => v = coord.symm tile) := by
    funext v
    have origin : reduceMove (d+1) (route.origin v) = coord v :=
      seed_origin S G d order position copies (Pack.table bottom) v
    exact (congrArg (· = tile) origin).trans (propext coord.eq_symm_apply.symm)
  have cells (v) :
      (pr v).program.publicNodes ≤ 1036*(2*degree+2) ∧ (pr v).program.expandedLoad ≤ copies*(2*cap₀) := by
    have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
      seed_row_count G axes d order position copies v
    have row : 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 := by omega
    exact ⟨(metric v).1.trans (Nat.mul_le_mul_left _ row),(metric v).2.1⟩
  refine ⟨?_,?_,fun v => (metric v).2.2⟩
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies false
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    have pub := (cells (coord.symm tile)).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,Bool.false_eq_true,ite_false,seedPublicBase]
    omega
  · intro tile
    rw [test tile]
    change 1 + localRecords (seedBundle G axes d order position copies) true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (fun v => v = coord.symm tile) ≤ _
    refine (congrArg (1+·) (seed_localRecords G axes d order position copies true
      (Site.Programs.bankFields pr).prior (Site.Programs.bankFields pr).payload (coord.symm tile))).le.trans ?_
    obtain ⟨pub,work⟩ := cells (coord.symm tile)
    have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
    simp only [Site.Programs.bankFields,Subdivision.publicProgramData,boxCost,recordCost,ite_true,seedPublicBase]
    nlinarith only [pub,work,input]



set_option maxHeartbeats 1200000 in
/-- The complete one-copy directory and all private repeated visits fit the published expanded
base budget on the same native finite-field grid, for either choice of record mode. -/
theorem finiteSeedPrograms_full_within (ex : Bool) (dB : ℕ) :
    let route := seedRoutes S G d order position copies (Pack.table bottom)
    SiteCap route (Site.Programs.fullFields pr) ex (baseMass degree cap₀ H₀ copies dB) := by
  intro route tile
  let coord := GridShape.coordinate (d := d+1) (factorEnum D).symm
  let v := coord.symm tile
  have address (u) : reduceMove (d+1) (route.origin u) = coord u :=
    seed_origin S G d order position copies (Pack.table bottom) u
  have test : (fun u => reduceMove (d+1) (route.origin u) = tile) = (fun u => u = v) := by
    funext u
    exact (congrArg (· = tile) (address u)).trans (propext coord.eq_symm_apply.symm)
  have room : Fintype.card {u : (W.routedFine position).Site // cell position W.route u = v} +
      (fineCap + incoming (W.seedGrouped position) v) ≤ cap₀ := by
    have h := W.seedBorn_room position v
    unfold bottomStride at h
    omega
  have h := FiniteBottom.finiteBorn_staticNodes (W.routedFine position) (cell position W.route) position pack₀
    width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
    (W.seed_stride_le position v) room (OAI.Computability.BorderVNP.Packing.DeckGrid.WiredWitness.seedDegree W position)
  have card : Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+1 :=
    seed_row_count G axes d order position copies v
  have static : (pr v).program.staticNodes ≤ 1036*(2*degree+2)+12+810487*cap₀ :=
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 1036
      (show 1+Fintype.card (BottomRepeat.Row (W.seedGrouped position) v) ≤ 2*degree+2 by omega)) 12) _)
  have work : (pr v).program.expandedLoad ≤ copies*(2*cap₀) :=
    (FiniteBottom.finiteBorn_bankBounds (W.routedFine position) (cell position W.route) position pack₀
      width₀ order lane₀ (W.seedLane_aligned position) siteID edgeID portID channels groups v table copies fineCap cap₀
      (W.seed_stride_le position v) room).2.1
  rw [test]
  refine (congrArg (1+·) (seed_localRecords G axes d order position copies ex
    (Site.Programs.fullFields pr).prior (Site.Programs.fullFields pr).payload v)).le.trans ?_
  have input := Nat.mul_le_mul_left copies (seed_capacity_le n r axes d).1
  cases ex with
  | false =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,baseMass,seedPublicBase]
    omega
  | true =>
    simp only [Site.Programs.fullFields,boxCost,recordCost,ite_true,baseMass,seedPublicBase]
    nlinarith only [static,work,input]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankFiniteSeedState
section
/-! # Initial bank caps on the saved seed state of the outer program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP Inherited BottomGridBank BottomReports
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] [Fintype K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {len : Fin n} {state : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (table : (W.routedFine position).Tables K) (copies : ℕ)

local notation "axes" => Fintype.card (Cube D)
local notation "V₀" => GridHosts.tileCount axes d
local notation "degree" => Fintype.card (Direction axes)
local notation "H₀" => seedChannelWidth n r axes d
local notation "cap₀" => seedBoxCapacity n r axes d degree
local notation "pr" => finiteSeedPrograms W position siteID edgeID portID table copies
local notation "bottom" => finiteSeedPack W position table copies

open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {w : ℕ} (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies (Pack.table bottom) words

/-- Present the finite-field bottom programs on the actual normalized seed state,
whose layer-zero port enumeration is the one consumed by the outer machine. -/
noncomputable abbrev finiteSeedStatePrograms : Site.Programs ((state₀).pack.layout) :=
  changePrivateInstance _ pr

theorem siteCap_instance {D lev : ℕ} {P I K : Type} [Fintype I]
    {bits : P → ℕ} {L : ℝ} {p : Pack D P bits K} (r : SiteRoutes p I lev L)
    {f g : Fintype P} (old : @Site.Programs D P f bits p.layout) (full ex : Bool) (B : ℕ)
    (h : @SiteCap D K P I f _ bits lev L p r
      (if full then @Site.Programs.fullFields D P f bits _ old else @Site.Programs.bankFields D P f bits _ old) ex B) :
    let next := changePrivateInstance (fin := f) (fin' := g) p.layout old
    @SiteCap D K P I g _ bits lev L p r
      (if full then @Site.Programs.fullFields D P g bits _ next else @Site.Programs.bankFields D P g bits _ next) ex B := by
  obtain rfl : f = g := Subsingleton.elim _ _
  cases full <;> exact h

set_option maxHeartbeats 1200000 in
/-- The public count, the full stored-and-expanded count and the scalar bound of the actual
seed lineage hold in the port enumeration consumed by the outer program at level zero. -/
theorem finiteSeedStatePrograms_bounds (dB : ℕ) :
    let programs := finiteSeedStatePrograms S W position siteID edgeID portID table copies words
    SiteCap (state₀).route programs.bankFields false (seedPublicBase degree) ∧
    (∀ ex, SiteCap (state₀).route programs.fullFields ex (baseMass degree cap₀ H₀ copies dB)) ∧
    ∀ v, (programs v).program.ScalarBound (max (max 2 (max copies cap₀)) (max 1 (programs v).program.size)) := by
  intro programs
  let route := seedRoutes S G d order position copies (Pack.table bottom)
  let outer := portFintype (P := Fin V₀) (k := fan S) (b := 0)
  obtain ⟨pub,_,scalar⟩ := finiteSeedPrograms_bounds S W position siteID edgeID portID table copies
  refine ⟨?_,?_,scalar⟩
  · have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr false false (seedPublicBase degree) pub
    exact cap
  · intro ex
    have cap := siteCap_instance (f := Fin.fintype V₀) (g := outer) route pr true ex (baseMass degree cap₀ H₀ copies dB)
      (finiteSeedPrograms_full_within S W position siteID edgeID portID table copies ex dB)
    exact cap

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedBankInnerPublicCaps
section
/-! # Actual private programs and both tile budgets at each selected inner stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1500000

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Both numerical caps hold for the actual stored programs at each inner depth
and on the original selected summand. -/
theorem replayPrivatePrograms_bankWithin (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (ex : Bool) (T : ℕ) (hT : 0<T) (n : ℕ) (hn : n≤b) (flat : Fin (k^n) → A 0)
    (pr : ∀ i, Site.Programs (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (pr i).bankFields ex T) (q : F.FlatHist n hn flat) :
    let nested := nestedPrivatePrograms (fun x => (view 0 x).pack) n flat pr
    let current := F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) nested q
    RecordsWithin (F.flatPack n hn flat q) current.bankFields ex ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  intro nested current tile
  let data := fun i => (pr i).bankFields
  let saved := F.flatPack n hn flat q
  let fields := F.replayBankRecords store n hn flat data q
  have pub := F.replayPrivatePrograms_public_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have pay := F.replayPrivatePrograms_expanded_le store rows number n hn flat data pr (fun _ _ => le_rfl) q
  have loaded := bankRecords_le saved.pack.layout current fields ex (fun v => ⟨pub v,pay v⟩)
    (fun v => Epoch.productTileName (depth n) (saved.site v) = tile)
  exact (Nat.add_le_add_left loaded 1).trans (F.replayBankRecords_bound store C cert ex T hT n hn flat data old q tile)

end PackedHistoryCircuit.Normalized.Program

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
  InheritedBank PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000

universe u

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ} {e : PaidIdentity K D m}
    {S : SiteSchedule e} {start T : ℕ} {shape : ℕ → PublicCapacity.Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {good : ∀ t, State S start P bits shape W t → Prop} {deep : S.floor+1+S.drop*T ≤ start}
    {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ i, Fintype (V i)] {w : ℕ → ℕ} (E : Epoch.{u} deep ht good V w)
    (rows : E.F.SiteRows) (number : e.Entry → ℕ) (c : Fin (fan S) → Admissible good t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout)

/-- Actual private banks on an inner subhistory whose leaf occurrences are the
given original subdivided inputs of the outer epoch. -/
noncomputable def partialPrivatePrograms (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S))
    (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    Site.Programs (E.F.flatPack n hn ((E.run c).flat ∘ pick) q).pack.layout :=
  let flat := (E.run c).flat ∘ pick
  let leaf := fun i => E.installedPrivatePrograms rows c old (pick i)
  let nested := nestedPrivatePrograms (fun x => (E.view 0 x).pack) n flat leaf
  E.F.replayPrivatePrograms E.saveNames rows number n hn (leavesEquiv S.fanIn _ n flat) nested q

/-- The attained intermediate programs fit the original child tile cap, times
the actual initial subdivision and one fixed bank factor per selected inner stage. -/
theorem partialPrivatePrograms_bankWithin (ex : Bool) (B : ℕ)
    (cap : ∀ i, SiteCap (c i).val.route (old i).bankFields ex B)
    (n : ℕ) (hn : n≤S.rounds) (pick : Fin (S.fanIn^n) → Fin (fan S)) (q : E.F.FlatHist n hn ((E.run c).flat ∘ pick)) :
    RecordsWithin (E.F.flatPack n hn ((E.run c).flat ∘ pick) q) (E.partialPrivatePrograms rows number c old n hn pick q).bankFields ex
      ((1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
        (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B)) := by
  have fanPos : 0 < fan S := pow_pos S.positiveFanIn _
  have hb : 0 < B := (Nat.add_pos_left (by decide : 0<1) _).trans_le (cap ⟨0,fanPos⟩ 1)
  exact E.F.replayPrivatePrograms_bankWithin E.saveNames rows number (fun i => (S.source.pattern i).record) E.records
    ex _ (by positivity) n hn ((E.run c).flat ∘ pick) (fun i => E.installedPrivatePrograms rows c old (pick i))
    (fun i => E.installedPrivatePrograms_bank_within rows c old ex B cap (pick i)) q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieFrozen
section
/-! # Complete final binding sections on the actual sparse site IDs

The final binding rectangle includes every true cable or port row, including width
zero. A batched key lookup translates the physical site's directory code to its
stable site ID. The fields already use the final owning cell's absolute addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

/-- The same stable rectangular row order used in the final native geometry template. -/
def tieSchema (m np w : ℕ) := NineWords.schema (staticRows m np) w

/-- The uniform numeric emitter of absolute binding records. -/
noncomputable def numeric :=
  Classical.choose (Layer.emit d w (inputs F work occupied portUsed))

local notation3 "f" => numeric F work occupied portUsed

/-- Wiring all numeric outputs into an immutable nine-field tape. -/
noncomputable def codeTape := NineWords.adapt (f)

/-- The ordinal site code fits the width already allocated for the injective public codebook. -/
def ordinalCode : Fin s.sites ↪ Fin (2^d) :=
  Fin.castLEEmb (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ F.sites.injective)

/-- Restore the actual sparse site ID in every active row, including IDs with leading zeros. -/
noncomputable def indexTape :=
  (FrozenTape.rekey F.sites (ordinalCode F)).subst (codeTape F work occupied portUsed)

private theorem numeric_flag (x : σ → Bool) (r : Row s.edges np) :
    (f).eval x (r,.inl ()) = true ↔ enabled F occupied portUsed x r = true := by
  rw [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.1 x r,input_flag]
  rcases r with ⟨i,side⟩ | p <;> simp [enabled]

private theorem numeric_owner (x : σ → Bool) (r : Row s.edges np) :
    value (fun j => (f).eval x (r,.inr (.inl j))) = FinalTies.owner F x r := by
  simp only [numeric,(Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.1]
  exact input_owner F work occupied portUsed x r

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)
local notation3 "ties" => fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩

include one rep fit size hw used live in
/-- Physical key fields and nine numeric words realize all of the true final bindings,
in stable cable-then-port order. Every enabled row names an attained real site. -/
theorem codeTape_section :
    (tieSchema s.edges np w).Section ((codeTape F work occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding) ties := by
  let key := fun v => (F.sites (rows.site v)).val
  have data := Views.EndpointData.of_rep N F rows.site rows.edge ports rep
  constructor
  · intro t _ alive
    simp only [codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin] at alive
    obtain ⟨v,r,rfl⟩ := (enabled_iff F occupied portUsed rows ports data used live t).mp
      ((numeric_flag F work occupied portUsed x t).mp alive)
    refine ⟨v,?_⟩
    simp only [FrozenTape.owner,codeTape,NineWords.adapt,Frame.select_eval,NineWords.pin,numeric_owner]
    exact incidence_owner F rows ports data v r
  · intro v
    rw [tieSchema,codeTape,NineWords.atSite]
    let keep := fun r => (f).eval x (r,.inl ()) && decide
      (value (fun j => (f).eval x (r,.inr (.inl j))) = key v)
    have correct (r) : keep r = true ↔ ∃ a, Gates.nameOld rows ports v a = r := by
      simp only [keep,Bool.and_eq_true,decide_eq_true_eq,numeric_flag,numeric_owner]
      simpa only [atKey,Bool.and_eq_true,decide_eq_true_eq,key] using atKey_iff F occupied portUsed rows ports data used live v r
    change ((staticRows s.edges np).filter keep).map _ = _
    rw [selected_names rows ports v keep correct]
    simp only [Placement.ties,List.map_map]
    apply List.map_congr_left
    intro r _
    have room := address_room rows ports cell state F work occupied portUsed rep fit size hw v r
    have cmd := command_eq rows ports cell state F work occupied portUsed rep fit size hw v r
    exact ((Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).2.2.2
      x (Gates.nameOld rows ports v r) one room.1 room.2).trans (congrArg marked cmd)


include one rep fit size hw used live in
/-- The final template can read the complete owner and absolute-binding image directly
by the site's ordinary sparse ID, independently of its source codebook. -/
theorem indexTape_section :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding) ties := by
  let S := tieSchema s.edges np w
  let old := codeTape F work occupied portUsed
  have physical := codeTape_section F work occupied portUsed one N rows ports cell state rep fit size hw used live
  have prior : S.Block (old.eval x) (fun v => (F.sites (rows.site v)).val) (fun v => (ties v).map marked) := physical
  have transferred := prior.rekey S F.sites (ordinalCode F)
  let tr := FrozenTape.rekey (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  have ev : (tr.subst old).eval x = tr.eval (old.eval x) := funext fun i => Frame.subst_eval _ _ _ _
  change S.Section ((tr.subst old).eval x) _ _
  rw [ev]
  exact transferred

/-- The complete index tape charges only the physical tie encoder and one batched
lookup of the sparse original site IDs. -/
theorem indexTape_size :
    (indexTape F work occupied portUsed).size ≤
      (inputs F work occupied portUsed).size + 1 + (2*s.edges+np)*(4500*(w+1)^2) +
        FrozenTape.lookupCost s.sites (Fintype.card (Row s.edges np)) d d := by
  have emitCost := (Classical.choose_spec (Layer.emit d w (inputs F work occupied portUsed))).1
  have lookup := FrozenTape.rekey_size (R:=Row s.edges np) (B:=Row s.edges np × Fin 9 × Fin w) F.sites (ordinalCode F)
  simp only [indexTape,Frame.subst_size,codeTape,NineWords.adapt_size,numeric]
  exact Nat.add_le_add (by simpa only [Row,Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost) lookup

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaLeaves
section
/-! # Enumerated rows and tagged scalar arities of the actual public schemas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse Shortening.StaticRows BankJoint


open scoped Classical

/-- The count of stored rows in a complete site-major rectangle agrees with its dependent
sum of actual row counts, independently of the enumeration of sites. -/
private theorem flatLength {V R : Type*} [Fintype V] (f : V → List R) :
    ((List.ofFn (Fintype.equivFin V).symm).flatMap f).length = ∑ v, (f v).length := by
  simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  exact (Fintype.equivFin V).symm.sum_comp (fun v => (f v).length)

variable {V : Type} [Fintype V] (rs : V → List Record) (holes w : ℕ)

/-- The bottom tape enumerates all true birth rows and all reserved holes exactly once. -/
theorem bottom_length : (Bottom.schema rs holes w).rows.length = Fintype.card (Bottom.Row rs holes) := by
  rw [Bottom.card_rows]
  simp only [Bottom.schema,List.length_append,List.length_map,List.length_finRange,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList]
  rw [flatLength]
  change (∑ v, ((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).length)+holes = _
  simp only [List.length_map,List.length_finRange]

/-- A hole has no fields. On true bottom rows the tag arity equals the marked record arity. -/
theorem bottom_tags (cap : ℕ) (bound : ∀ v, ∀ r ∈ rs v, (marked r).length ≤ cap) :
    ∀ r, ((Bottom.schema rs holes w).tags r).length ≤ cap := by
  rintro (⟨v,i⟩|i)
  · simpa only [Bottom.schema,Bottom.fields,List.length_map] using bound v _ (List.getElem_mem i.isLt)
  · simp [Bottom.schema,Bottom.fields]

private theorem flatSum {V R : Type*} (L : List V) (rows : V → List R) (weight : R → ℕ) :
    ((L.flatMap rows).map weight).sum = (L.map fun v => ((rows v).map weight).sum).sum := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- The counted bottom tags are exactly the scalar fields of the true and reserved rows.
Consequently multiplying this count by the stored word width gives the payload bit count. -/
theorem bottom_tagWords :
    CellPacketGeometry.History.tagWords (Bottom.schema rs holes w) =
      ∑ r : Bottom.Row rs holes, (Bottom.fields rs holes r).length := by
  let weight (r : Bottom.Row rs holes) := (Bottom.fields rs holes r).length
  have one (v : V) : ((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes v).map weight).sum =
      ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩) := by
    change (((List.finRange (rs v).length).map fun i => (Sum.inl ⟨v,i⟩ : Bottom.Row rs holes)).map weight).sum = _
    rw [←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn]
    rfl
  change ((((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList (V := V)).flatMap (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes) ++ (List.finRange holes).map Sum.inr).map
    (fun r => ((Bottom.fields rs holes r).map Prod.fst).length)).sum) = _
  simp only [List.length_map,List.map_append,List.sum_append,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (((OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList (V := V)).flatMap (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteRows rs holes)).map weight).sum +
    (((List.finRange holes).map Sum.inr).map weight).sum = _
  rw [flatSum,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Bottom.siteList,List.map_ofFn,List.sum_ofFn,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  apply congrArg₂ Nat.add
  · simp only [Function.comp_def,one]
    exact (Fintype.equivFin V).symm.sum_comp (fun v => ∑ i : Fin (rs v).length, weight (.inl ⟨v,i⟩))
  · rfl

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- The fixed template bounds every tagged seed row, even when scalar data depend on the profile. -/
noncomputable def birthTagBound := ∑ v : TemplateSite e, ∑ i : Fin (rows e first v).length,
  (markedCode (rows e first v)[i]).length

/-- Birth row count is linear in the number of seeds, including zero multiplicities. -/
theorem birth_length (S : Type*) [Fintype S] :
    (Birth.schema e first S w).rows.length = Fintype.card (Birth.Row e first S) := by
  simp only [Birth.schema,Birth.rowList,flatLength,List.length_ofFn,Birth.Row,Fintype.card_sigma,Fintype.card_fin]

/-- Every immutable birth row has at most the fixed seed-template tag bound. -/
theorem birth_tags (S : Type*) [Fintype S] (r : Birth.Row e first S) :
    ((Birth.schema e first S w).tags r).length ≤ birthTagBound e first := by
  let cost (v : TemplateSite e) (i : Fin (rows e first v).length) := (markedCode (rows e first v)[i]).length
  change ((markedCode (Birth.code e first S r)).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (Finset.single_le_sum (f := cost r.1.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.2)).trans
    (Finset.single_le_sum (f := fun v => ∑ i, cost v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r.1.2))

/-- The whole immutable seed schema stores at most one tag per emitted main-packet word.
The packet also reserves one count word at each seed site. -/
theorem birth_tagWords_le (S : Type) [Fintype S] :
    CellPacketGeometry.History.tagWords (Birth.schema e first S w) ≤ Fintype.card S*Fintype.card (Output e first) := by
  let words (z : S × TemplateSite e) := (BankPacket.tape (rows e first z.2)).length
  let weight (r : Birth.Row e first S) := (Birth.fieldTags e first S r).length
  let part (z : S × TemplateSite e) := List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Birth.Row e first S))
  have localBound (z) : ((part z).map weight).sum ≤ words z := by
    simp only [part,List.map_ofFn,List.sum_ofFn,Function.comp_def,weight,OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.Birth.columns,Birth.code]
    simp only [words,BankPacket.tape,List.length_cons,List.length_flatMap]
    rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
    exact Nat.le_succ _
  change (((List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap part).map weight).sum ≤ _
  rw [flatSum,List.map_ofFn,List.sum_ofFn]
  apply (Finset.sum_le_sum (fun i _ => localBound ((Fintype.equivFin (S × TemplateSite e)).symm i))).trans_eq
  rw [(Fintype.equivFin (S × TemplateSite e)).symm.sum_comp words]
  simp only [words,Output,Fintype.card_sigma,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Nat.cast_id]

/-- All fixed endpoint, port and relay slots of the subdivision contribute one nine-field row. -/
theorem subdivision_length (m np extra : ℕ) :
    (Subdivision.Gates.tapeSchema m np extra w).rows.length = Fintype.card (Subdivision.Gates.Row m np extra) := by
  simp [Subdivision.Gates.tapeSchema,NineWords.schema,Subdivision.Gates.Row,Subdivision.Gates.Old]

/-- All old cable-band and port candidates occur in the retained-row writer. -/
theorem layer_length (m D np : ℕ) :
    (LayerRows.schema m D np w).rows.length = Fintype.card (Layer.Row m D np) := by
  simp [LayerRows.schema,NineWords.schema,LayerRows.rectangle]

/-- The terminal writer's source list enumerates all cable-direction-orientation slots. -/
theorem hook_length (m D : ℕ) :
    (HookTape.schema m D w).rows.length = Fintype.card (InheritedHook.Row m D) := by
  simp [HookTape.schema,HookTape.rows,InheritedHook.Row]

/-- The final binding tape reserves both cable ends and one row per exterior port. -/
theorem final_length (m np : ℕ) :
    (FinalTies.tieSchema m np w).rows.length = 2*m+np := by
  simp [FinalTies.tieSchema,NineWords.schema,FinalTies.staticRows,Nat.mul_comm]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFrozenSchemaLocalCost
section
/-! # Local roster, scalar-tag and payload capacities of each concrete immutable block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing CellSparse CellPacketGeometry.History Shortening.PublicCapacity Shortening.StaticRows
open PackedHistoryCircuit.Normalized
open scoped Classical

private theorem constant_sum {A : Type*} (L : List A) (c : ℕ) :
    (L.map fun _ => c).sum = L.length*c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]; omega

private theorem nine_words {R : Type} (rs : List R) (w : ℕ) :
    tagWords (NineWords.schema rs w) = rs.length*9 := by
  simp only [tagWords,NineWords.schema,List.length_ofFn,constant_sum]

private theorem hook_words (old D w : ℕ) :
    tagWords (HookTape.schema old D w) = Fintype.card (InheritedHook.Row old D)*9 := by
  change ((HookTape.rows old D).map fun _ => 9).sum = _
  rw [constant_sum]
  exact congrArg (· * 9) (hook_length w old D)

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For each measurement, the actual retained, seed-main and hook block has linear
sparse volume. Only its bit-level payload introduces a factor equal to the word width. -/
theorem fresh_measure_le (M : Measure) (old : Shape) (np n w : ℕ) (A : Type) [Fintype A]
    (ports : np ≤ old.sites) (arity : Fintype.card A = n) :
    M.count (freshFormat e A old.edges np w) ≤
      roundSlots e (0,false)*physicalRows (old.sew e n)*(w+1) := by
  let cap := roundSlots e (0,false)*physicalRows (old.sew e n)
  have hr := (round_cards e (0,false) old np w n A ports arity).1
  have ht := (round_cards e (0,false) old np 1 n A ports arity).2
  have hb := (round_cards e (0,false) old np w n A ports arity).2
  have upper : cap ≤ cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ cap*(w+1)
  cases M with
  | slots =>
    exact hr.trans upper
  | payload =>
    exact hb.trans (Nat.mul_le_mul_left cap (Nat.le_succ w))
  | rows =>
    change (((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))).rows.length) ≤ _
    rw [Schema.append_length,Schema.append_length,layer_length,birth_length,hook_length]
    apply le_trans _ upper
    simpa only [RoundRows,Fintype.card_sum] using hr
  | words =>
    change tagWords ((LayerRows.schema old.edges D np w).append
      ((Birth.schema e (0,false) A w).append (HookTape.schema old.edges D w))) ≤ _
    rw [Schema.append_words,Schema.append_words,hook_words]
    have oldWords : tagWords (LayerRows.schema old.edges D np w) = Fintype.card (Layer.Row old.edges D np)*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (layer_length w old.edges D np))
    rw [oldWords]
    apply (Nat.add_le_add_left (Nat.add_le_add_right (birth_tagWords_le w e (0,false) A) _) _).trans
    apply le_trans _ upper
    simpa only [RoundData,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,cap] using ht

/-- The actual subdivision emits nine tagged words per reserved endpoint, port or relay.
All four measurements are bounded by the resulting physical site and edge count. -/
theorem subdivision_measure_le (M : Measure) (s : Shape) (np extra w : ℕ) (ports : np ≤ s.sites) :
    M.count (Format.subdivision s.edges np extra w) ≤ 18*physicalRows (s.subdivide extra)*(w+1) := by
  let r := Fintype.card (Subdivision.Gates.Row s.edges np extra)
  let cap := physicalRows (s.subdivide extra)
  have h : r ≤ 2*cap := subdivision_card s np extra ports
  have words : r*9 ≤ 18*cap := (Nat.mul_le_mul_right 9 h).trans_eq (by ring)
  have upper : 18*cap ≤ 18*cap*(w+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ 18*cap*(w+1)
  cases M with
  | slots => exact h.trans ((by omega : 2*cap ≤ 18*cap).trans upper)
  | rows => exact (subdivision_length w s.edges np extra).le.trans (h.trans ((by omega : 2*cap ≤ 18*cap).trans upper))
  | words =>
    have H : tagWords (Subdivision.Gates.tapeSchema s.edges np extra w) = r*9 :=
      (nine_words _ w).trans (congrArg (· * 9) (subdivision_length w s.edges np extra))
    exact H.le.trans (words.trans upper)
  | payload =>
    change Fintype.card (Subdivision.Gates.Row s.edges np extra × Fin 9 × Fin w) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ words).trans (Nat.mul_le_mul_left _ (Nat.le_succ w))

namespace Seed

open Cover DeckGrid Diagonal.ExternalSew

variable {q depth qe qa : ℕ} (n r : ℕ)
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
variable (copies holes w H : ℕ)
local notation3 "rs" => Seed.rows n r order position channels groups copies
local notation3 "V" => GridHosts.tileCount q depth
local notation3 "rate" => 2+2*Fintype.card (Direction q)

omit [NeZero D] in
/-- Each of the four base measurements comes from the actual routed seed tape. Only the
explicitly reserved holes add to the row count; they contain no scalar payload. -/
theorem bottom_measure_le (M : Measure) (vacant : holes ≤ H*V) :
    M.count (Format.bottom rs holes w) ≤ (9*(rate)+H)*(w+1)*V := by
  have row := row_slots n r order position channels groups copies holes
  have bits := payload_slots n r order position channels groups copies holes w
  have scalars := payload_slots n r order position channels groups copies holes 1
  have capacity : V*(rate)+holes ≤ (9*(rate)+H)*V := by
    nlinarith only [vacant,Nat.zero_le (V*(rate))]
  have full : (9*(rate)+H)*V ≤ (9*(rate)+H)*(w+1)*V :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases M with
  | slots => exact row.trans (capacity.trans full)
  | rows => exact (bottom_length rs holes w).le.trans (row.trans (capacity.trans full))
  | words =>
    change tagWords (Bottom.schema rs holes w) ≤ _
    rw [bottom_tagWords]
    rw [Bottom.card_payload,Nat.mul_one] at scalars
    apply scalars.trans
    nlinarith only [full,Nat.zero_le (H*V)]
  | payload =>
    apply bits.trans
    nlinarith only [Nat.zero_le (H*V),Nat.zero_le (H*w*V),Nat.zero_le ((rate)*V)]

end Seed

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieTerminal
section
/-! # Uniform final binding tape on the original terminal output pins

The shared field frame supplies the complete final site and cable geometry,
including work extents. Recovery and all sparse commands run before the
specific accepted history is chosen. On the terminal ordinal codebook the
native frozen rows already carry the sparse site IDs expected by the packet
template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work is recovered directly from the already exported full staging extent. -/
noncomputable def workFrame := Classical.choose (recover F)

/-- The newly exposed endpoint work words lie immediately alongside the original geometry. -/
def recoveredPins (i : Fin s.sites) (j : Fin w) : σ ⊕ (Fin s.sites × Fin w) := .inr (i,j)

/-- Uniform final sparse binding tape computed from the actual terminal geometry. -/
noncomputable def terminalTape :=
  (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).subst (workFrame F).withInput

/-- Work recovery, shared allocation scans, and the one sparse equality per incident word. -/
theorem terminalTape_size : (terminalTape F occupied portUsed).size ≤
    (Views.frame F).size + 1 + s.sites*3*(100*(w+1)^2) +
    ((inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).size + 1 +
      (2*s.edges+np)*(4500*(w+1)^2)) := by
  have emitCost := (Classical.choose_spec (Layer.emit d w
    (inputs (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed))).1
  rw [terminalTape,Frame.subst_size,Frame.withInput_size,codeTape,NineWords.adapt_size,numeric]
  apply Nat.add_le_add (Classical.choose_spec (recover F)).1
  simpa only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.mul_comm s.edges 2] using emitCost

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit hin one live used in
/-- Exact native row sequence of absolute final ties at every site, including all
true zero-width incidences, using only the geometry output and true occupancy. -/
theorem terminal_section :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      ((rows.site.trans F.sites).trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  let wf := workFrame F
  let y := wf.withInput.eval x
  have cover := recover_value F N cell state rows.site rows.edge ports rep hin wf
    ((Classical.choose_spec (recover F)).2 x)
  have workRead (v : N.Site) : value (y ∘ recoveredPins (σ := σ) (rows.site v)) = (state v).work := by
    simpa only [y,recoveredPins,Function.comp_def,Frame.withInput_eval_inr] using cover.live v
  have present (i : Fin s.edges) : y ((Sum.inl ∘ occupied) i) = true ↔ i ∈ Set.range rows.edge := by
    simpa only [y,Function.comp_apply,Frame.withInput_eval_inl] using live i
  have image := codeTape_section (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed one
    N rows ports cell state (retained_rep F N cell (fun u => (state u).size) rows.site rows.edge ports wf x rep)
    fit hin workRead present used
  have eqn : (terminalTape F occupied portUsed).eval x =
      (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).eval y :=
    funext fun j => Frame.subst_eval _ _ _ _
  rw [eqn]; exact image

include rep fit hin one live used in
/-- With the terminal routing codebook, these true owner keys are exactly the ordinary row IDs. -/
theorem terminal_id_section (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (fun v => Placement.ties N cell (cell v) rows.site rows.edge ports state ⟨v,rfl⟩) := by
  have eqn : ((rows.site.trans F.sites).trans Fin.valEmbedding) = (rows.site.trans Fin.valEmbedding) :=
    Function.Embedding.ext (fun v => ordinal (rows.site v))
  exact eqn ▸ terminal_section F occupied portUsed N rows ports cell state x rep fit hin one live used

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieBinding
section
/-! # Absolute binding words consumed by the final sparse-cell template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ) (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)
variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun v => (state v).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
    (inc : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

include rep fit inc one live used in
/-- The ordinary terminal-site codebook and its recovered work fields yield exactly
the natural-cell directory's binding rows for every real host. The records already
contain absolute cell-local starts, so their native fields are read with offset zero. -/
theorem terminal_bindings (ordinal : ∀ i, (F.sites i).val = i.val) :
    (tieSchema s.edges np w).Section ((terminalTape F occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := terminal_id_section F occupied portUsed N rows ports cell state x rep fit inc one live used ordinal
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

include rep fit inc one live used in
/-- An arbitrary injective physical site codebook can also feed the same natural-cell
template. The public key translation restores the raw site ID before extraction. -/
theorem index_bindings (work : Fin s.sites → Fin w → σ)
    (workRead : ∀ v, value (x ∘ work (rows.site v)) = (state v).work) :
    (tieSchema s.edges np w).Section ((indexTape F work occupied portUsed).eval x)
      (rows.site.trans Fin.valEmbedding)
      (FinalCell.binding N (fun v => (cell v).val) rows.site rows.edge ports state) := by
  have h := indexTape_section F work occupied portUsed one N rows ports cell state rep fit inc workRead live used
  exact ⟨h.owners,fun v => (h.atSite v).trans (congrArg (List.map marked)
    (binding_nat N cell rows.site rows.edge ports state v).symm)⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.PackedFinalTieCost
section
/-! # Sparse cost of the final physical binding tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open FrozenTape


variable {s m np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m np C d k w σ)

private theorem sitePrefixes_size :
    (sitePrefixes F).size ≤ lookupCost s (m+m+np) d w := by
  let payload := fun (v : Fin s) (j : Fin w) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inr (.inr (.inl (.inr (.inl v),j)))) : Expr (Front σ s m np C w))
  let request := fun (u : End m np) (j : Fin d) =>
    (BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.input
      (.inl (F.ptr u j)) : Expr (Front σ s m np C w))
  have h := queries_size (layout (Fin s) (End m np)) (fun i => fixed (σ := Front σ s m np C w) (F.sites i))
    payload request 1 le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simpa only [sitePrefixes,PackedLookup.lookup,lookupCost,End,Fintype.card_sum,Fintype.card_fin,Nat.mul_one,
    payload,request] using h

private theorem keyBudget (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (index : Nat.clog 2 R ≤ W) {u v : ℕ} (hu : u ≤ W) (hv : v ≤ W) :
    lookupCost s (m+m+np) u v ≤ 1000*R*(W+1)^3 := by
  have h : s+(m+m+np)+1 ≤ R := by unfold CellAddressCircuit.count at rows; omega
  apply (lookupCost_cubic _ _ _ _ W ((Nat.clog_mono_right 2 (by omega : s+(m+m+np) ≤ R)).trans index) hu hv).trans
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 h)

/-- Both allocation scans, the two batched site reads and all physical endpoint selectors
fit a cubic word bound per sparse row. No individual cable lanes are enumerated. -/
theorem inputs_cubic (work : Fin s → Fin w → σ) (occupied : Fin m → σ) (ports : Fin np → Bool)
    (rows : 1+CellAddressCircuit.count s m np C+CellAddressCircuit.count s m np s ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (inputs F work occupied ports).size ≤ 9000*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have ha := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F (by omega : 1+CellAddressCircuit.count s m np s ≤ R) ⟨hd,hw,hl⟩
  have hb := LayerRows.cellView_cubic F (by omega : 1+CellAddressCircuit.count s m np C ≤ R) ⟨hd,hk,hw,hl⟩
  have hc := (OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.prefix_size F work).trans (keyBudget rows hl hd hw)
  have he := (sitePrefixes_size F).trans (keyBudget rows hl hd hw)
  have n : 2*m+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have per : (1+d+6*w)*(30*d+8) ≤ 500*(W+1)^3 := by
    calc _ ≤ (1+W+6*W)*(30*W+8) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have cost := Nat.mul_le_mul n per
  rw [show R*(500*(W+1)^3) = 500*(R*(W+1)^3) by ring] at cost
  have h := inputs_size F work occupied ports
  rw [Nat.mul_assoc (2*m+np)] at h
  simp only [Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 9000 R] at *
  omega

variable {shape : Shape} (F' : Fields shape.sites shape.edges np C d k w σ)
variable (occupied : Fin shape.edges → σ) (ports : Fin np → Bool)
local notation3 "S" => shape.sites
local notation3 "M" => shape.edges

/-- The full terminal encoder and optional translation to ordinal site keys fit the same
sparse rectangle times a cubic polynomial in word width and sorting depth. -/
theorem terminal_budget_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F').size + 1 + S*3*(100*(w+1)^2) +
      ((inputs (retained F') recoveredPins (Sum.inl ∘ occupied) ports).size + 1 + (2*M+np)*(4500*(w+1)^2)) +
      lookupCost S (Fintype.card (Row M np)) d d ≤ 18500*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  have source := inputs_cubic (retained F') recoveredPins (Sum.inl ∘ occupied) ports rows ⟨hd,hk,hw,hl⟩
  have view := OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows.view_cubic F' (by omega : 1+CellAddressCircuit.count S M np S ≤ R) ⟨hd,hw,hl⟩
  have lookup := keyBudget rows hl hd hd
  have card : Fintype.card (Row M np) = M+M+np := by
    simp only [Row,Subdivision.Gates.Old,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    omega
  rw [card]
  have site : S ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have edge : 2*M+np ≤ R := by unfold CellAddressCircuit.count at rows; omega
  have scale : (w+1)^2 ≤ (W+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  have recovery := Nat.mul_le_mul site scale
  have ties := Nat.mul_le_mul edge scale
  have one : 0 < R*(W+1)^3 := Nat.mul_pos (by omega) (by positivity)
  simp only [Nat.mul_assoc 9000 R,Nat.mul_assoc 3200 R,Nat.mul_assoc 1000 R,Nat.mul_assoc 18500 R] at *
  rw [show S*3*(100*(w+1)^2) = 300*(S*(w+1)^2) by ring,
    show (2*M+np)*(4500*(w+1)^2) = 4500*((2*M+np)*(w+1)^2) by ring]
  omega

/-- Gate count of the actual source-key terminal tape. -/
theorem terminalTape_cubic
    (rows : 1+CellAddressCircuit.count S M np C+CellAddressCircuit.count S M np S ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (terminalTape F' occupied ports).size ≤ 18500*R*(W+1)^3 :=
  (terminalTape_size F' occupied ports).trans ((Nat.le_add_right _ _).trans (terminal_budget_cubic F' occupied ports rows widths))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI
end
end
