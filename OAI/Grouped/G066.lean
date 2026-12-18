module
-- Adapted from OpenAI/math for Lean 4.36. See NOTICE and audit/.
public import OAI.Grouped.G064
public import OAI.Grouped.G031
public import OAI.Compact.P118
public import OAI.Fused.B0376x0
public import OAI.Grouped.G057
public import OAI.Grouped.G047
public import OAI.Grouped.G037
public import OAI.Grouped.G058
public import OAI.Fused.W0137
public import OAI.Fused.W0094
public import OAI.Grouped.G051
public import OAI.Grouped.G053
public import OAI.Compact.P120
public import OAI.Fused.W0084
public import OAI.Grouped.G048
public import OAI.Grouped.G027
public import OAI.Fused.W0076
public import OAI.Grouped.G062
public import OAI.Grouped.G050
public import OAI.Fused.W0110
public import OAI.Fused.W0082
public import OAI.Grouped.G039
public import OAI.Grouped.G060

@[expose] public section

-- CLEAN MODULE OAI.Fused.W0147
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreFrozenDirectory
section
/-! # Comparing the actual grouped report directories across proposed claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder Evaluator.SignedPrep Packing.BundleDirectory
open scoped Classical

/-- The geometry retained by each one-copy site. Only its expanded uses are
assigned after the report directory is built. -/
structure SameBundleSource (a b : ReportBundle) : Prop where
  header : a.header=b.header
  factors : a.factors=b.factors
  positions : a.positions=b.positions

/-- Readable immutable columns at each global cell, allowing distinct physical
memories and row control layouts. -/
structure SameCellColumns (a b : CellControlRows.Layout) (m n : ℕ → ℕ) : Prop where
  count : a.cells=b.cells
  owned : ∀ c<a.cells, a.owner m c=a.team ↔ b.owner n c=b.team
  bank : ∀ c<a.cells, m (a.banks+2*c+1)=n (b.banks+2*c+1)
  supplied : ∀ c<a.cells, m (a.offsets+2*a.cables+c)=n (b.offsets+2*b.cables+c)
  privateWires : ∀ c<a.cells, m (a.live+2*a.ports+c)=n (b.live+2*b.ports+c)

private def frozenBundle (b : ReportBundle) := b.withTape (fun _ => false) 0

private def frozenCell {l : ReportLayout} (c : ReportCell l) : ReportCell l :=
  {c with counts := fun _ _ => false, bundles := c.bundles.map frozenBundle}

private theorem freeze_bundles (bs : List ReportBundle) (p : ℕ) :
    tapeBundles (fun _ => false) p bs=bs.map frozenBundle := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [tapeBundles,List.map_cons,ih]; rfl

private theorem freeze_cells {l : ReportLayout} (cs : List (ReportCell l)) (p : ℕ) :
    tapeCells (fun _ => false) p cs=cs.map frozenCell := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.map_cons,ReportCell.withTape,freeze_bundles,ih]; rfl

private theorem frozen_source {a b : ReportBundle} (eq : SameBundleSource a b) : frozenBundle a=frozenBundle b := by
  obtain ⟨h,fs,ps,us⟩ := a
  obtain ⟨k,gs,qs,vs⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

private theorem frozen_groups {A B C E : ℕ} (h : Fin A → Fin C) (k : Fin B → Fin E)
    (f : Fin A → ReportBundle) (g : Fin B → ReportBundle) (size : A=B)
    (home : ∀ j, (h j).val=(k (Fin.cast size j)).val)
    (rows : ∀ j, SameBundleSource (f j) (g (Fin.cast size j))) :
    (groups h (fun j => (f j).header))=groups k (fun j => (g j).header) ∧
    ∀ c, ((sourceRows h c).map f).map frozenBundle=((sourceRows k c).map g).map frozenBundle := by
  subst B
  have indices (c : ℕ) : sourceRows h c=sourceRows k c := by simp only [sourceRows,home,Fin.cast_refl,id_eq]
  have head (j : Fin A) : (f j).header=(g j).header := (rows j).header
  have source (j : Fin A) : frozenBundle (f j)=frozenBundle (g j) := frozen_source (rows j)
  constructor
  · funext c
    simp only [groups,indices,head]
  · intro c
    simp only [indices,List.map_map,Function.comp_def,source]

theorem SameCellColumns.before {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (c : ℕ) (bound : c≤a.cells) : a.before m c=b.before n c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [TypedTaskBuilder.Layout.before,ih (by omega),cols.owned c (by omega)]

theorem SameCellColumns.global {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (i : ℕ) (valid : i<a.before m a.cells) : globalCell a.toLayout m i=globalCell b.toLayout n i := by
  let c := globalCell a.toLayout m i
  obtain ⟨inside,owned,ordinal⟩ := global_spec a.toLayout m valid
  have native := global_at b.toLayout n (c:=c) (inside.trans_eq cols.count) ((cols.owned c inside).mp owned)
  rw [← cols.before c inside.le,ordinal] at native
  exact native.symm

/-- The actual owner scan and stable bundle grouping on any two physical memories
give the same report inputs after clearing the sampled digits and uses. The first
bundle offset is derived from the stable grouping, independently of the guesses. -/
theorem directoryCells_same_reports {l k : ReportLayout} (d e : Packing.BundleDirectory.Layout)
    (a b : CellControlRows.Layout) (host : Fin d.bundles → Fin d.cells) (host' : Fin e.bundles → Fin e.cells)
    (f : Fin d.bundles → ReportBundle) (g : Fin e.bundles → ReportBundle) (m n : ℕ → ℕ)
    (x : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (y : ℕ → Fin k.gadgets → Fin k.countWidth → Bool)
    (layout : l=k) (cols : SameCellColumns a b m n) (size : d.bundles=e.bundles)
    (home : ∀ j,(host j).val=(host' (Fin.cast size j)).val)
    (source : ∀ j,SameBundleSource (f j) (g (Fin.cast size j))) :
    SameReportCells (directoryCells d a l host f m x) (directoryCells e b k host' g n y) := by
  subst k
  obtain ⟨groupsEq,bs⟩ := frozen_groups host host' f g size home source
  have length : a.before m a.cells=b.before n b.cells := (cols.before _ le_rfl).trans (congrArg (b.before n) cols.count)
  refine ⟨rfl,?_⟩
  change eraseReportBits _=eraseReportBits _
  simp only [eraseReportBits,freeze_cells,directoryCells,List.map_ofFn,Function.comp_def]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length
  · intro i hi hj
    have bound : i<a.before m a.cells := by simpa only [List.length_ofFn] using hi
    let c := globalCell a.toLayout m i
    have fit : c<a.cells := (global_spec a.toLayout m bound).1
    simp only [List.getElem_ofFn,← cols.global i bound]
    change frozenCell (directoryCell d a l host f m x c)=frozenCell (directoryCell e b l host' g n y c)
    simp only [directoryCell,frozenCell,cols.bank c fit,cols.supplied c fit,cols.privateWires c fit,groupsEq,bs]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReturnedBankReportInputs
section
/-! # Native report preparation on the returned bundle bank and digit function -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator.SignedPrep TypedTaskBuilder DiagonalTallyAllocation
open Packing.BundleDirectory Packing.BottomReports

variable (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout) (layout : ReportLayout)
    (host : Fin d.bundles → Fin d.cells) (initial : ℕ → ℕ)

local notation3 (prettyPrint := false) "cells(" bundle "," digit ")" =>
  directoryCells d rows layout host bundle (grouped d host bundle initial) digit

/-- Stable grouping and the six native row fields are independent of the
sampled use bits and gadget digits, even on the original grouping memory. -/
theorem returnedBank_same_reports (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j)) :
    SameReportCells (cells(before,first)) (cells(after,next)) := by
  have headers : (fun j => (before j).header)=(fun j => (after j).header) := funext fun j => (saved j).header
  have held : grouped d host before initial=grouped d host after initial := by
    unfold grouped
    rw [headers]
  have columns : SameCellColumns rows rows (grouped d host before initial) (grouped d host after initial) := by
    rw [held]
    exact ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  exact directoryCells_same_reports d d rows rows host host before after _ _ first next rfl columns rfl
    (fun _ => rfl) saved

/-- The original seed and report allocation also prepare the actual returned
bundle bank and proposed gadget values in the very same control memory. -/
theorem prepared_on_returned_bank {w : ℕ} {pub : Arg → Word w} {mem : Memory w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {cursor : ReportCursor}
    {description : ℕ} (before after : Fin d.bundles → ReportBundle)
    (first next : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (saved : ∀ j, SameBundleSource (before j) (after j))
    (prepared : PreparedReportInput pub mem (cells(before,first)) cursor description ∧
      ReportAllocation pre post banks layout (cells(before,first)) cursor) :
    PreparedReportInput pub mem (cells(after,next)) cursor description ∧
      ReportAllocation pre post banks layout (cells(after,next)) cursor := by
  have same := returnedBank_same_reports d rows layout host initial before after first next saved
  exact ⟨same.source_seed prepared.1,same.source_allocation prepared.2⟩

/-- Restoring another source bank in a physical bottom bundle preserves its
actual original header, opaque body and marked source positions. -/
theorem physicalBundle_same_source (hdr : BundleHeader) (body original : List CellSparse.Factor) (a b : ℕ → Bool) :
    SameBundleSource (physicalBundle hdr body original a) (physicalBundle hdr body original b) :=
  ⟨rfl,rfl,rfl⟩

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveCoreSignedDirectory
section
/-! # Global original-cell ordinals at the actual signed arena's host and bundle boundaries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory Cube.Physical.NativeAssignments

variable (t : Layout) {frame offsets control live ports bundles b T : ℕ}
    (host : Fin bundles → Fin t.cube.cells) (source : Fin T → Fin bundles → ReportBundle)
    (m : Fin T → ℕ → ℕ)

local notation3 "D" => t.bundleLayout frame control bundles
local notation3 "rows" u => t.controlRows (Fin.val u) frame offsets control live ports
local notation3 "before" u => OpenSuffix.hostImage frame (m u)
local notation3 "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable (place : ∀ u : Fin T, OpenSuffix.Placement
    (t.openInputs u.val frame offsets control live ports bundles b host (fun j => (source u j).header))
    t.cube t.before frame (m u))

include place in
/-- The first word of the installed host-directory record survives the cable
scatter and stable bundle publication. It is the exact owner word read while
enumerating the compact report rows. -/
theorem Layout.receivedOwnerWord (u : Fin T) (c : Fin t.cube.cells) :
    (rows u).owner (grouped D host (source u) (before u)) c.val = m u (t.cube.hostDirectory+2*c.val) := by
  let address := t.cube.hostDirectory+2*c.val
  have limit : address<t.cube.cellBank := by
    have := t.open_table_order.2.1
    have := c.isLt
    dsimp [address]
    omega
  exact t.open_bundle_low (team:=u.val) (b:=b) host (fun j => (source u j).header) (place u) address limit

variable (team : Fin t.cube.cells → Fin T) (installed : ∀ u (c : Fin t.cube.cells),
    m u (t.cube.hostDirectory+2*c.val)=(team c).val)
    (digits : Fin T → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

/-- The actual signed report layout on all teams, including empty owned rows,
with its global bijection derived from the original physical owner column. -/
noncomputable def Layout.receivedRows : ReceivedRows (fun _ : Fin T => report) t.cube.cells :=
  ReceivedRows.ofDirectories _ (fun _ => D) (fun u => rows u) (fun _ => host) source (fun u => before u)
    digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c))

local notation3 (prettyPrint := false) "actualRows" => t.receivedRows (b:=b) (frame:=frame) (offsets:=offsets) (control:=control) (ports:=ports) (live:=live) host source m place team installed digits

/-- The compact ordinal on this actual arena belongs to its executing team. -/
theorem Layout.receivedRows_owner (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    team ((actualRows).order ⟨u,i⟩)=u :=
  ReceivedRows.ofDirectories_owner (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The actual stable producer chooses the original one-copy sources of this
global cell in their source order. -/
theorem Layout.receivedRows_bundles (u : Fin T) (i : Fin ((actualRows).cells u).length) :
    (((actualRows).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows host ((actualRows).order ⟨u,i⟩).val).map (source u) :=
  ReceivedRows.ofDirectories_bundles (fun _ : Fin T => report) (fun _ => D) (fun u => rows u) (fun _ => host)
    source (fun u => before u) digits team (fun _ => rfl) (fun _ => rfl)
    (fun u c => (t.receivedOwnerWord host source m place u c).trans (installed u c)) u i

/-- The owner's value on the owned traversal's output comes from the actual
directory entry computed by the native schedule, at the same global cell. -/
theorem Layout.retainedOwner {R : ℕ} {axis : Fin (t.cube.n+1)} {input initial written returned : ℕ → ℕ}
    (entry : Evaluator.NativeEntry t.cube frame control axis R input initial written)
    (retention : CubeAllocation.HostRetention t.cube frame initial written returned) (c : Fin t.cube.cells) :
    returned (t.cube.hostDirectory+2*c.val)=(t.cube.receivingOwner frame axis R input c.val).val := by
  obtain ⟨_,_,directory⟩ := entry.image
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := t.cube.writer_order
  have bound := c.isLt
  have saved := retention.tables (t.cube.hostDirectory+2*c.val) (by omega) (by omega)
  exact saved.trans (by simpa only [Nat.mul_comm c.val 2] using (directory.hostRows c.val bound).1)

/-- Construct the global row bijection directly on the installed receiving
owner of the native header and its actual retained host-table words. -/
noncomputable def Layout.receivedEntryRows {R : ℕ} (axis : Fin (t.cube.n+1))
    (payload : Fin (R+1) → Fin bundles → ReportBundle)
    (returned initial written : Fin (R+1) → ℕ → ℕ) (input : ℕ → ℕ)
    (placed : ∀ u, OpenSuffix.Placement (t.openInputs u.val frame offsets control live ports bundles b host
      (fun j => (payload u j).header)) t.cube t.before frame (returned u))
    (entry : ∀ u, Evaluator.NativeEntry t.cube frame control axis R input (initial u) (written u))
    (retention : ∀ u, CubeAllocation.HostRetention t.cube frame (initial u) (written u) (returned u))
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    ReceivedRows (fun _ : Fin (R+1) => report) t.cube.cells :=
  t.receivedRows host payload returned placed (fun c => t.cube.receivingOwner frame axis R input c.val)
    (fun u => t.retainedOwner (entry u) (retention u)) counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedFrozenReportRows
section
/-! # Signed report inputs for alternative claims on one physical geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing Packing.BottomReports RoutingOutputs
open Evaluator.SignedPrep DiagonalTallyAllocation
open scoped Classical

variable (t : Layout) {frame origin ports bundles R b w : ℕ} (team : Fin (R+1))
    (axis : Fin (t.cube.n+1)) (owner : Fin bundles → Fin t.cube.cells)
local notation "table" => bases origin t.cube.cables t.cube.cells bundles
local notation "control" => controlsBase origin t.cube.cables t.cube.cells bundles ports
local notation "rows" => t.controlRows team.val frame (Bases.ends table) control (Bases.livePairs table) ports
local notation "dir" => t.bundleLayout frame control bundles
local notation "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "room" => t.OpenRoom frame (Bases.ends table) control (Bases.livePairs table) ports bundles (2^b) w
local notation3 (prettyPrint := false) "open₀" f => t.openInputs team.val frame (Bases.ends table) control (Bases.livePairs table) ports bundles b owner (fun j => (f j).header)
local notation "middle" => (fun (f : Fin bundles → ReportBundle) (m : ℕ → ℕ) => grouped dir owner f (OpenSuffix.hostImage frame m))

/-- The entry, owned return and stable grouping recover the team number and
both widths of each cell from the original geometry, while its bank pointer
is the explicit affine address of the physical receiving cell. -/
theorem Layout.signedReportColumns (f : Fin bundles → ReportBundle) (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ f) t.cube t.before frame returned) (space : room)
    (c : Fin t.cube.cells) :
    (rows).owner (middle f returned) c.val=(t.cube.receivingOwner frame axis R input c.val).val ∧
    (middle f returned) ((rows).banks+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride ∧
    (middle f returned) ((rows).offsets+2*(rows).cables+c.val)=initial ((table).ends+2*t.cube.cables+c.val) ∧
    (middle f returned) ((rows).live+2*(rows).ports+c.val)=initial ((table).livePairs+2*ports+c.val) := by
  obtain ⟨owned,bank,sup⟩ := t.open_report_sources owner (fun j => (f j).header) place space axis entry keep
    (space.routing_width_end rfl) c.val c.isLt
  refine ⟨owned,bank,sup,?_⟩
  let a := (table).livePairs+2*ports+c.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hc := c.isLt
    dsimp only [a,controlsBase] at *
    omega
  exact (t.open_bundle_low (team:=team.val) (b:=b) owner (fun j => (f j).header) place a
    (stop.trans_le t.open_table_order.1)).trans
    (keep.geometry space.liveLow a (by dsimp only [a]; omega) stop)

variable (header : Fin bundles → Packing.BottomReports.BundleHeader)
    (body original : Fin bundles → List CellSparse.Factor)
local notation3 (prettyPrint := false) "payload" src => fun j => physicalBundle (header j) (body j) (original j) (src j)

/-- Each guess and shared subtotal claim may give the teams different
private banks. The common selected lengths, labels and original widths force
the same native row order, IDs, factors and use positions on every return. -/
theorem Layout.same_signed_report_rows (left right : Fin bundles → ℕ → Bool)
    (p₁ a₁ wr₁ out₁ p₂ a₂ wr₂ out₂ : ℕ → ℕ)
    (entry₁ : NativeEntry t.cube frame control axis R p₁ a₁ wr₁)
    (entry₂ : NativeEntry t.cube frame control axis R p₂ a₂ wr₂)
    (keep₁ : CubeAllocation.HostRetention t.cube frame a₁ wr₁ out₁)
    (keep₂ : CubeAllocation.HostRetention t.cube frame a₂ wr₂ out₂)
    (place₁ : OpenSuffix.Placement (open₀ (payload left)) t.cube t.before frame out₁)
    (place₂ : OpenSuffix.Placement (open₀ (payload right)) t.cube t.before frame out₂)
    (space : room) (positive : 0<t.cube.header.d)
    (lengths : Sym2 (Fin t.cube.header.d) → Fin (t.cube.n+1) → ℕ)
    (stored₁ : CubeLengths.StoredRows p₁ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (stored₂ : CubeLengths.StoredRows p₂ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (measures : ∀ c<t.cube.cells, p₁ (t.cube.publicBase+c)=p₂ (t.cube.publicBase+c) ∧
      p₁ (t.cube.demands+c)=p₂ (t.cube.demands+c))
    (widths : ∀ c : Fin t.cube.cells, a₁ ((table).ends+2*t.cube.cables+c.val)=a₂ ((table).ends+2*t.cube.cables+c.val) ∧
      a₁ ((table).livePairs+2*ports+c.val)=a₂ ((table).livePairs+2*ports+c.val))
    (x y : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload left) (middle (payload left) out₁) x)
      (directoryCells dir rows report owner (payload right) (middle (payload right) out₂) y) := by
  have owned := (common_owners t.cube frame axis R positive lengths stored₁ stored₂ measures).2.2
  have col₁ := t.signedReportColumns team axis owner (payload left) p₁ a₁ wr₁ out₁ entry₁ keep₁ place₁ space
  have col₂ := t.signedReportColumns team axis owner (payload right) p₂ a₂ wr₂ out₂ entry₂ keep₂ place₂ space
  refine directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload left) (payload right)
    (middle (payload left) out₁) (middle (payload right) out₂) x y rfl ?_ rfl (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro c hc
    have lhs := (col₁ ⟨c,hc⟩).1
    have rhs := (col₂ ⟨c,hc⟩).1
    rw [lhs,rhs,owned c hc]
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.1.trans (col₂ ⟨c,hc⟩).2.1.symm
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.1.trans ((widths ⟨c,hc⟩).1.trans (col₂ ⟨c,hc⟩).2.2.1.symm)
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.2.trans ((widths ⟨c,hc⟩).2.trans (col₂ ⟨c,hc⟩).2.2.2.symm)


/-- The fixed source rows used by the exterior decoder contain the original
headers, factors and use positions even on paths with arbitrary proposed
report bits. The source list is defined directly on the mathematical cells. -/
theorem Layout.signedReport_sourceCells (src : Fin bundles → ℕ → Bool)
    (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ (payload src)) t.cube t.before frame returned)
    (space : room) (who supply privateWidth : ℕ → ℕ)
    (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (widths : ∀ c : Fin t.cube.cells, initial ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
      initial ((table).livePairs+2*ports+c.val)=privateWidth c.val)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload src) (middle (payload src) returned) digits)
      (sourceCells report owner (payload (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth (fun _ _ _ => false)) := by
  let empty : Fin bundles → ℕ → Bool := fun _ _ => false
  let zero : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool := fun _ _ _ => false
  have col := t.signedReportColumns team axis owner (payload empty) input initial written returned entry keep place space
  have unfilled := directoryCells_sourceCells report dir rows owner (payload empty) (middle (payload empty) returned)
    rfl who (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth zero (fun c hc =>
      let i : Fin t.cube.cells := ⟨c,hc⟩
      ⟨(col i).1.trans (chosen i),(col i).2.1,(col i).2.2.1.trans (widths i).1,(col i).2.2.2.trans (widths i).2⟩)
  have same := directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload src) (payload empty)
    (middle (payload src) returned) (middle (payload empty) returned) digits zero rfl
    ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ rfl (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl⟩)
  rw [unfilled] at same
  exact same

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOneTeamOpenedReports
section
/-! # A single local opened report and the original source state it represents -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator Evaluator.SignedPrep
open Packing Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open scoped Classical

variable {R J : ℕ} (t : Layout) (u : Fin (R+1)) (frame origin ports : ℕ)
    (home : Fin J → Fin t.cube.cells) (header : Fin J → BundleHeader)
    (body factors : Fin J → List CellSparse.Factor) (who supply wire : ℕ → ℕ) (w : ℕ)
local notation "table" => bases origin t.cube.cables t.cube.cells J
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells J ports
local notation "rep" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "directory" => t.bundleLayout frame ctl J
local notation "rows" => t.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation3 (prettyPrint := false) "packet" bits => fun j : Fin J => physicalBundle (header j) (body j) (factors j) (bits j)

/-- The single team's native state from writer entry through its directory
opening. The owner and width fields identify its actual published columns. -/
structure SingleOpenedReport where
  /-- Depth of the padded original bundle directory. -/
  bits : ℕ
  /-- Memory used to decode the receiving owner of each physical cell. -/
  input : ℕ → ℕ
  /-- Memory after publishing the geometry and the two per-cell width columns. -/
  published : ℕ → ℕ
  /-- Entry-writer memory whose retained tables are available to the owning team. -/
  written : ℕ → ℕ
  /-- Memory returned by this team’s owned traversal. -/
  owned : ℕ → ℕ
  /-- Coordinate of the cube declaration recovered by this team. -/
  axis : Fin (t.cube.n+1)
  /-- Bits read at each original bundle’s local input bank. -/
  bank : Fin J → ℕ → Bool
  /-- Count digits assigned to the native rows in global cell order. -/
  counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool
  entry : NativeEntry t.cube frame ctl axis R input published written
  keep : CubeAllocation.HostRetention t.cube frame published written owned
  placement : OpenSuffix.Placement
    (t.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports J bits home (ReportBundle.header ∘ (packet bank)))
    t.cube t.before frame owned
  room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports J (2^bits) w
  selected : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val
  widths : ∀ c : Fin t.cube.cells, published ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
    published ((table).livePairs+2*ports+c.val)=wire c.val

variable {t u frame origin ports home header body factors who supply wire w}
    (o : SingleOpenedReport (R:=R) (J:=J) t u frame origin ports home header body factors who supply wire w)

/-- The installed local list comes from the actual post-open bank and stable
source ordering. Its digits and sampled bundle bank are those of this team. -/
noncomputable def SingleOpenedReport.cells : List (ReportCell rep) :=
  directoryCells directory rows rep home (packet o.bank)
    (grouped directory home (packet o.bank) (OpenSuffix.hostImage frame o.owned)) o.counts

/-- Clearing report choices yields the canonical source cells at the same
owner, bank and two physical packet widths. -/
theorem SingleOpenedReport.same_source :
    SameReportCells o.cells (sourceCells rep home (packet (fun _ _ => false)) u.val who
      (fun c => t.cube.cellBank+c*t.cube.cellStride) supply wire (fun _ _ _ => false)) :=
  t.signedReport_sourceCells u o.axis home header body factors o.bank o.input o.published o.written o.owned
    o.entry o.keep o.placement o.room who supply wire o.selected o.widths o.counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalSignedProfileReportRows
section
/-! # The signed source report list on the actual published geometric network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM VPVNP.VerifierNetwork Crossing Packing Packing.BottomReports Packing.CellAddresses
open Packing.RoutingOutputs Packing.CellAddressCircuit Packing.CellAddressPhysical GeometryFrameEncoding
open Packing.Inherited ParseBatchSort DiagonalResidueRAM DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open Evaluator Evaluator.SignedPrep FiniteEvaluator

variable {dim sites np cb lb bits w frame origin next gap o R b : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (t : Layout) (cell : N.Site → Fin t.cube.cells) (state : N.Site → Site)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites t.cube.cables np t.cube.cells cb lb bits σ) {x : σ → Bool}
    (D : Directory.Layout) (old : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (team : Fin (R+1)) (axis : Fin (t.cube.n+1)) (host : Fin D.entries → Fin t.cube.cells)
    (header : Fin D.entries → BundleHeader) (body original : Fin D.entries → List CellSparse.Factor)
    (src : Fin D.entries → ℕ → Bool)
local notation "table" => bases origin t.cube.cables t.cube.cells D.entries
local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))
local notation "report" => reportLayout t.before t.after frame ctrl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "dir" => t.bundleLayout frame ctrl D.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites)
local notation3 (prettyPrint := false) "physical" f => fun j => physicalBundle (header j) (body j) (original j) (f j)
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))

/-- The output widths in every row of the canonical report domain are the
ones on the actual network addressed after private placement and demand
publication. Source sampling may change every use flag and count digit. -/
theorem Layout.signedProfile_reportSource (input written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctrl axis R input pubMem written)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (who : ℕ → ℕ) (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (image : Image F (siteID ∘ old) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report host (physical src)
      (grouped dir host (physical src) (OpenSuffix.hostImage frame returned)) digits)
      (sourceCells report host (physical (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) (fun c => suppliedSize N key c)
        (fun c => guessedSize N key c+siteSize N key c aux) (fun _ _ _ => false)) := by
  apply t.signedReport_sourceCells team axis host header body original src input pubMem written returned
    entry keep place space who _ _ chosen _ digits
  intro c
  have col := image.published_reportWidths N cell aux siteID edgeID portID F D old live pp lp net codes fit
    privatePlace low reserve rest width words c
  obtain ⟨g,s,p⟩ := Merged.CellKey.bankSizes N cell Fin.valEmbedding c state
  exact ⟨col.1.trans p.symm,col.2.trans (congrArg₂ Nat.add g s).symm⟩

/-- The address of each original site's private bank survives the physical
publication, the owned path, the cable scatter and the stable directory
grouping. The source ordinal is the one used by the public emitter. -/
theorem Layout.signedProfile_reportSiteBase (written returned : ℕ → ℕ)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (j : Fin D.entries) :
    grouped dir host (physical src) (OpenSuffix.hostImage frame returned)
      ((table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val) =
        siteBase N cell (cell (old j)) siteID aux ⟨old j,rfl⟩ := by
  let a := (table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hj := j.isLt
    dsimp only [a,controlsBase] at *
    omega
  have fromGrid := published_original_siteBase N cell aux siteID edgeID portID F D old pp lp net fit
    privatePlace low reserve rest width words j
  exact (t.open_bundle_low (team:=team.val) (b:=b) host header place a (stop.trans_le t.open_table_order.1)).trans
    ((keep.geometry space.liveLow a (by dsimp only [a]; omega) stop).trans fromGrid)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPinnedSignedReportSource
section
/-! # Physical selected-row source agreement on the actual pinned signed route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R : ℕ} {P A : Type} [Fintype A] {bits : P → ℕ} (N : Network D P bits)
    (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pub : Arg → Word w} {base : ℕ}
    {slotted : Memory w} (f : BroadcastFrame) (old : Fin 81 → Word w)
    (fresh gates outputs width off ell : ℕ) {origin : ℕ} (mac : TeamOpcode.Macros w 8) (reg : Bank w)
    (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "mem" => Packing.Directory.ISA.publish slotted (pub 0).val base (D₀.directory pp lp)
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout frame (readings mem)
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (room : PinnedRawInput (ar := t.cube) (D := D₀) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
    f old fresh gates outputs width off ell
      (controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)) G claims pad raw R X)
local notation3 (prettyPrint := false) "number" => finCongr room.cells.symm
local notation3 (prettyPrint := false) "labels" =>
  meanPackedLabel N cell recv size ((List.finRange (dir).cells).map (number).symm) t.cube.n t.cube.header.d
    ((Nat.succ_pos 1).trans_le room.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s labels recv size


variable {cb lb polyWord o ns np : ℕ} {σ : Type} [Fintype P] [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : σ → Bool}
    (original : Fin D₀.entries → N.Site) (live : Fin (D₀.teams*D₀.sites) → P)
    (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells)
    (header : Fin D₀.entries → BundleHeader) (body factors : Fin D₀.entries → List CellSparse.Factor)
    (src : Fin D₀.entries → ℕ → Bool) {bankBits gap : ℕ} {profile : Memory w}
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))
local notation "report" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "bd" => t.bundleLayout frame ctl D₀.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation3 (prettyPrint := false) "payload" b => fun j => physicalBundle (header j) (body j) (factors j) (b j)

set_option maxHeartbeats 1500000 in
/-- For the same routed selector and original signed profile, the report
scanner's directory is the source list ordered by the actual greedy owner,
with the true network widths at every occupied row. -/
theorem pinned_signed_report_source
    (edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount) (dataOrd : A ↪ Fin (dir).deliveryCount)
    (traffic : RowPlacement (networkRows N cell recv size) (fromTables dir (readings mem) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem)
    (q : NativeAssignments.Routed (b := t.cube.b) (s := t.cube.s) owns)
    (spells : ∀ h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s,
      h ▸ raw = broadcast t.cube.b t.cube.s q.1)
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
    (written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctl (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) R
      (powerHeaderImage t.cube f.dst (readings z.val.2.2)) (readings mem) written)
    (keep : CubeAllocation.HostRetention t.cube frame (readings mem) written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries bankBits host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^bankBits) w)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings profile) D₀.entries (readings slotted))
    (low : frame+112 ≤ base) (reserve : base+7*D₀.candidates ≤ origin)
    (rest : Frame σ (Outputs o polyWord)) (wf : polyWord ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D₀.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+i.val)=
        word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells bd rows report host (payload src)
      (grouped bd host (payload src) (OpenSuffix.hostImage frame returned)) digits)
      ((routedSourceReports t.cube N cell owns slot labels (fun _ => report) host (payload (fun _ _ => false))
        (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)).cells q team) := by
  have chosen := pinned_routed_owner_word N t.cube cell recv size f old fresh gates outputs width off ell ctl mac reg G claims
    pad X raw room edgeOrd dataOrd traffic z q (spells _)
  exact t.signedProfile_reportSource N cell state siteID edgeID portID F D₀ original live pp lp team _ host header body
    factors src _ written returned entry keep place space _ chosen image net codes fit privatePlace low reserve rest wf words digits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalNativeOwnerBankObserved
section
/-! # Dispatch ownership on the actually observed all-team positive preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev stages {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PositiveTeam id gen n w) (p : S.Prefix) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedScans (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).stages (p u)).constants.val.2.1) (fun u => ((S u).stages (p u)).constants.val.2.2)
    (fun u => ((S u).stages (p u)).owned)

end RoutingISA.Evaluator.PositiveTeam

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev visited {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PinStart gen n w) (p : S.Prefix id) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedVisits (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).visited (p u)).constants.val.2.1) (fun u => ((S u).visited (p u)).constants.val.2.2)
    (fun u => ((S u).visited (p u)).owned)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter TeamRows Scatter.Assignment FiniteEvaluator
open CellDispatch CompactMachine CellMacro.Generator ScheduleClock PositiveTeam DiagonalTallyCellReports

section Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => PinStart.ownedVisits (ar:=a.cube) S p

set_option maxHeartbeats 800000 in
/-- Read the common selector's physical owner directly on every earlier
owned-scan result, before the private report source is chosen. Independent
team RAM images can contain different data away from the schedule. -/
theorem SharedWriters.bare_received_owner (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val := by
  intro V head entry physical c
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  obtain ⟨scheduled,sched,_⟩ := entry.image
  let banks := a.cube.cellWriter head ctl decl.1
  have picked := selected_cell_owner q.1 pass label recv width (cell_schedule_layout a.cube head ctl R decl.1)
    sched physical c
  have positive : 0<a.cube.header.d := Nat.zero_lt_of_lt (label c decl.1).isLt
  have stored := (banks.written_at scheduled (show c.val < banks.cells from c.isLt)).1
  exact (a.retainedOwner entry keep c).trans
    ((a.cube.receivingOwner_eq head ctl decl.1 R profile scheduled sched positive c.val c.isLt).symm.trans
      (stored.symm.trans picked))

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.bare_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    (∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val) ∧
    OwnerTable (S u).pub (p u).2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  constructor
  · exact writer.bare_received_owner S p label recv width symbols handoff receipt u W data records source profile entry physical
  have roster := selected_ownerTable_on_visits label recv width q.1 bundleOwner header V pass physical entry keep
    room position ready seed alloc place fit ptr words cables raw cells high placed geom extra packet produced
  let E := SignedPrep.visitsEquiv id (S u).pub (install gen n (S u).routines)
    ((S u).pins (p u).1).val.2.1 ((S u).pins (p u).1).val.2.2
  change OwnerTable _ (E (E.symm (p u).2)).val.2.2 _ _ at roster
  rw [E.apply_symm_apply] at roster
  exact roster

end Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => ownedScans (ar:=a.cube) S p

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.positive_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).stages (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  exact (SharedWriters.bare_owner_roster (fun u => (S u).start) p label recv width bundleOwner header writer
    symbols handoff receipt u W data records source profile entry physical room position ready seed alloc place fit ptr
    words cables raw cells high placed geom extra packet produced).2

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOriginalPrefixRegistration
section
/-! # Applying an issued prefix on the positive run that owns its first-stage state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA

/-- The issued local continuation has been built on a particular physical
ownership return. It may now be read on the original processor that reaches
that same public register bank, event sequence and memory. -/
structure RegisteredOriginalPrefix {w : ℕ}
    (active issued : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w) (result : Prop) : Prop where
  /-- Read the prepared result on the named original prefix once the decoder
      has identified its complete return with the issued one. -/
  atSource : active=issued → result

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalBareOwnedHandoff
section
/-! # Carrying the observed transmission into the original native owned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R n w : ℕ} (ar : CubeArena.Layout)
    {gen : Fragment IO} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart gen n w) (a : ∀ u, (U u).Prefix id)
    (H : Fin (R+1) → TeamHistory w)
local notation3 (prettyPrint := false) "V(" u ")" => (U u).visited (a u)
local notation3 (prettyPrint := false) "F" => PinStart.ownedVisits (ar:=ar) U a

variable (pub : ∀ u, (U u).pub=(H u).pub)
    (macEq : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines=(H u).macros)
    (routed : ∀ u, (H u).history.val.2=((U u).visited (a u)).routing.val.2)

theorem runAt {p p' : Arg → Word w} {q q' : TeamOpcode.Macros w 8} {bs bs' : Bank w} {m m' : Memory w}
    {code : Code} {events : List (TeamRAM.Event w)} {last : Bank w} {saved : Memory w}
    (hp : p=p') (hq : q=q') (hs : (bs,m)=(bs',m')) (run : Runs p q code bs m events last saved) :
    Runs p' q' code bs' m' events last saved := by
  obtain rfl := hp
  obtain rfl := hq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
  exact run

include pub macEq routed in
/-- The installer recorded in a complete native preparation is a true run
from the public transition's exact returned registers and memory. -/
theorem installed_on_bare (u : Fin (R+1)) :
    ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id) (H u).history.val.2.1 (H u).history.val.2.2
      es ((F).initialRegs u) ((F).input u) := by
  refine ⟨(V(u)).constants.val.1,?_⟩
  exact runAt (pub u) (macEq u) (routed u).symm (V(u)).constants.property

/-- Relabeling the inputs of a joint owned scan along equal functions
preserves every chronological event and both of its output arrays. -/
private theorem ownedHistory_transport
    {p p' : Fin (R+1) → Arg → Word w} {m m' : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {h h' : Fin (R+1) → Memory w}
    (pubEq : p=p') (macEq : m=m') (regsEq : b=b') (memEq : h=h') (z : OwnedRuns ar p m b h) :
    ∃ z' : OwnedRuns ar p' m' b' h', ownedHistory ar p' m' b' h' z'=ownedHistory ar p m b h z := by
  subst p'; subst m'; subst b'; subst h'
  exact ⟨z,rfl⟩

include pub macEq routed in
/-- The canonical constant table installer used by the physical owned
equivalence reaches exactly the state of the original chronological
preparation. The resulting joint owned run carries every native event. -/
theorem bare_owned_after_install
    (canonical : ∀ u, Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2) :
    let p := fun u => (H u).pub
    let m := fun u => (H u).macros
    let b := fun u => (canonical u).val.2.1
    let h := fun u => (canonical u).val.2.2
    ∃ z : OwnedRuns ar p m b h, ownedHistory ar p m b h z=F := by
  intro p m b h
  have states (u : Fin (R+1)) : (V(u)).constants.val.2=(canonical u).val.2 := by
    obtain ⟨es,run⟩ := installed_on_bare ar U a H pub macEq routed u
    let actual : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2 :=
      ⟨(es,(F).initialRegs u,(F).input u),run⟩
    have empty : (canonical u).val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun v hv =>
      ((canonical u).property.unsigned_events (CubeConstants.install_unsigned id).1 v hv).1
    have native := (CubeConstants.install id).nativeOnly_of_unsigned (CubeConstants.install_unsigned id).1
    have same := return_eq_of_empty (H u).pub (H u).macros native (canonical u) actual empty
    exact congrArg (fun z => z.val.2) same.symm
  exact ownedHistory_transport ar (funext pub) (funext macEq) (funext fun u => congrArg Prod.fst (states u))
    (funext fun u => congrArg Prod.snd (states u)) fun u => (V(u)).owned

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {pins : Fin (R+1) → Pins.Layout} {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

include pub routed in
/-- Reuse the actual fitted scanner words, pointer layout and complete
constant table from the received wire image. The handoff into the original
tuple uses its own recorded constant-installer run. -/
theorem OwnedHandoff.onBareVisits {prior : TeamRows.Returns (Fin (R+1)) ar w}
    (old : OwnedHandoff f g src ar decl group template id count prior)
    (sameMacro : ∀ u, RoutingISA.CompactMachine.install gen n (U u).routines = (H u).macros) :
    OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a) := by
  refine ⟨pub,?_,old.banks,old.spacing,old.room,old.table,old.frame,old.source,old.fits,old.fields,?_⟩
  · exact sameMacro
  · exact installed_on_bare ar U a H pub sameMacro routed

end TeamContraction

end BorderVNP
end Computability
end OAI
end
end

-- CLEAN MODULE OAI.Fused.W0148
section


-- SOURCE OAI.Computability.BorderVNP.DiagonalPositiveOwnedReportInputs
section
/-! # Original private banks at the actual positive program's owned sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

local notation3 "size" => placedSize N state
local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 "supply" c => pathSupply N cell edgeID portID owners slot ports q c

private theorem castBits {m n : ℕ} (h : m=n) (a : Fin n → Bool) :
    List.ofFn (a ∘ Fin.cast h) = List.ofFn a := by
  subst n
  rfl

/-- The assignment attached to this original report cell consists of exactly
its original raw choices, including the staged bits after the cable lanes. -/
theorem assignedAt_privateBits (u : Fin T) (i : Fin (R.cells u).length) :
    List.ofFn ((atRow u i).assignment) = List.ofFn (raw (num u i)) := by
  let c := num u i
  let widths := Packing.FinalReports.bank_sizes N cell progs c
  let g := privateWires N cell size c (raw c)
  let st := privateStaging N cell size c (raw c)
  change List.ofFn (Fin.append (g ∘ Fin.cast widths.1) (st ∘ Fin.cast widths.2.1))=List.ofFn (raw c)
  rw [List.ofFn_fin_append,castBits,castBits,← List.ofFn_fin_append]
  exact congrArg List.ofFn Fin.append_castAdd_natAdd

/-- The boundary attached to the report row is the full supplied bit vector
of this very cell in the original routed assignment. -/
theorem assignedAt_boundary (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).boundary=List.ofFn (supply (num u i)) :=
  castBits (Packing.FinalReports.bank_sizes N cell progs (num u i)).2.2 _

/-- Recover the raw private bank width from the actual source assignment,
including cells having an empty private bank. -/
theorem assignedAt_width (u : Fin T) (i : Fin (R.cells u).length) :
    (atRow u i).privateWires=externalBase N cell (num u i) size := by
  have words := R.assignedAt_privateBits N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  simpa only [List.length_ofFn] using congrArg List.length words

variable (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 (prettyPrint := false) "observed" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)
    (team : Fin C → Fin T) (base : Fin T → ℕ)
    (table : ∀ u,OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,base u,C⟩ (PositiveTeam.ownerWord team))
    (owned : ∀ u (i : Fin (R.cells u).length), team (R.order ⟨u,i⟩)=u)
local notation3 "J" => PositiveTeam.joinOwnedRows S p team base table

/-- The report checker's physical arguments before its private bit guesses.
The first equality comes from the native sparse translator at the final
typed return. The second equality identifies its original sorted packet,
the spliced binding rows and the decoded routed supply with the actual
frozen cell. These data can vary with every report and preparation. -/
structure NativeCallInputs where
  /-- Global sparse calls in the receiving team's real compact serializer. -/
  typed : Fin T → ℕ → CellInput
  /-- Actual generated cells at the particular final states of the preparations. -/
  published : ∀ u,((S u).generated (p u)).cell=typed u
  /-- The typed call from the restored original packet and its source-weight bindings. -/
  restored : ∀ u (i : Fin (R.cells u).length),
    typed u (num u i).val=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩

variable (X : NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p)

include owned X in
/-- Locate the original row using the global owner word in the true final
dispatch table, then read its exact cell input on its receiving team. -/
theorem joined_cell_at (u : Fin T) (i : Fin (R.cells u).length) :
    (J).cells (num u i)=⟨(atRow u i).augmented,(atRow u i).privateWires,
      (atRow u i).boundary++(observed u i).bits⟩ := by
  rw [PositiveTeam.joined_owned_input,owned u i,X.published]
  exact X.restored u i

include owned X in
/-- Each actual positive private input has exactly as many digits as the
original source at that global cell number. -/
theorem joined_width (c : Fin C) : ((J).cells c).privateWires=externalBase N cell c size := by
  obtain ⟨⟨u,i⟩,rfl⟩ := R.order.surjective c
  exact (congrArg CellInput.privateWires (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner
    bottom q raw reports S p team base table owned X u i)).trans
      (R.assignedAt_width N cell siteID edgeID portID state owners slot ports owner bottom q raw u i)

local notation3 (prettyPrint := false) "widths" => R.joined_width N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

include owned X in
/-- A bijection on all bit choices of the installed private generators and
all original raw cable/staging assignments, without checking the guards. -/
noncomputable def privateBankEquiv :
    (J).Private ≃ ((c : Fin C) → Fin (externalBase N cell c size) → Bool) :=
  (J).bankEquiv (Equiv.refl _) (fun c => externalBase N cell c size) widths

local notation3 (prettyPrint := false) "E" => R.privateBankEquiv N cell siteID edgeID portID state owners slot ports owner bottom q raw reports
  S p team base table owned X

/-- A physical inverse image contains every digit of the input raw assignment,
in its original order. -/
theorem privateBankEquiv_bits (a : (c : Fin C) → Fin (externalBase N cell c size) → Bool) (c : Fin C) :
    List.ofFn ((E).symm a c)=List.ofFn (a c) := by
  have seen (j : Fin ((J).cells c).privateWires) :=
    (J).bankEquiv_read (Equiv.refl _) (fun c => externalBase N cell c size) widths ((E).symm a) c j
  have same : (E).symm a c = a c ∘ Fin.cast (widths c) := by
    funext j
    have hj := seen j
    change (E) ((E).symm a) c (Fin.cast (widths c) j)=(E).symm a c j at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  rw [same,castBits]

/-- The original candidate private bits and arbitrary physical report rows
give the joined input image on the genuine positive preparation endpoints.
The row numbering is precisely the compact directory's global enumeration. -/
noncomputable def reportImageOfNativeInputs : (J).ReportImage ((E).symm raw) allRows reports := by
  let number := (Equiv.sigmaCongrRight (fun u => finCongr (List.length_ofFn (f := atRow u)))).trans R.order
  have entry (u : Fin T) (i : Fin (allRows u).length) : (allRows u).get i=atRow u (Fin.cast List.length_ofFn i) :=
    List.get_ofFn _ _
  refine ⟨number,?_,?_,?_⟩
  · intro u i
    rw [entry]
    exact congrArg CellInput.directory (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))
  · intro u i
    rw [entry]
    exact (R.privateBankEquiv_bits N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p team
      base table owned X raw (number ⟨u,i⟩)).trans (R.assignedAt_privateBits N cell siteID edgeID portID state owners slot
        ports owner bottom q raw u (Fin.cast List.length_ofFn i)).symm
  · intro u i
    rw [entry]
    exact congrArg CellInput.external (R.joined_cell_at N cell siteID edgeID portID state owners slot ports owner bottom q raw
      reports S p team base table owned X u (Fin.cast List.length_ofFn i))

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOwnedReportSourceWords
section
/-! # Source-word authentication on all of the true owner report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams dim box lanes copies symbols w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (scans : ∀ u, ReportsThrough (pub u) (mac u) (s u) (m u))
    {id : TableEntry dim box lanes copies symbols → ℕ}
    (visits : ∀ u, Visits id (pub u) (mac u) (s u) (m u))
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : Fin teams → BeforeTasks} {post : Fin teams → AfterTasks} {banks : Fin teams → CellBanks.Layout}
    {q : Fin teams → ReportCursor} {description : Fin teams → ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_through_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (m u)) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (m u)))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (scans u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (scans (src c)).reports.val.2.2) := by
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j hj
  obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  have number := roster.number u i
  have base := ((alloc u).receiving ((roster.cells u).get i) (List.get_mem _ _)).1
  rw [CellBanks.Layout.bank,origins,strides,number] at base
  have small : j < (roster.cells u)[i.val].supplied := hj.trans_eq (widths u i).symm
  have keep := (scans u).report_host_word a (H u) (ready u) (placed u) (alloc u) (seed u) i ⟨j,small⟩
  change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at base
  rw [base] at keep
  let c := roster.order ⟨u,i⟩
  let who := (roster.order.symm c).1
  let after (v : Fin teams) := (scans v).reports.val.2.2
  have home : who=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
  change readings (after who) (origin+c.val*stride+j) =
    OpenSuffix.hostImage (pub u 0).val (readings (m u)) (origin+c.val*stride+j)
  rw [congrArg after home]
  exact keep


/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_after_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (visits u).owned.val.2.2) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (visits u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (visits (src c)).owned.val.2.2))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (visits (src c)).reports.val.2.2) := by
  exact roster.sourceWords_through_reports N cell edgeID portID hg space lp origin stride input ends
    (fun u => (visits u).throughReports) a H placement ready placed alloc seed origins strides widths source

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalOneReportSourceWords
section
/-! # Source words for one returned report and the other teams' host copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- Other teams' native host copies already supply the endpoints and literals
needed to fit this team's reported rows. They need no local report choices. -/
theorem sourceWords_one_report (u : Fin teams) (cut : ReportsThrough (pub u) (mac u) (s u) (m u))
    (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ v, OpenSuffix.Ready (H v) (pub v 0).val (readings (m v)) w)
    (placed : OpenSuffix.Placement (H u) a pre (pub u 0).val (readings (m u)))
    (alloc : ReportAllocation pre post banks (l u) (roster.cells u) q)
    (seed : PreparedReportInput (pub u) cut.controls.val.2.2 (roster.cells u) q description)
    (base : banks.bankStart=origin) (step : banks.stride=stride)
    (widths : ∀ i : Fin (roster.cells u).length,
      ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    ∃ memories : Fin teams → Memory w, memories u=cut.reports.val.2.2 ∧
      (∀ v, v≠u → readings (memories v)=OpenSuffix.hostImage (pub v 0).val (readings (m v))) ∧
      SourceWords N cell edgeID portID hg space lp origin stride input ends
        (fun c => readings (memories (src c))) := by
  classical
  have copies (v : Fin teams) : ∃ out : Memory w, readings out=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    obtain ⟨_,_,out,_,_,_,_,eq⟩ := HostScatter.run_fromFrame (pub v) (mac v) (s v) (m v)
      (ready v).host (ready v).frameRoom (ready v).headerRoom
    exact ⟨out,eq⟩
  let mem (v : Fin teams) := if v=u then cut.reports.val.2.2 else (copies v).choose
  have same : mem u=cut.reports.val.2.2 := by simp [mem]
  have other (v : Fin teams) (h : v≠u) :
      readings (mem v)=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    simpa [mem,h] using (copies v).choose_spec
  refine ⟨mem,same,other,?_⟩
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j small
  obtain ⟨⟨v,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  by_cases h : v=u
  · subst v
    rw [same]
    have b := (alloc.receiving ((roster.cells u).get i) (List.get_mem _ _)).1
    rw [CellBanks.Layout.bank,base,step,roster.number] at b
    have within := small.trans_eq (widths i).symm
    have kept := cut.report_host_word a (H u) (ready u) placed alloc seed i ⟨j,within⟩
    change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at b
    rwa [b] at kept
  · exact congrFun (other v h) _

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalReportSourceWords
section
/-! # The actual recovered routed assignment in all signed report memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator RoutingISA.Evaluator CellMacro.Generator
open DiagonalTallyCellReports DiagonalTallyAllocation NativeAssignments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The public owned-group processor on one simultaneous tuple of native
prefix returns, before invoking a single private checker. -/
abbrev visitedOwnedScans {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {R w : ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {s : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}
    (v : ∀ u, SignedPrep.Visits id (pub u) (mac u) (s u) (m u)) :=
  SignedPrep.ownedHistory ar pub mac (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
    (fun u => (v u).owned)

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {teamPub : Fin (R+1) → Arg → Word W} {teamMac : Fin (R+1) → TeamOpcode.Macros W 8}
    {teamReg : Fin (R+1) → Bank W} {teamMem : Fin (R+1) → Memory W}
    (visits : ∀ u, SignedPrep.Visits id (teamPub u) (teamMac u) (teamReg u) (teamMem u))
local notation3 (prettyPrint := false) "owned" => visitedOwnedScans (ar:=ar) visits

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count (visitedOwnedScans (ar:=ar) visits))
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group (visitedOwnedScans (ar:=ar) visits) owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation3 (prettyPrint := false) "host" => hostLayout (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

variable {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports C)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
local notation3 (prettyPrint := false) "slot" => packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap
local notation3 (prettyPrint := false) "whereTeam" c => (roster.order.symm c).1

include writer symbols handoff receipt tab in
/-- The receiving teams read exactly the recovered physical routed bits and
substituted raw inputs, after their actual arbitrarily guessed reports have
already been stored. This applies also to rejected cell data. -/
theorem visited_report_words_at_inputs (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length),group (label (roster.order ⟨u,i⟩) axis)=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  have original := native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg
    room place input subst assigned pointers baseAddr strideAddr cells
  have eqn : hostWords label axis group (owned).pub (owned).output =
      (fun c => OpenSuffix.hostImage (teamPub (whereTeam c) 0).val (readings (visits (whereTeam c)).owned.val.2.2)) := by
    funext c
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    let c := roster.order ⟨u,i⟩
    have who : (roster.order.symm c).1=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
    have receiver : group (label c axis)=u := belongs u i
    change OpenSuffix.hostImage ((owned).pub (group (label c axis)) 0).val (readings ((owned).output (group (label c axis)))) =
      OpenSuffix.hostImage (teamPub (roster.order.symm c).1 0).val (readings (visits (roster.order.symm c).1).owned.val.2.2)
    rw [who,receiver]
    rfl
  rw [eqn] at original
  exact roster.sourceWords_after_reports N cell edgeID portID hg room lp origin stride (freeBits G input)
    (routedEnds N cell owners slot q) (a := ar) (H := sections) (visits := fun u => visits u)
    place ready placed alloc seed origins strides widths original

include writer symbols handoff receipt tab in
/-- The global receiving schedule specializes the two independent facts about
the sender's actual input lanes and the receiver's own compact cell enumeration. -/
theorem visited_report_source_words (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length), owner (roster.order ⟨u,i⟩).val=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  exact visited_report_words_at_inputs visits writer symbols handoff receipt N cell edgeID portID ord label tab cap
    roster sections hg room place input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers
    baseAddr strideAddr cells (fun u i => (assigned (roster.order ⟨u,i⟩)).symm.trans (belongs u i)) ready placed alloc seed
    origins strides widths

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalMatchingSourceThroughReports
section
/-! # The actual signed source words before the argument writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments Cube.HostAddress DiagonalTallyCellReports DiagonalTallyAllocation
open CellMacro.Generator CompactMachine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner n w V wordSize entries desc D sz np d k b : ℕ}
    {Edge : Type} {G : Wiring R r t pins₀ link inner n Edge}
    {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    {owner : ℕ → Fin (R+1)} (task : SignedTaskArena.Layout)
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {σ : Type} [Fintype σ]
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+t) link V wordSize entries desc
local notation3 (prettyPrint := false) "pinRows" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable    (N : Network D (FreeBlock R V) (fun _ => wordSize)) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : FreeBlock R V ↪ Fin np)
    (F : Fields sz task.cube.cables np task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin entries ↪ N.Site)
    (bounds : (freeDirectory R r (G.program.length+t) link V wordSize entries desc).DestinationBounds)
    (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)
    (owned : TeamRows.Returns (Fin (R+1)) task.cube w)
    (scan : ∀ u, ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
local notation3 (prettyPrint := false) "live" => (Function.Embedding.refl (FreeBlock R V))
local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {f : ReturnedDelivery G pin ext L (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
  (NativeDemands.privatePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  (NativeDemands.livePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  owner task.cube.cellBank task.cube.cellStride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells (dir).entries (dir).description gap
local notation3 (prettyPrint := false) "tabs" => bases geo task.cube.cables task.cube.cells (dir).entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "canonical(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory privateRows liveRows)
local notation3 (prettyPrint := false) "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

local notation3 (prettyPrint := false) "edgeOrder" => NativeDemands.cableOrder N cell edgeID

theorem mean_host_capacity {depth cables C : ℕ} {Port Data : Type} [Fintype Data] {bit : Port → ℕ}
    (a : CubeArena.Layout) (model : Network depth Port bit) (tile : model.Site → Fin C)
    (ord : model.CrossingEdge tile ≃ Fin cables) (toCell : Data → Fin C) (size : Data → ℕ)
    (positive : 0<a.header.d) {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget model tile toCell size volume mass (a.header.d^(a.n+1)))
    (lane : 0<a.h*a.b) (blocks : a.header.blocks=blocksFor volume (a.h*a.b) (a.header.d^(a.n+1))) :
    let label := meanPackedLabel model tile toCell size (List.finRange C) a.n a.header.d positive
    ∀ u,load (cablePair ord (crossSrc model tile) (crossDst model tile) label)
      (crossWidth model tile ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b) := by
  intro label u
  rw [blocks]
  exact load_le_blocks ord (crossSrc model tile) (crossDst model tile) (crossWidth model tile) label
    (fun e => e.2) ((Nat.cast_nonneg _).trans budget.dataVolume) lane (pow_pos positive _)
    (meanPackedLoads model tile toCell size (List.finRange C) (List.nodup_finRange _)
      (by ext; simp) a.n a.header.d positive budget).1 u

include G owned task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The native writer recovers both endpoint and literal source words in the physical
host-scatter image at the original compact owner of each cell. -/
theorem SharedWriters.matching_source_at_hosts
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {beforeTasks : Fin (R+1) → BeforeTasks}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u))) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
  intro slot
  choose regs lastReg events last W demand shared using history
  have keys (u : Fin (R+1)) (j : (dir).DestinationKey) :
      (dir).keyPlacement privateRows liveRows j=(dir).keyPlacement (p₀(u)) (l₀(u)) j :=
    NativeDemands.returned_key_placements N cell edgeID portID dir original live gap (fun _ => rfl)
      aux siteID F (x u) (net u) ids fieldRoom (head(u)) geo (readings (profile u)) (readings (mid u))
      (img u) (place u) (fit u) j
  have rowsEq (u : Fin (R+1)) : (dir).directory privateRows liveRows=(dir).directory (p₀(u)) (l₀(u)) :=
    (dir).directory_congr_keys _ _ _ _ bounds (keys u)
  have images (u : Fin (R+1)) : canonical(u)=published(u) := congrArg (ISA.publish (mid u) (head(u)) base) (rowsEq u)
  have tables := writer.matching_host_tables task dir N cell aux siteID edgeID portID F x original live bounds
    base geo gap profile mid alphabet symbols handoff matchQ observed net ids fieldRoom hk wordFit positive
    (fun _ => rfl) img place fit hdr reserve endGeo geoFit teams procs fields literal cells stride capacity
    B processor (fun u => images u ▸ source u) team (fun u => (write u).withKeyPlacements (keys u))
    (fun u => (room u).commonPlacement (rowsEq u)) decoded (fun u => by
      rw [←images u]
      exact ⟨regs u,lastReg u,events u,last u,W u,(demand u).ready,(demand u).records,shared u⟩)
  obtain ⟨pointers,intervalMem,earlier,row,tab⟩ := tables
  have stored : LivePlacement N cell edgeID portID (l₀(0)) := live_placement_of_image N cell edgeID portID aux siteID F
    (net 0) ids fieldRoom original (head(0)) geo (dir).description gap (readings (profile 0)) (readings (mid 0))
    (img 0) (place 0)
  have placement : LivePlacement N cell edgeID portID liveRows := fun a => (keys 0 (.inr a)).trans (stored a)
  have pointer (u : Fin (R+1)) : (hostLayout (owned).pub (owned).output u).cells=task.cube.hostDirectory :=
    (opened u).pointer
  have freeOwner (z : FreePort R r (G.program.length+t)) :
      let c := cell (N.attach (freeLane hg roomFree z).1)
      owner c.val=group (labels c (chosen task.cube.b task.cube.s matchQ.val.1)) := by
    intro c
    have rawOwner := free_owner_on_writer N cell edgeID portID hg roomFree privateRows liveRows (demand 0) placement z
    have same := writer.data_owner_after_owned symbols handoff observed 0 (W 0) (demand 0).ready (demand 0).records
      (shared 0) (pointer 0) c
    exact Fin.ext (rawOwner.symm.trans (same.trans (tab.cellOwner 0 c)))
  have rosterOwner (u : Fin (R+1)) (i : Fin (roster.cells u).length) :
      group (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u := by
    rcases served with raw | logical
    · have word := tab.cellOwner u (roster.order ⟨u,i⟩)
      rw [pointer u] at word
      exact Fin.ext (word.symm.trans (raw u i))
    · exact (congrFun observed.allocation (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))).symm.trans (logical u i)
  have before := native_source_words_at_inputs writer symbols handoff observed N cell edgeID portID edgeOrder labels tab
    (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks) hg roomFree placement input subst
    freeOwner pointers rfl rfl le_rfl
  have index (c : Fin task.cube.cells) :
      group (labels c (chosen task.cube.b task.cube.s matchQ.val.1))=(roster.order.symm c).1 := by
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    exact (rosterOwner u i).trans (congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)).symm
  have memories : hostWords labels (chosen task.cube.b task.cube.s matchQ.val.1) group owned.pub owned.output =
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
    funext c
    change OpenSuffix.hostImage _ (readings (owned.output (group _)))=_
    rw [index c]
  rw [memories] at before
  exact before

include G owned scan task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The actual owned output and its control and report successors suffice to read both
routed endpoints and the original free inputs, before any sparse argument is fitted. -/
theorem SharedWriters.matching_source_through_reports
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) w)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (alloc : ∀ u,ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u,PreparedReportInput (owned.pub u) (scan u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u,(banks u).bankStart=task.cube.cellBank) (strides : ∀ u,(banks u).stride=task.cube.cellStride)
    (widths : ∀ u (i : Fin (roster.cells u).length),((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => readings (scan (roster.order.symm c).1).reports.val.2.2) := by
  intro slot
  have before := writer.matching_source_at_hosts task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served opened
  have placement : LivePlacement N cell edgeID portID liveRows :=
    Diagonal.ExternalSew.live_pair_slots N cell edgeID portID original gap
  exact roster.sourceWords_through_reports N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride
    (freeBits G input) (routedEnds N cell ownerMap slot matchQ.val) scan task.cube sections placement ready opened alloc seed
    origins strides widths before

end TeamContraction

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalReportSourcePlacement
section
/-! # Reading the same source and report from equal occupied placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ}
    {N : Network D (FreeBlock R V) (fun _ => g)} {cell : N.Site → Fin C}
    {edgeID : N.Edge ↪ Fin m} {portID : FreeBlock R V ↪ Fin n} {hg : 0<g}
    {room : r*(2*w+R*link)≤V*g} {origin stride : ℕ} {input : FreePort R r w → Bool}
    {ends : Bool → LiveBit N cell → Bool} {mem : Fin C → ℕ → ℕ}
    {pp lp pp' lp' : ℕ → ℕ × ℕ}
local notation3 (prettyPrint := false) "D₀" => freeDirectory R r w link V g entries desc

/-- Each actual literal uses one finite live destination. Agreement at the
directory's occupied keys therefore transports the entire physical source. -/
theorem SourceWords.withKeyPlacements
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends mem)
    (keys : ∀ k,(D₀).keyPlacement pp lp k=(D₀).keyPlacement pp' lp' k) :
    SourceWords N cell edgeID portID hg room lp' origin stride input ends mem := by
  refine ⟨words.crossing,?_⟩
  intro z a c
  have key : lp (a.1.1.val*V+a.1.2.val)=lp' (a.1.1.val*V+a.1.2.val) :=
    keys (.inr a.1)
  have address : laneAddress lp' a=laneAddress lp a := by
    unfold laneAddress
    rw [key]
  rw [address]
  exact words.free z

/-- Read on the same native owner even when one index was reconstructed by
inverting the compact roster and the other by the original public selector. -/
theorem SourceWords.reindexOwners {T : Type*} (read : T → ℕ → ℕ) {left right : Fin C → T}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (left c)))
    (same : ∀ c,left c=right c) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (right c)) := by
  rw [←funext same]
  exact words

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equality on the native directory's finite keys suffices to keep the
publication and every downstream retained report word at the same memory. -/
theorem ReportWords.withKeyPlacements {w head base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written result : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp lp))) written result signed)
    (bounds : D.DestinationBounds) (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp' lp'))) written result signed := by
  rwa [←D.directory_congr_keys pp lp pp' lp' bounds keys]

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalFundedReportWordPlacement
section
/-! # Transport the original report along the same placements as the funded writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equal private and live placement functions name the same published directory
at the same RAM, frame, owned output, and signed report. -/
theorem ReportWords.withEqualPlacements {w frame first base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written out : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp lp))) written out signed)
    (placements : pp=pp' ∧ lp=lp') :
    ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp' lp'))) written out signed := by
  obtain ⟨rfl,rfl⟩ := placements
  exact ret

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateCanonicalHostSource
section
/-! # The canonical host directory on a candidate's original returned pin -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The two placement tables on this site's real middle RAM agree at all
occupied keys with the original semantic operands. The publisher and its
writer therefore realize the semantic directory on that same return, and
its report words transfer with their original addresses and sign. -/
theorem PublishedPin.candidateCanonicalEntry
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  intro raw resident
  have physical := pin.canonicalSlottedReturn task dir N cell edgeID portID original live a u slot packet
    origin gap f hdr fields pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost
    site.epoch site.published aux ids geom x rep cells width small image bounds
  obtain ⟨keys,actual,writer⟩ := physical
  have occupied : ∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j := by
    simpa only [site.epochMemory] using keys
  refine ⟨occupied,?_,?_,fun _ _ _ _ words => words.withKeyPlacements bounds occupied⟩
  · simpa only [site.epochMemory] using actual
  · simpa only [site.epochMemory] using writer

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalCandidateLiteralHostSource
section
/-! # Canonical host rows at the literal directory of an issued site -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame literal : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube { dir with literal := literal } pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- A site issued with an equal literal extent has the same observable rows,
published RAM and W writer on its original middle memory. The word-bound and
semantic row names refer to the canonical directory. -/
theorem PublishedPin.candidateCanonicalEntryAtLiteral
    (same : literal=dir.literal)
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  subst literal
  exact PublishedPin.candidateCanonicalEntry (task:=task) (original:=original) (live:=live) (portID:=portID)
    site pin aux ids geom x rep cells width small image bounds

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end


-- SOURCE OAI.Computability.BorderVNP.DiagonalPhysicalReturnCanonicalEntry
section
/-! # The canonical report words on the actual epoch and directory returns -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {preRegs : Bank w} {prePlace middle : Memory w} {used cost : ℕ}

local notation3 (prettyPrint := false) "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The pin's own processor fields suffice to decode the actual middle memory. The epoch
and publication are the machine returns from that same pin and supply the complete
occupied keys, signed report readback and canonical native writer. -/
theorem PublishedPin.programCanonicalEntry
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace used cost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (epochMemory : epoch.val.2.2=middle)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings middle) (pr).raw
    let resident := Directory.ISA.placement (readings middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  intro raw resident
  have physical := pin.canonicalSlottedReturn task dir N cell edgeID portID original live a u slot packet
    origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace used cost
    epoch published aux ids geom x rep cells width small image bounds
  obtain ⟨keys,actual,writer⟩ := physical
  have occupied : ∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j := by
    simpa only [epochMemory] using keys
  refine ⟨occupied,?_,?_,fun _ _ _ _ words => words.withKeyPlacements bounds occupied⟩
  · simpa only [epochMemory] using actual
  · simpa only [epochMemory] using writer

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI
end
end
